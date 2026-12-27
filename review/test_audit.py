"""Negative tests for the release audit. They use in-memory copies only."""
from pathlib import Path
import re
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import verify
from review import audit


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


class AuditCases(unittest.TestCase):
    def setUp(self):
        self.src = read("FourAudit.lean")
        self.out = read("verification/FourAudit.txt")

    def reject(self, src, out, name="FourAudit"):
        with self.assertRaises(RuntimeError):
            verify.audit(name, src, out)

    def test_saved_reports(self):
        verify.audit("FourAudit", self.src, self.out)
        verify.audit("FourIsoAudit", read("Research/FourIsoAudit.lean"), read("verification/FourIsoAudit.txt"))

    def test_index_occurrences(self):
        src = {"Sample": (Path("Sample.lean"), "#print axioms A\n\n#print axioms A\n")}
        result = audit.axiom_index(src, {"A": ()})
        self.assertEqual(result.splitlines()[1:], ["A\t[]\tSample:1,Sample:3"])
        with self.assertRaises(ValueError):
            audit.axiom_index(src, {})

    def test_conflicting_reports(self):
        with self.assertRaises(ValueError):
            audit.merge_reports({"A": ()}, {"A": ("propext",)})

    def test_core_export_identity(self):
        roots = (ROOT / "verification/nanoda-core-targets.txt").read_bytes()
        log = read("verification/nanoda-core.txt")
        audit.check_core_record(self.src, roots, log)
        with self.assertRaises(ValueError):
            audit.check_core_record(self.src, roots.split(b"\n", 1)[1], log)
        with self.assertRaises(ValueError):
            audit.check_core_record(self.src, roots, log.replace("List SHA256 ", "List SHA256 0"))

    def test_core_export_must_finish(self):
        roots = (ROOT / "verification/nanoda-core-targets.txt").read_bytes()
        log = read("verification/nanoda-core.txt")
        with self.assertRaises(ValueError):
            audit.check_core_record(self.src, roots, log.split("nanoda passed.")[0])

    def test_deleted_goal_even_if_log_was_also_changed(self):
        self.reject(self.src.replace("#print axioms TasakaSpec.solved", ""),
                    self.out.split("'TasakaSpec.solved' depends")[0])

    def test_duplicate_report(self):
        self.reject(self.src, self.out + "\n" + verify.REPORT.search(self.out)[0])

    def test_unlisted_axiom(self):
        self.reject(self.src, self.out.replace("Classical.choice", "UncheckedInput", 1))

    def test_pure_checker_must_be_axiom_free(self):
        name = "TasakaFour.Finite.all_checked"
        source = f"'{name}' does not depend on any axioms"
        self.assertIn(source, self.out)
        self.reject(self.src, self.out.replace(source, f"'{name}' depends on axioms: [propext]"))

    def test_incomplete_iso_list(self):
        name = "TasakaSpec.linear_iff_remaining"
        src = read("Research/FourIsoAudit.lean").replace("#print axioms " + name, "")
        out = re.sub(r"(?m)^'" + re.escape(name) + r"' [^\n]*", "", read("verification/FourIsoAudit.txt"))
        self.reject(src, out, "FourIsoAudit")


if __name__ == "__main__":
    unittest.main(verbosity=2)
