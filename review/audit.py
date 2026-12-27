"""Check proof boundaries, reported axioms, and consumers of either target.

Run under lake env, or supply --build-run DIR for a completed verify.py run
and set LEAN_PATH as described in VERIFICATION.md. No package installation.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import verify

LIBRARY = {"FourAudit": 149, "FourIsoAudit": 868}
COUNTS = {"FourAudit": 17, "FourIntersection": 1, "FourIsoAudit": 1412,
          "examples/Nonzero": 4, "review/Check": 4, "review/CheckIso": 3}
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|sorryAx)\b")


def check(cond, what):
    if not cond:
        raise ValueError(what)


def read(path):
    return path.read_text(encoding="utf-8")


def reports(name, text, out):
    verify.audit(name, text, out)
    actual = {n: tuple(sorted(a.strip() for a in axioms.split(",") if a.strip()))
              for n, axioms in verify.REPORT.findall(out)}
    if name in COUNTS:
        check(len(actual) == COUNTS[name], f"Unexpected report count in {name}")
    return actual


def check_core_record(source, roots, log):
    """Match the saved Nanoda result to FourAudit without replaying the export."""
    names = verify.PRINT.findall(source)
    expected = ("\n".join(names) + "\n").encode("utf-8")
    check(len(set(names)) == len(names) == 17 and roots == expected,
          "Core export list differs from FourAudit")
    lines = log.splitlines()
    for item in ("Exporting FourAudit 17 declarations",
                 "List SHA256 " + hashlib.sha256(roots).hexdigest(),
                 "Targets present 17 of 17",
                 "Exported axioms " + str(sorted(verify.STANDARD))):
        check(lines.count(item) == 1, f"Missing or repeated core export record: {item}")
    check(len(re.findall(r"^NDJSON SHA256 [0-9a-f]{64}$", log, re.M)) == 1,
          "Missing or repeated proof export digest")
    check(len(lines) >= 2 and re.fullmatch(r"Checked [1-9][0-9]* declarations with no errors", lines[-2])
          and lines[-1].startswith("nanoda passed."), "Incomplete core Nanoda result")


def inventory():
    sources, deps = verify.sources("FourIsoAudit")
    main, _ = verify.sources("FourAudit")
    config = read(ROOT / "lakefile.toml")
    sections = config.split("[[lean_lib]]")[1:]
    check(len(sections) == 3, "Expected exactly three Lake libraries")
    groups = [set(re.findall(r'"([A-Za-z0-9.]+)"', part.split("roots = [")[1].split("]")[0]))
              for part in sections]
    check(groups[0] == {path.stem for path in (ROOT / "Deps").glob("*.lean")},
          "Wrong prerequisites in Lake")
    check(groups[1] == main.keys() - groups[0] and groups[2] == sources.keys() - main.keys(),
          "Lake and Python module graphs disagree")
    check(len(sources) == 868 and len(main) == 149, "Unexpected dependency graph size")
    all_files = set(ROOT.glob("*.lean"))
    for folder in ("CellBatches", "Deps", "Research"):
        all_files.update((ROOT / folder).rglob("*.lean"))
    table = ["module\tgroup\tsource\tsha256\tlocal_imports\taxiom_reports"]
    declared = set()
    total = 0
    for name in sorted(sources):
        rel, text = sources[name]
        path = (ROOT / "Deps" if name in groups[0] else ROOT / "Research" if name in groups[2] else ROOT) / rel
        check(path in all_files and read(path) == text, f"Missing or ambiguous module {name}")
        all_files.remove(path)
        check(not FORBIDDEN.search(text), f"Forbidden proof shortcut or declaration in {path}")
        group = "deps" if name in groups[0] else "core" if name in main else "research"
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        targets = verify.PRINT.findall(text)
        declared.update(targets)
        total += len(targets)
        table.append("\t".join([name, group, path.relative_to(ROOT).as_posix(), digest,
                                str(len(deps[name])), str(len(targets))]))
    check(not all_files, f"Unreachable Lean sources: {all_files}")
    check(len(declared) == 1615 and total == 3004, "Declaration count changed")
    check(all(i.startswith("Mathlib.") for i in verify.IMPORT.findall(sources["FourStatement"][1]))
          and deps["FourIsoStatement"] == ["FourStatement"], "Specification imports proof code")
    check(verify.ISO <= declared and verify.MAIN <= declared, "Missing audit declarations")
    print("Lake targets match the source graph: 58 + 91 + 719 = 868 modules.")
    print("Found 3004 #print axioms directives for 1615 distinct declarations.", flush=True)
    return sources, "\n".join(table)+"\n"


AXIOM_HEADER = "declaration\taxioms\tqueries"


def merge_reports(seen, actual):
    for name, axioms in actual.items():
        check(seen.setdefault(name, axioms) == axioms, f"Conflicting axiom sets for {name}")


def axiom_index(files, actual):
    queries = {}
    for module, (_, text) in sorted(files.items()):
        for match in verify.PRINT.finditer(text):
            line = text.count("\n", 0, match.start()) + 1
            queries.setdefault(match[1], []).append(f"{module}:{line}")
    check(queries.keys() == actual.keys(), "Axiom index and source targets differ")
    rows = [AXIOM_HEADER]
    for name, sites in sorted(queries.items()):
        axioms = actual[name]
        check(set(axioms) <= verify.STANDARD and not (name in verify.PURE_CHECKS and axioms),
              f"Unexpected axiom set for {name}")
        rows.append("\t".join((name, ",".join(sorted(set(axioms))) or "[]", ",".join(sites))))
    return "\n".join(rows) + "\n"


def read_axioms(path):
    result = {}
    for row in read(path).splitlines()[1:]:
        name, axioms, _ = row.split("\t")
        check(name not in result, f"Duplicate index entry for {name}")
        result[name] = () if axioms == "[]" else tuple(axioms.split(","))
    return result


def check_run(directory, files, target):
    build = directory / "build"
    seen = {}
    for name, (rel, text) in files.items():
        src = directory / "src" / rel
        check(src.read_bytes() == text.encode(), f"Different build source for {name}")
        log = directory / "logs" / (name + ".log")
        merge_reports(seen, reports(name, text, read(log)))
        signature = read(log.with_suffix(".sha256")).split()
        check(len(signature) == 2 and signature[1] ==
              hashlib.sha256((build / rel.with_suffix(".olean")).read_bytes()).hexdigest(),
              f"Changed object for {name}")
    check(len(files) == LIBRARY[target], "Missing build evidence")
    print(f"Matched {len(files)} source snapshots, compiled object hashes and module logs.", flush=True)
    first = os.environ.get("LEAN_PATH", "").split(os.pathsep)[0]
    check(Path(first).resolve() == build.resolve(), "Put this run's build directory first in LEAN_PATH")
    return seen


def index(name, actual):
    text = read(ROOT / "Research" / (name + ".lean"))
    data = ["declaration\tFourIsoAudit_line\trequired_by_verify\taxioms"]
    for match in verify.PRINT.finditer(text):
        n = match[1]
        line = text.count("\n", 0, match.start()) + 1
        data.append("\t".join((n, str(line), str(int(n in verify.ISO)), ",".join(actual[n]) or "[]")))
    return "\n".join(data)+"\n"


def consume(name):
    search = ROOT / "Research" if name == "FourIsoAudit" else ROOT
    path = search / (name + ".lean")
    text = read(path)
    check(not FORBIDDEN.search(text), f"Forbidden shortcut in {name}")
    proc = subprocess.run(["lean", *verify.FLAGS, "-R", search, path.relative_to(ROOT)], cwd=ROOT, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        print(proc.stdout)
        raise RuntimeError(f"Lean failed on {name}")
    fresh = reports(name, text, proc.stdout)
    print(f"Passed {name} with {len(fresh)} axiom reports.", flush=True)
    return fresh


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--module", choices=LIBRARY, default="FourAudit")
    p.add_argument("--build-run", type=Path)
    p.add_argument("--inventory-only", action="store_true")
    p.add_argument("--write-index", action="store_true",
                   help="refresh indexes (a full --build-run regenerates axioms.tsv)")
    a = p.parse_args()
    sources, table = inventory()
    v = ROOT / "verification"
    check_core_record(sources["FourAudit"][1], (v / "nanoda-core-targets.txt").read_bytes(),
                      read(v / "nanoda-core.txt"))
    data = {}
    for name in LIBRARY:
        data[name] = reports(name, sources[name][1], read(v / (name + ".txt")))
    idx = index("FourIsoAudit", data["FourIsoAudit"])
    fresh = {}
    if a.build_run and not a.inventory_only:
        group = sources if a.module == "FourIsoAudit" else verify.sources("FourAudit")[0]
        fresh = check_run(a.build_run, group, a.module)
    if a.write_index and fresh and a.module == "FourIsoAudit":
        all_reports = fresh.copy()
    else:
        all_reports = read_axioms(v / "axioms.tsv")
    for actual in [*data.values(), fresh]:
        check(actual.keys() <= all_reports.keys(), "Missing declaration in axioms.tsv")
        merge_reports(all_reports, actual)
    indexes = [("modules.tsv", table), ("declarations.tsv", idx),
               ("axioms.tsv", axiom_index(sources, all_reports))]
    for filename, content in indexes:
        path = v / filename
        if a.write_index:
            path.write_text(content, encoding="utf-8", newline="\n")
        check(read(path) == content, f"Stale {filename}")
    print(f"Checked {len(all_reports)} indexed axiom sets and their query locations.", flush=True)
    if a.inventory_only:
        return
    version = subprocess.check_output(["lean", "--version"], encoding="utf-8")
    check(verify.LEAN in version, "Unexpected Lean commit")
    tests = ["FourAudit", "FourIntersection", "examples/Nonzero", "review/Check"]
    if a.module == "FourIsoAudit":
        tests.extend(["FourIsoAudit", "review/CheckIso"])
    for name in tests:
        actual = consume(name)
        if name in data:
            check(actual == data[name], f"Different axioms from saved report in {name}")
    print("Consumer tests passed. Main reports match the archived axiom sets.")


if __name__ == "__main__":
    main()
