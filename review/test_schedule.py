"""Exercise the full dependency graph without invoking Lean or reading old objects."""
import random
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import verify


class DependencyPathTests(unittest.TestCase):
    def test_workspace_packages(self):
        with TemporaryDirectory() as tmp:
            packages = Path(tmp) / ".lake/packages"
            lib = packages / "mathlib"
            for name in ("mathlib", "batteries", "aesop", "unrelated"):
                (packages / name).mkdir(parents=True)
            (lib / ".lake/packages").mkdir(parents=True)
            paths = verify.dependency_paths(lib)
            self.assertEqual(paths[0], lib / ".lake/build/lib/lean")
            self.assertCountEqual(paths[1:], [packages / name / ".lake/build/lib/lean"
                                             for name in ("aesop", "batteries")])

    def test_standalone_mathlib(self):
        with TemporaryDirectory() as tmp:
            lib = Path(tmp) / "standalone"
            dep = lib / ".lake/packages/batteries"
            dep.mkdir(parents=True)
            self.assertEqual(verify.dependency_paths(lib),
                             [lib / ".lake/build/lib/lean", dep / ".lake/build/lib/lean"])


class ScheduleTests(unittest.TestCase):
    def test_full_build_stages(self):
        expected = [f"Weights.W{w:03d}" for w in range(28, 109, 2)]
        self.assertEqual(verify.weight_modules(), expected)
        full = verify.sources("FourIsoAudit")[0]
        checked = verify.sources("FourChecked")[0]
        self.assertEqual(set(checked).intersection(expected), set(expected))
        self.assertLessEqual(set(checked), set(full))
        base = set(verify.sources("FourTrimCertificate")[0])
        self.assertTrue(base.isdisjoint(expected))
        for name in ("Weights.W108", "Weights.W094"):
            group = set(verify.sources(name)[0])
            self.assertEqual(group - base, {name})
            self.assertLessEqual(group, set(checked))

    def test_mixed_keys(self):
        # Regression: a depth-200 task and a weight used to share a primary
        # priority, followed by incomparable string and integer keys.
        depth = {"ordinary": 200, "FourData": 1}
        names = ["ordinary", "Weights.W070", "CellBatches.B10", "Weights.W094", "FourData"]
        self.assertEqual(sorted(names, key=lambda n: verify.priority(n, depth)),
                         ["FourData", "Weights.W070", "ordinary", "CellBatches.B10", "Weights.W094"])

    def test_exclusion_in_both_directions(self):
        for w in range(82, 109, 2):
            heavy = f"Weights.W{w:03d}"
            for other in ("FourStatement", "Weights.W028", "Weights.W082", "Weights.W108"):
                self.assertFalse(verify.can_start(heavy, [other], 4))
                self.assertFalse(verify.can_start(other, [heavy], 4))
            self.assertTrue(verify.can_start(heavy, [], 1))

    def test_isolated_certificates(self):
        regular = "FourCrownNine"
        for name in ("Weights.W028", "Weights.W080", "Weights.W108"):
            def schedule(ready, active):
                return list(verify.next_batch(ready, active, 3, None, True))
            self.assertEqual(schedule([name, regular], []), [name])
            self.assertEqual(schedule([name, regular], ["FourRim"]), [])
            self.assertEqual(schedule([regular], [name]), [])
            self.assertEqual(schedule([regular, name], []), [regular])
        self.assertEqual(list(verify.next_batch(["Weights.W080", regular], [], 3, 1)),
                         ["Weights.W080", regular])

    def test_complete_graph(self):
        _, deps = verify.sources("FourIsoAudit")
        # Make each task sortable even when multiple layers are ready at once.
        depth = {}
        def visit(task, level):
            if depth.get(task, -1) >= level:
                return
            depth[task] = level
            for dep in deps[task]:
                visit(dep, level + 1)
        visit("FourIsoAudit", 0)
        self.assertEqual(len(depth), 868)
        order = sorted(deps, key=lambda n: verify.priority(n, depth))
        for workers, cap, isolate in ((1, None, False), (4, 1, False), (5, 2, False),
                                      (8, None, False), (3, None, True)):
            rng = random.Random(workers)
            waiting, active, done = set(order), [], set()
            while waiting or active:
                ready = [n for n in order if n in waiting and done.issuperset(deps[n])]
                for n in verify.next_batch(ready, active, workers, cap, isolate):
                    waiting.remove(n)
                    active.append(n)
                self.assertTrue(active, "dependency deadlock")
                self.assertLessEqual(len(active), workers)
                if any(verify.exclusive(n) or (isolate and n.startswith("Weights.")) for n in active):
                    self.assertEqual(len(active), 1)
                weights = [n for n in active if n.startswith("Weights.")]
                if weights:
                    self.assertLessEqual(len(weights), 1 if max(weights) >= "Weights.W062" else cap or 2)
                done.add(active.pop(rng.randrange(len(active))))
            self.assertEqual(set(deps), done)


if __name__ == "__main__":
    unittest.main(verbosity=2)
