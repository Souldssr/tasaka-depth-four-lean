"""Optional regeneration in an empty directory. No Lean source is overwritten."""
from hashlib import sha256
from pathlib import Path
import argparse
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def compare(left, right):
    a, b = (sha256(f.read_bytes()).hexdigest() for f in (left, right))
    if a != b:
        raise ValueError(f"{right.name} differs from the committed witness ({a} vs {b})")
    print(f"{right.name} {a}", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", required=True, type=Path, help="new scratch directory outside the checkout")
    p.add_argument("--weights", nargs="+", type=int, default=list(range(28, 109, 2)))
    a = p.parse_args()
    dest = a.out.resolve()
    if dest.is_relative_to(ROOT) or any(w % 2 or not 28 <= w <= 108 for w in a.weights):
        p.error("use an external directory and even weights from 28 through 108")
    if not __debug__:
        raise ValueError("jet.py and generate.py need assertions enabled")
    import flint
    import numpy
    print("Python", sys.version.split()[0], "NumPy", numpy.__version__, "python-flint", flint.__version__, flush=True)
    dest.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")

    def run(script, *args):
        subprocess.run([sys.executable, "-B", "-u", ROOT / script, *args], env=env, cwd=dest, check=True)

    run("scripts/jet.py")
    run("search.py")
    compare(dest / "FourData.lean", ROOT / "FourData.lean")
    run("scripts/generate.py", "Weights", *map(str, a.weights))
    for w in a.weights:
        name = f"Weights/W{w:03d}.lean"
        compare(dest / name, ROOT / "Research" / name)
    print("Matched the angle table and", len(a.weights), "weight files.", flush=True)


if __name__ == "__main__":
    main()
