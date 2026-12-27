"""Consume the isolated output of verify.py without reading another project cache."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--module", choices=["FourAudit", "FourIsoAudit"], default="FourAudit")
    p.add_argument("--lean-bin", type=Path, required=True)
    p.add_argument("--mathlib", type=Path, required=True)
    p.add_argument("--build-run", type=Path, required=True)
    p.add_argument("--kernel", action="store_true", help="replay the target and all imports from an empty environment")
    a = p.parse_args()
    tools, lib, run = [x.resolve(strict=True) for x in (a.lean_bin, a.mathlib, a.build_run)]
    paths = [run / "build", lib / ".lake/build/lib/lean"]
    paths.extend(d / ".lake/build/lib/lean" for d in (lib / ".lake/packages").iterdir() if d.is_dir())
    if not (paths[0] / (a.module + ".olean")).is_file():
        p.error("missing target in the selected build")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS="1",
               LEAN_ABORT_ON_PANIC="1", PATH=str(tools)+os.pathsep+os.environ["PATH"],
               TEMP=str(run), TMP=str(run), TMPDIR=str(run), PYTHONIOENCODING="utf-8")
    if a.kernel:
        checker = tools / ("leanchecker.exe" if os.name == "nt" else "leanchecker")
        started = time.monotonic()
        print("Empty-kernel replay for", a.module, flush=True)
        subprocess.run([checker, "-v", "--fresh", a.module], cwd=run / "src", env=env, check=True)
        if a.module == "FourAudit":
            subprocess.run([checker, "-v", "FourIntersection"], cwd=run / "src", env=env, check=True)
        print(f"Kernel replay passed in {time.monotonic()-started:.1f}s.", flush=True)
    else:
        subprocess.run([sys.executable, "-B", "-u", ROOT / "review/audit.py", "--module", a.module,
                        "--build-run", run], cwd=ROOT, env=env, check=True)


if __name__ == "__main__":
    main()
