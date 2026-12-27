"""Independent proof-term replay of the FourAudit core.

Use the pinned Lean exporter and nanoda_bin after building the target.
The dependency checker reads the proof terms directly from NDJSON.
No downloaded proof terms or Lean project binaries enter the source package.
The low-level FourIsoAudit experiment is outside the release checks.
It can exhaust memory even with a single worker.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import verify

ROOT = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def verify_stream(path, targets):
    names = {0: ""}
    found, axioms = set(), set()
    sha = hashlib.sha256()
    with path.open("rb") as f:
        for i, line in enumerate(f):
            sha.update(line)
            # Skip expression nodes. The checker below reads all nodes.
            if i == 0:
                metadata = json.loads(line)["meta"]
                if metadata["lean"]["githash"] != verify.LEAN:
                    raise ValueError("Wrong Lean revision in export metadata")
                print("Export metadata", metadata, flush=True)
            if not line.startswith((b'{"in":', b'{"axiom":', b'{"thm":', b'{"opaque":', b'{"def":')):
                continue
            obj = json.loads(line)
            if "in" in obj:
                d = obj.get("str") or obj["num"]
                prefix = names[d["pre"]]
                suffix = str(d["str"] if "str" in d else d["i"])
                if obj["in"] in names:
                    raise ValueError("Repeated name index")
                names[obj["in"]] = (prefix + "." if prefix else "") + suffix
            if "axiom" in obj:
                axioms.add(names[obj["axiom"]["name"]])
            for kind in ("thm", "def", "opaque"):
                if kind in obj:
                    found.add(names[obj[kind]["name"]])
    if targets - found:
        raise ValueError("Missing declarations " + str(sorted(targets - found)))
    if axioms != AXIOMS:
        raise ValueError("Unexpected axiom set " + str(sorted(axioms)))
    print("Targets present", len(targets), "of", len(targets), flush=True)
    print("Exported axioms", sorted(axioms), flush=True)
    print("NDJSON bytes", path.stat().st_size, flush=True)
    print("NDJSON SHA256", sha.hexdigest(), flush=True)
    return sha.hexdigest()


def declarations(module):
    files, _ = verify.sources(module)
    if module == "FourAudit":
        names = verify.PRINT.findall(files[module][1])
        if len(set(names)) != 17 or not (verify.MAIN | verify.PURE_CHECKS) <= set(names):
            raise ValueError("Unexpected list of targets")
        return names
    names = sorted({n for _, data in files.values() for n in verify.PRINT.findall(data)})
    if len(files) != 868 or len(names) != 1615 or not (verify.MAIN | verify.ISO | verify.PURE_CHECKS) <= set(names):
        raise ValueError("Unexpected declaration inventory")
    return names


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean-bin", type=Path, required=True)
    p.add_argument("--mathlib", type=Path, required=True)
    p.add_argument("--module", choices=["FourAudit", "FourIsoAudit"], default="FourAudit",
                   help="FourAudit for the release. FourIsoAudit is an experimental, memory-intensive export.")
    p.add_argument("--build", type=Path, required=True, help="directory containing the target .olean file")
    p.add_argument("--out", type=Path, required=True, help="new temporary directory")
    p.add_argument("--jobs", type=int, default=1,
                   help="Nanoda workers (default 1 to limit memory use by large certificates)")
    a = p.parse_args()
    if a.jobs < 1:
        p.error("--jobs must be positive")
    base, tools, lib = a.out.resolve(), a.lean_bin.resolve(strict=True), a.mathlib.resolve(strict=True)
    if base.is_relative_to(ROOT):
        p.error("--out must be outside the repository")
    if not (a.build / (a.module + ".olean")).is_file():
        p.error("missing compiled module in --build")
    base.mkdir(exist_ok=False, parents=True)
    roots = [a.build.resolve(strict=True), lib / ".lake/build/lib/lean"]
    roots += [q / ".lake/build/lib/lean" for q in (lib / ".lake/packages").iterdir() if q.is_dir()]
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1",
               LEAN_PATH=os.pathsep.join(map(str, roots)),
               RAYON_NUM_THREADS=str(a.jobs), RUST_MIN_STACK="16777216",
               PATH=str(tools) + os.pathsep + os.environ["PATH"],
               TEMP=str(base), TMP=str(base), TMPDIR=str(base))
    def tool(name):
        return tools / (name + (".exe" if os.name == "nt" else ""))
    targets = declarations(a.module)
    namefile = base / "targets.txt"
    namefile.write_text("\n".join(targets) + "\n", encoding="utf-8", newline="\n")
    export = base / "four.ndjson"
    start = time.monotonic()
    print("Exporting", a.module, len(targets), "declarations", flush=True)
    print("List SHA256", hashlib.sha256(namefile.read_bytes()).hexdigest(), flush=True)
    if a.module == "FourAudit":
        command = [tool("leanexport"), a.module, "--", *targets]
    else:
        command = [tool("lean"), "-s", "65536", "--run", ROOT / "review/Export.lean", a.module, namefile]
    with export.open("xb") as out:
        subprocess.run(command, stdout=out, cwd=base, env=env, check=True)
    digest = verify_stream(export, set(targets))
    cfg = base / "nanoda.json"
    cfg.write_text(json.dumps(dict(export_file_path=str(export), use_stdin=False,
        permitted_axioms=sorted(AXIOMS), unpermitted_axiom_hard_error=True,
        nat_extension=True, string_extension=True, num_threads=a.jobs,
        pp_to_stdout=True, print_success_message=True)), encoding="utf-8")
    print("Replaying with nanoda, workers", a.jobs, flush=True)
    subprocess.run([tool("nanoda_bin"), cfg], cwd=base, env=env, check=True)
    sha = hashlib.sha256()
    with export.open("rb") as f:
        for block in iter(lambda: f.read(2**20), b""):
            sha.update(block)
    if sha.hexdigest() != digest:
        raise ValueError("Export changed during replay")
    print(f"nanoda passed. Total export and replay time {time.monotonic()-start:.1f}s.", flush=True)


if __name__ == "__main__":
    try:
        main()
    except Exception as failure:
        sys.exit(str(failure))
