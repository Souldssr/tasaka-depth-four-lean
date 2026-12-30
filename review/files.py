"""Verify every file listed in SHA256SUMS using the Python standard library."""
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def verify():
    names = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_./-]+)", line)
        if not match:
            raise ValueError(f"Malformed hash record: {line[:120]}")
        digest, name = match.groups()
        p = PurePosixPath(name)
        path = ROOT / p
        if (p.is_absolute() or ".." in p.parts or name != p.as_posix()
                or name == "SHA256SUMS" or name.casefold() in names
                or not path.resolve().is_relative_to(ROOT) or path.is_symlink()):
            raise ValueError(f"Invalid file or duplicate path: {name}")
        names.add(name.casefold())
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Hash mismatch: {name}")
    essential = {"readme.md", "license", "fouraudit.lean", "research/fourisoaudit.lean",
                 "scripts/check_github_math.py", "scripts/test_github_math.py",
                 "scripts/pre-push", "github_math.md",
                 "citation.cff", "citations.bib",
                 "fourstatement.lean", "review/audit.py", "verify.py", "research/weights/w108.lean",
                 "verification.txt", "verification/build.txt", "verification/fresh.txt",
                 "verification/nanoda-core.txt", "verification/nanoda-core-targets.txt",
                 "verification/modules.tsv", "verification/declarations.tsv", "verification/axioms.tsv"}
    if not essential <= names:
        raise ValueError(f"Missing entries: {sorted(essential - names)}")
    print(f"Verified all {len(names)} entries in SHA256SUMS.")


if __name__ == "__main__":
    verify()
    subprocess.run([sys.executable, "-I", "-B", ROOT / "scripts/check_github_math.py"], check=True)
