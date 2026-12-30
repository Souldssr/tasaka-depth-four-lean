"""Check the GitHub math conventions in GITHUB_MATH.md. Offline by default."""
import argparse
from html import unescape
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
# Match protected math before ordinary code spans (e.g. PowerShell variables).
SPAN = re.compile(r"\$`([^`$\n]+)`\$|(`+).*?\2|\$|\\[()\[\]]")
BAD_TEX = re.compile(r"[<>`$]|\\[_*]|__|&(?:#\w+|\w+);|\ufffd")
RENDERED = re.compile(r'<math-renderer\b[^>]*>(.*?)</math-renderer>', re.S)


def formulas(name, text):
    """Yield (line, display, TeX) in reading order, ignoring code examples."""
    fence = None
    body = []

    def check(expr, display, n):
        def fail(reason):
            raise ValueError(f"{name}:{n}: {reason} in {expr[:85]!r}")

        if not expr.strip() or (not display and expr != expr.strip()):
            fail("empty formula or padded inline TeX")
        if BAD_TEX.search(expr) or (not display and "&" in expr):
            fail(r"use \lt, \gt and plain TeX subscripts, without Markdown/HTML escaping")
        if re.search(r"\\[ \t]*$", expr, re.M):
            fail(r"avoid a final backslash on a line, use \\[0pt] for a TeX row break")
        depth = 0
        for mark in re.findall(r"\\.|[{}]", expr):
            depth += (mark == "{") - (mark == "}")
            if depth < 0:
                fail("unexpected closing brace")
        if depth:
            fail("unclosed brace")
        return n, display, expr.strip()

    for n, line in enumerate(text.splitlines(), 1):
        if fence:
            if re.fullmatch(r" {0,3}" + fence[0] + "{%d,}" % len(fence) + r"[ \t]*", line):
                if math:
                    if line != "```":
                        raise ValueError(f"{name}:{n}: close math with three backticks")
                    yield check("\n".join(body), True, start)
                fence = None
            elif math:
                body.append(line)
            continue
        match = FENCE.match(line)
        if match:
            fence, info = match.groups()
            start, body = n, []
            math = info.strip().lower() == "math"
            if math and line != "```math":
                raise ValueError(f"{name}:{n}: use an unindented ```math fence")
            continue
        for span in SPAN.finditer(line):
            if span[1] is not None:
                if line.lstrip().startswith("|") and "|" in span[1]:
                    raise ValueError(f"{name}:{n}: use TeX vertical bars in a table")
                yield check(span[1], False, n)
            elif span[2] is None:
                raise ValueError(f"{name}:{n}: unprotected math delimiter {span[0]!r}, see GITHUB_MATH.md")
    if fence:
        raise ValueError(f"{name}:{start}: unclosed fence")


def preview(name, text, expected):
    """Compare one HTML decode of GitHub's actual renderer inputs to the TeX."""
    body = json.dumps({"text": text, "mode": "gfm"}, ensure_ascii=False).encode()
    # Use the platform's curl and certificate store. No GitHub credentials needed.
    page = subprocess.check_output([
        "curl", "-q", "--fail", "--silent", "--show-error", "--compressed", "--max-time", "180",
        "--header", "Content-Type: application/json", "--data-binary", "@-",
        "https://api.github.com/markdown",
    ], input=body).decode()
    actual = [unescape(value) for value in RENDERED.findall(page)]
    for i, (line, display, expr) in enumerate(expected):
        delimiter = "$$" if display else "$"
        if i >= len(actual) or actual[i] != delimiter + expr + delimiter:
            got = actual[i] if i < len(actual) else "(missing)"
            raise ValueError(f"{name}:{line}: GitHub changed {expr[:130]!r} to {got[:136]!r}")
    if len(actual) != len(expected):
        raise ValueError(f"{name}: GitHub rendered {len(actual)} formulas, expected {len(expected)}")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def documents(revision):
    if revision:
        tree = git("rev-parse", "--verify", "--end-of-options", revision + "^{tree}").decode().strip()
        for row in git("ls-tree", "-rz", tree).split(b"\0"):
            if row and row.lower().endswith(b".md"):
                meta, name = row.split(b"\t", 1)
                oid = meta.split()[2].decode()
                yield name.decode(), git("cat-file", "blob", oid).decode("utf-8-sig")
    else:
        # Source archives have no .git directory. Follow their public inventory.
        for row in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
            name = row.split("  ", 1)[1]
            if name.lower().endswith(".md"):
                path = (ROOT / name).resolve()
                if not path.is_relative_to(ROOT):
                    raise ValueError(f"Invalid Markdown path: {name}")
                yield name, path.read_text(encoding="utf-8-sig")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", help="read exactly this Git tree, including all Markdown files")
    parser.add_argument("--github", action="store_true",
                        help="send math-bearing documents in this public revision to GitHub for preview")
    args = parser.parse_args()
    if args.github and not args.revision:
        parser.error("--github requires --revision and sends its Markdown to api.github.com")
    docs = [(name, text, list(formulas(name, text))) for name, text in documents(args.revision)]
    displays = sum(display for _, _, items in docs for _, display, _ in items)
    inline = sum(len(items) for _, _, items in docs) - displays
    if not displays or not inline:
        raise ValueError("Expected both display and inline math")
    print(f"GitHub math syntax PASS: {len(docs)} Markdown files, {displays} display, {inline} inline")
    if args.github:
        for name, text, items in docs:
            if items:
                preview(name, text, items)
                print(f"GitHub preview PASS: {name} ({len(items)})", flush=True)


if __name__ == "__main__":
    try:
        main()
    except ValueError as error:
        raise SystemExit(str(error)) from error
