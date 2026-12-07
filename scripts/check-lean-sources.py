#!/usr/bin/env python3
"""Check the Lean source requirements of the Palomar policy (December 2026).

Every committed `.lean` file outside `.lake` must use Lean's module system (its first
non-comment token is `module`) and have at most 10,000 physical lines; `Challenge.lean`
has at most 1,000 lines and 100 KiB. `.lean` symlinks are refused.
"""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent


def tracked_lean_files() -> list[Path]:
    out = subprocess.run(["git", "ls-files", "-z", "--", "*.lean"], cwd=ROOT,
                         capture_output=True, check=True).stdout.decode()
    return [ROOT / name for name in out.split("\0") if name]


def first_token(text: str) -> str:
    # Strip leading whitespace, line comments and (nested) block comments.
    i, n = 0, len(text)
    while i < n:
        if text[i].isspace():
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j + 1
        elif text.startswith("/-", i) and not text.startswith("/-!", i) and not text.startswith("/--", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        else:
            break
    m = re.match(r"[^\s]+", text[i:])
    return m.group(0) if m else ""


def main() -> int:
    failed = False
    for path in tracked_lean_files():
        rel = path.relative_to(ROOT)
        if path.is_symlink():
            print(f"{rel}: .lean symlinks are refused")
            failed = True
            continue
        data = path.read_bytes()
        text = data.decode("utf-8")
        lines = text.count("\n") + (0 if text.endswith("\n") or not text else 1)
        if first_token(text) != "module":
            print(f"{rel}: does not start with the `module` header")
            failed = True
        limit = 1000 if rel.as_posix() == "Challenge.lean" else 10000
        if lines > limit:
            print(f"{rel}: {lines} lines exceed the limit {limit}")
            failed = True
        if rel.as_posix() == "Challenge.lean" and len(data) > 100 * 1024:
            print(f"{rel}: {len(data)} bytes exceed 100 KiB")
            failed = True
    if not failed:
        print("All tracked Lean sources meet the module-header and length requirements.")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
