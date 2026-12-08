"""Print 'true' only when a push or pull request changes files solely in paper/."""

import re
import subprocess
import sys


def paper_only(event: str, base: str, head: str) -> bool:
    if event not in ("push", "pull_request"):
        return False
    if not all(re.fullmatch(r"[0-9a-f]{40}", sha) and sha != "0" * 40 for sha in (base, head)):
        return False

    common = subprocess.run(
        ["git", "merge-base", "--all", base, head], stdout=subprocess.PIPE, text=True
    )
    ancestors = common.stdout.splitlines()
    if common.returncode or len(ancestors) != 1:
        return False
    start = ancestors[0]
    if event == "push" and start != base:
        return False  # Rewritten history needs the full audit.

    # For a PR, count changes since its branch split from the base.
    # Report a move as a deletion and an addition, so both paths count.
    diff = subprocess.run(
        ["git", "diff", "--no-renames", "--name-only", "-z", start, head, "--"],
        stdout=subprocess.PIPE,
    )
    if diff.returncode or not diff.stdout:
        return False
    paths = diff.stdout.removesuffix(b"\0").split(b"\0")
    return all(path.startswith(b"paper/") for path in paths)


if __name__ == "__main__":
    print("true" if paper_only(*sys.argv[1:]) else "false")
