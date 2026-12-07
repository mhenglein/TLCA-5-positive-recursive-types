"""Test three contractions to the checked 24-node witness with a non-erasing final step."""
import subprocess

from erasing import ROOT, I, erasing_predecessor
from two_steps import lean_term, nodes, nonerasing_middles, predecessors


def main():
    client = ("app", 0, ("lam", ("app", 0, ("app", 2, ("app", 1, I)))))
    callback = ("lam", ("app", 1, ("lam", ("app", 2, ("app", 2, 1)))))
    target = ("lam", ("app", ("lam", client), ("lam", callback)))
    formal = ROOT / "formal"
    subprocess.run(["lake", "build", "Problem5.Work.Q110Identity"], cwd=formal, check=True)
    raw_check = ("import Problem5.Work.Q110Identity\n"
                 f"example : Problem5.Work.Q110Identity.witness = {lean_term(target)} := rfl\n")
    subprocess.run(["lake", "env", "lean", "--stdin"], cwd=formal, input=raw_check,
                   text=True, check=True)

    last = set(nonerasing_middles(target))
    penultimate = {mid for term in last for mid in nonerasing_middles(term)}
    hits = {t for t in penultimate if nodes(t) <= 23}
    hits.update(p for mid in penultimate if nodes(mid) > 23 for p in predecessors(mid, 23))
    for term in last:
        source = erasing_predecessor(term, 23)
        if source is not None:
            hits.add(source)
    print(f"{len(last)} final non-erasing inverses, {len(penultimate)} non-erasing inverse pairs.")
    print(f"Sources of at most 23 nodes found: {len(hits)}.")
    assert (len(last), len(penultimate), len(hits)) == (87, 4580, 0)


if __name__ == "__main__":
    main()
