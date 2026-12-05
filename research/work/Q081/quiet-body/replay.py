"""Replay C101 with the independently written argument-typing proof."""

from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[4]
PRODUCTION = "44223c135849dfe836af67bc95a205e703782689"
ALTERNATE = "d5f7d26c1ffef704ba3ac79ab56f2993c6ec1c40"


def source(commit, name):
    path = f"formal/Problem5/Work/{name}.lean"
    return check_output(["git", "show", f"{commit}:{path}"], cwd=ROOT, text=True)


def main():
    original = source(PRODUCTION, "Q081HeadNormal")
    independent = source(ALTERNATE, "Q081QuietBody")
    wrapper = original[original.index("namespace Problem5.Work.Q081HeadNormal"):]
    wrapper = wrapper.replace("Problem5.Work.Q081HeadNormal", "Problem5.Work.Q081IndependentReplay")
    wrapper = wrapper.replace("Q081FiniteArguments.Env", "Q081QuietBody.QuietContext")
    wrapper = wrapper.replace("Q081FiniteArguments.synthesize", "Q081QuietBody.synthAt")
    assert "Q081FiniteArguments" not in wrapper
    with TemporaryDirectory() as scratch:
        replay = Path(scratch) / "Replay.lean"
        replay.write_text("import Problem5.Work.Q081IndependentClients\n" + independent + "\n" +
                          wrapper + "\n#print axioms Problem5.Work.Q081IndependentReplay.headNormalOriginal\n")
        run(["lake", "build", "Problem5.Work.Q081IndependentClients"], cwd=ROOT / "formal", check=True)
        run(["lake", "env", "lean", str(replay)], cwd=ROOT / "formal", check=True)


if __name__ == "__main__":
    main()
