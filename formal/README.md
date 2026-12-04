# Running and extending the Lean proofs

Use Git, Python 3.11 or newer (CI uses 3.12), and Lean **4.33.1** with the Lake and leanchecker from the same distribution. There are no external Lean packages. With [elan](https://github.com/leanprover/elan) installed, run the following from the repository root.

```sh
elan toolchain install v4.33.1
(cd formal && lake env lean --version && lake build)
python3 scripts/check_formal.py
python3 scripts/check.py
```

A direct Lean 4.33.1 installation also works with its bin directory on PATH. The formal check validates the effective version, builds the package, compares each theorem's actual axiom dependencies with [audit.json](audit.json), and replays the listed compiled modules with Lean's kernel checker. The inventory permits only the exact dependencies listed for each declaration, currently drawn from Lean's propositional extensionality and quotient soundness. The inventory records which declarations use each axiom. The Lake package builds every module under Problem5, including work that has not yet been imported. It treats warnings as errors. CI runs the Lean job on each pull request and each push to main.

| Module | What is checked |
|---|---|
| [Syntax](Problem5/Syntax.lean) | Shared de Bruijn term syntax and control terms |
| [Positive](Problem5/Positive.lean) | Signed occurrences, μ-binders, substitution, term-preserving fold/unfold and typing |
| [Omega](Problem5/Omega.lean) | Kinding, constructor substitution and β-conversion, term-preserving generalization and instantiation |
| [Target](Problem5/Target.lean) | The existential and universal targets and their incompatibility |
| [Controls](Problem5/Controls.lean) | Two typings of the mutual-application control, an Fω typing of self-application and a positive typing of 22K |
| [Q002](Problem5/Work/Q002.lean) | Same-term translation of unfold-only derivations, removal of outer folds, and two-depth examples |
| [Q005](Problem5/Work/Q005.lean) | Probe and operand typings, application implications for the loop test, and the full replacement control |
| [Q010](Problem5/Work/Q010.lean) | Both typings of (m̄ n̄) K for every natural m and n, including the higher-kinded 22K control |
| [Q012](Problem5/Work/Q012.lean) | Indexed translation of all fold-only derivations, sharing a fold, ambient-variable repairs, numeral trees, and both typings of the two-call counterexample |
| [Q013](Problem5/Work/Q013.lean) | Both closed probes at S′, four infinite reduction paths, and the full replacement term at a different interface |
| [MixedApplications](Problem5/Work/MixedApplications.lean) | A same-term Fω typing if recursive conversions below the first application all go in a single direction |

Each issue reserves its own Lean module. A worker can check an unintegrated module with `(cd formal && lake env lean Problem5/Work/Q001.lean)` using the issue's ID. Create the Work directory if needed. At integration, import the reviewed module from [Problem5.lean](Problem5.lean), add public results to [AxiomAudit.lean](AxiomAudit.lean) and [audit.json](audit.json), then run both checks. Keep the ordinary statement and its source match in the issue record.

For a clean committed tree, run the following. The output directory must be new and outside the repository.

```sh
python3 scripts/reproduce.py --formal --output ../problem5-reproduction
```

Read the formal and experiment results separately. With an empty experiment manifest the infrastructure status is INFRASTRUCTURE_ONLY even when the formal audit passes.
