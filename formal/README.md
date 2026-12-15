# Running and extending the Lean proofs

Run from the repository root with the pinned Lean toolchain.

| Command | What it checks |
| --- | --- |
| `python3 scripts/check_formal.py --edit` | Rebuild changed dependencies with Lake and check every listed axiom set. Skips kernel replay. |
| `python3 scripts/check_formal.py --verify` | Reuse the local Lake cache, audit axioms and replay the audit and its imports in a fresh kernel. This is the default. |
| `python3 scripts/check_formal.py --release` | Run full verification in a temporary copy of the current formal sources without the local Lake cache. |

Add `--profile` to any mode to see elapsed times for the build, audit and
replay phases and Lake's timing for each module it actually rebuilt. Cached
modules have no fresh time. Jobs can overlap, so the module times do not
add up to wall time. The full CI job prints these timings in its formal step.

On a warm checkout, the checker asks Lake whether all large Q115 modules
and their dependencies are current in one `--no-build` query. A stale
dependency triggers the same one-at-a-time builds as a clean checkout.
All modes still build the package and check every audited root.

Use edit mode for feedback in a trusted checkout. Before reporting a proof as
checked, run full verification. It checks that every listed module is included
in the replay. Release mode includes uncommitted source changes.
Use a clean commit for a reproducible release.

The checked answer to TLCA Problem 5 is `Problem5.Solution.separation : Problem5.Target.Separation`. The term, its exact positive type, and the proofs excluding every Omega and named Curry Fω typing are accessible from [Solution.lean](Problem5/Solution.lean). To check just this entry point, run `cd formal && lake build Problem5.Solution && lake env leanchecker Problem5.Solution` from the repository root.

Use Git, Python 3.11 or newer (CI uses 3.12), and Lean **4.33.1** with the Lake and leanchecker from the same distribution. There are no external Lean packages. With [elan](https://github.com/leanprover/elan) installed, run the following from the repository root.

```sh
elan toolchain install v4.33.1
(cd formal && lake env lean --version)
python3 scripts/check_formal.py
python3 scripts/check.py
```

A direct Lean 4.33.1 installation also works with its bin directory on PATH. The formal check validates the effective version, builds the package, compares each theorem's actual axiom dependencies with [audit.json](audit.json), and runs `leanchecker --fresh AxiomAudit` on the combined imports. It builds the large Q115 proof parts and coverage modules one at a time to limit memory use. The inventory permits only the exact dependencies listed for each declaration, currently drawn from Lean's propositional extensionality, classical choice and quotient soundness. The inventory records which declarations use each axiom. The Lake package builds every module under Problem5, including work that has not yet been imported. It treats warnings as errors. CI runs the Lean job on each pull request and each push to main.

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
| [Q001Basis](Problem5/Work/Q001Basis.lean) | Open/closed equivalence, typed bracket abstraction to S/K, beta reduction, the closed common-domain criterion and the six-S control |
| [Q004](Problem5/Work/Q004.lean) | Soundness of the finite System F binder-certificate checker on the literal term |
| [Q012RoleGraph](Problem5/Work/Q012RoleGraph.lean) | Same-term typing for every ranked mixed-role graph realization |
| [Q012Clients](Problem5/Work/Q012Clients.lean) | Cast-client transformations, polymorphic iteration and a common input for six S leaves |
| [Q005Domains](Problem5/Work/Q005Domains.lean) and [Q005Mixed](Problem5/Work/Q005Mixed.lean) | Positive call-graph equivalence, constructive target typings, mixed examples and an infinite eight-leaf-control family |
| [Q012Nine](Problem5/Work/Q012Nine.lean) and [Q005Ten](Problem5/Work/Q005Ten.lean) | Explicit closed System F typings for the nine- and ten-leaf boundary cases |
| [Q012SKControl](Problem5/Work/Q012SKControl.lean) | A 17-leaf S/K tree reducing to 22K with its literal positive and Fω typings |
| [Q006Confluence](Problem5/Work/Q006Confluence.lean) | Raw constructor β confluence, arrow and forall injectivity, and their disjointness |
| [Q005Stream](Problem5/Work/Q005Stream.lean) | Positive and Fω proofs for the mixed one-cycle consumer, its zero input and its identity input |
| [Q014Translation](Problem5/Work/Q014Translation.lean) | Same-term typing for arbitrarily nested stream selections under the stated leaf typings, source model and closed family |
| [Q016Identity](Problem5/Work/Q016Identity.lean) | A fixed final identity, either source direction, or exactly two identity arguments for one body |
| [Q019FixedType](Problem5/Work/Q019FixedType.lean) | A separator certificate from failure of one fixed judgment, and the two-marker version for a simply typed test |
| [Q015Reduction](Problem5/Work/Q015Reduction.lean) | Same-type β subject reduction and the unconditional S/K reductions |
| [Q017IdentityTypes](Problem5/Work/Q017IdentityTypes.lean) | Rigid-domain variable typings, saturated calls and a literal-identity control |
| [Q018Successor](Problem5/Work/Q018Successor.lean) | A stable successor state at every count, and verified export typings |
| [Q020Spine](Problem5/Work/Q020Spine.lean) | A supplied constructor-normal result type bounds the number of leading term lambdas |
| [Q021Matching](Problem5/Work/Q021Matching.lean) | Exact simultaneous β-matching characterization of quantified identity inputs |
| [Q022Constraint](Problem5/Work/Q022Constraint.lean) | An explicit source and Fω bypass for two separately supplied selectors |
| [Q023Normalization](Problem5/Work/Q023Normalization.lean) | Weak normalization at every kind and a uniform leading-lambda bound for each proper result type |
| [Q024OrderedInstances](Problem5/Work/Q024OrderedInstances.lean) | Ordering every identity-arrow typing by specialization before final generalization |
| [Q025UniversalDomains](Problem5/Work/Q025UniversalDomains.lean) | Exactly which closed inner domains of the identity admit every closed result |
| [IdentitySpectrum](Problem5/Work/IdentitySpectrum.lean) | Every identity type by constructor specialization, plus the exact separation criterion and mixed stream controls |
| [SeparationCriteria](Problem5/Work/SeparationCriteria.lean) | Unconditional identity, fixed-type and rigid-domain criteria for contributors |

Each issue reserves its own Lean module. A worker can check an unintegrated module with `(cd formal && lake env lean Problem5/Work/Q001.lean)` using the issue's ID. Create the Work directory if needed. At integration, import the reviewed module from [Problem5.lean](Problem5.lean), add public results to [AxiomAudit.lean](AxiomAudit.lean) and [audit.json](audit.json), then run both checks. Keep the ordinary statement and its source match in the issue record.

For a clean committed tree, run the following. The output directory must be new and outside the repository.

```sh
python3 scripts/reproduce.py --formal --output ../problem5-reproduction
```

E002 replays stream graphs and bounded reductions for the separate stream results. [Stream controls](../experiments/records/E002.md)

The registered E001 gate checks the source and target controls. To reproduce the independent full graph census and elaborate every explicit System F case, run `python3 experiments/sk_frontier.py --independent --lean`. [Coverage and commands](../experiments/records/E001.md)
