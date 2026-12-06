# Reuse folded types in a finite target interpretation

Coordinator, 6 December 2026. Base `e8ac3cd`. Source certificate = Q016Identity.Typed, which records every literal fold and unfold on the same raw term.

1. List the μ bodies at folds. In each unfolding take the μ bodies reached by descending only arrows. Stop at each encountered μ and ignore ordinary variables. A graph edge ends at a listed fold. A problematic cycle is a nonempty return based at a fold whose own unfolding starts with an arrow.
2. A folded body is active if it reaches an arrow after zero or more top-level μ aliases through folded bodies. An unused μ or an alias-only cycle may have type ∀X.X. In the active graph every cycle rotates to a cycle based at an arrow. Under the no-cycle hypothesis every edge between active bodies strictly decreases the finite count of reachable folded bodies.
3. Evaluate source types homomorphically on arrows and with ∀X.X at atoms. Unroll each active μ for one more step per available unit of fuel. The rank bound makes the table at a common finite fuel agree with the evaluated unfolding on all active μ. Inactive folds have atomic or inactive μ unfoldings; they also agree at ∀X.X. An unlisted unfold can always go from ∀X.X to the required proper type.
4. Translate the marked derivation in place. Check a productive return, harmless self-aliasing, a nonrecursive arrow fold, and actual typed certificates. A surviving guarded cycle affects this sufficient construction; it does not exclude individual Fω typings.
