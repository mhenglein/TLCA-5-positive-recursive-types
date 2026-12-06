# Shared inputs for the repeated-step observer

**Established.** C112 gives a three-judgment obstruction involving only the observer O and Church two T. All three positive judgments share Θ = (R→R)→(R→R), where R=μX.o→X. The observer's output is o→R→R. The target exclusion and the positive common interface use the same unannotated raw terms. [Exact statements](../../../claims/C112.md) · [Proof source](../../../../formal/Problem5/Work/Q018SharedInterface.lean)

Given a target arrow for O, use the finite leading-lambda bound for its result. If a numeral n inhabits its domain, the observer applied to it reduces to a term with n+2 leading lambdas. Values of all accepted application trees with literal numeral leaves are bounded as well. The tree reduction theorem handles values at least two, which suffice for the power argument. An accepted seed q≥2 and a Church numeral m≥2 acting on that very domain would permit q, qᵐ, (qᵐ)ᵐ, … as accepted values. Positivity allows these three interface judgments at the source. Fω excludes them jointly at every finite constructor kind. The zero-and-successor version assumes that the step β-reduces on each numeral to the next numeral. Lean checks this premise for the usual successor.

The pairwise controls check the quantifiers. The observer and T share the count-two domain constructed using two type projections. The numeral alone can act both as a value and as an endomorphism using two ordinary Church typings. For the remaining pair let U=∀X.X and V=U→U→U. Both push and peel have type V, and O can use Θ=V→V while T acts at Θ→Θ. Thus no proper subset provides this contradiction.

For the Church package, instantiate its answer type at each field type and feed it the corresponding projection. Four β steps recover each field from the original package. This gives a contradiction at every shared Church-triple type. Independent fields give an explicit target type for that same package. The obstruction therefore supplies a finite target for a forcing construction. [Open hypothesis](../../../questions/Q093.md)

```sh
python3 -E -B research/work/Q018/shared-interface/check_terms.py
python3 scripts/check_formal.py
```

The executable checks the raw positive graphs, the three projections, counts zero through twelve, and four power orbits while their values are at most 27. The arbitrary-kind impossibility and the unbounded tower are Lean theorems. [Original outline](proof-outline.md)
