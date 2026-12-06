# A shared callback with two unequal gaps

Define P=λr y.r, Lₐ=λr.r a, Fₚ=λg y.g(p(g(g y))) and W=λp l x.(λf.(f l)((f p)x)) Fₚ. The candidate is M=λa.W P Lₐ. W has ordinary type (o→o)→(o→o)→o→o. Assigning R=μX.o→X to the ordinary base gives a positive typing for the identical M. Applying M to fresh a,x reduces in twenty β-steps to λy z.x. Every rigid stack result would therefore add two layers. [Term, positive derivation and both reduction paths](../../../../formal/Problem5/Work/Q109UnequalGaps.lean)

## Keep the shared function bound

Two outer contractions reach λa x.(λf.(f Lₐ)((f P)x)) Fₚ with p replaced by the literal P inside F. The f binder and both real calls survive this reduction. In its operand F, keep g as a variable and contract just P(g(g y)). The resulting body is g(λz.g(g y)). One g consumes the result of g directly. Another consumes a lambda whose body is a completed call to the same g. These are the gaps of lengths zero and one.

A right spine counts output arrows, skipping universal binders. Its terminating head is the leftmost variable in the remaining neutral constructor. A fixed terminal head keeps the count exact under a substitution that preserves that variable. Every type with n such arrows retains at least n after arbitrary constructor substitution. Introducing or instantiating a universal in the *term typing* also retains this lower bound. [Seed/result lemma](../../../../formal/Problem5/Work/Q109GapSpines.lean) · [Exact and lower bounds](../../../../formal/Problem5/Work/Q109EndpointBounds.lean)

## Exclude every opened arrow telescope

Suppose the generic declaration of g converts to ∀κ₁…κᵣ.A→B. Suppose the generic body has both gaps. Under one substitution for the ambient constructor variables, P has this declaration. Under another substitution, λr.r u has it, for any actual argument u. Freshly open the r universal binders in both cases. Write s,t for the right-spine counts of A,B before specialization. Divide the constructor variables into the r local ones and the surrounding ambient ones.

- If A ends at a local variable, arbitrary ambient substitution preserves s exactly, including after the variable r is used once. Peel then forces the specialized B to have exactly s−1 arrows. Its generic lower bound t gives t+1≤s.
- If B ends at a local variable or a variable bound inside B, arbitrary ambient substitution preserves t in the B of the opened push arrow. Push puts a lambda in front of its argument, whose every typing retains at least s arrows. Hence s+1≤t.
- If A ends at an ambient variable or a variable bound inside A, each ordinary use of g in the generic body has input height exactly s. If B ends at an ambient variable, the output of each such call keeps height exactly t, even after further polymorphic instantiation. Other cases still retain the lower bounds s and t.

These pairs of alternatives exhaust the normalized constructors. For local A and ambient B, the zero gap gives s≤t, contradicting peel. For local A and local or internally bound B, push and peel give opposite strict inequalities. For exact input and ambient B, the two gaps give s=t and s=t+1. For exact input and local or internally bound B, the zero gap gives t≤s, contradicting push. This proves `excludeOpened` with arbitrary finite kinds and independent ambient substitutions. There is no assumption about the seed’s type. [Four-case theorem](../../../../formal/Problem5/Work/Q109TelescopeObstruction.lean)

This milestone assumes a genuine opened arrow telescope with the two operation typings. Moving from a hypothetical typing of M to these hypotheses requires the common callback origin, the telescope shape and its opening under both substitutions. Those have separate work assignments in issue #111. The four-case theorem alone does not establish separation.

From `formal/` run `lake build Problem5.Work.Q109TelescopeObstruction` and `lake env leanchecker Problem5.Work.Q109TelescopeObstruction`. [Coordination and current status](https://github.com/mhenglein/positive-recursive-types/issues/111)
