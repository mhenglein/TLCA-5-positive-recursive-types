# Normal positive clients of both stream operations

Choose any finite simple element type D and put R=μX.D→X. Let H be closed, β-normal and positively typed at (R→R)→(R→R)→A. Both the positive calculus and strict Curry System F type the original program λa.H K (λr.r a). A can be any positive type. Other recursive types in the derivation and the number of uses of each operation are unrestricted. [Same-term theorems](../../../../formal/Problem5/Work/Q107NormalJointClients.lean)

## How peel fits the tower proof

Translate the atoms of D to ⊥=∀X.X and preserve its arrows to obtain E(D). Let T₀=⊥ and Tⱼ₊₁=E(D)→Tⱼ. A declaration is admissible here if for every requested output height n there is a threshold m such that every input height j≥m admits an output Tₖ with k≥n. The threshold comes before the choice of j. This property also holds for the earlier nondecreasing tower actions.

K has declaration ∀X.X→E(D)→X. Its thresholds are m=n. The open term λr.r a, under a:E(D), has declaration ∀X.(E(D)→X)→X. Its thresholds are m=n+1. Every call reads the same declaration for the operation. If a result must be tall, the induction asks the preceding stream expression for an input above the threshold. The term does not need to realize both transitions on every index of one family.

The source induction follows actual fold and unfold rules and retains the previous proof for simple element operands. Any finite list of such qualified declarations can serve a closed β-normal client accepting that many stream endomorphisms. A neutral term before the last expected lambda must admit all proper types in the interpretation. A stream operator or a stream value has a different positive head type at that position. This covers η-short terms without expanding them. [Finite list theorem](../../../../formal/Problem5/Work/Q057SimpleStream.lean)

## Consequences and scope

For a closed ordinary H:(o→o)→(o→o)→τ, replace o by R. Normality gives strict System F typing for its original supplied term at every ordinary result type τ, even when every ordinary derivation equates all four atom roles. If H reaches such a normal client by the compatible linear and safe erasing reductions of Q039, the original supplied term keeps the resulting Fω typing. The finite-list theorem requires normality of H itself. Normalizing just the final program cannot justify a typing of its original syntax. The target here is existential and the captured variable has type E(D); C134’s independently prescribed rigid stack interface still has an open existence question.

From `formal/` run `lake build Problem5.Work.Q107NormalJointClients` and `lake env leanchecker Problem5.Work.Q107NormalJointClients`. The proof uses only the existing strict F rules, their checked embedding, and full Fω expansion for the stated reduction class. [Earlier single-input theorem](../../../claims/C065.md) · [General ordinary question](../../../questions/Q055.md)
