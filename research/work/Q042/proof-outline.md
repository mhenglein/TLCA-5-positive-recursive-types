# Q042 proof outline

Given a derivation of the raw semantic equations with one consumer label F, arrow injectivity fixes one input D and output C as soon as an application exists. No input self-loop gives D≠F. For C≠F label F by a single indexed arrow and every other value by a store. Translate with Q012RoleGraph.

For F=D→F, assign an F-valued declaration bottom, and allow every other declaration an arbitrary proper target type. An F-valued expression gets a finite spine U₀=bottom, Uₙ₊₁=∀X.X→Uₙ. At an F lambda, introduce an arbitrary X for the D binder, derive its F body at some Uₙ, and generalize X. At an application, synthesize any type for the argument and pop the function's top universal at that type. An empty spine instantiates bottom directly. Other lambdas may choose bottom for their binder and use the body's actual result. Check the literal source syntax and the case D=F→G independently. This proof is intended to need only System F in the residual case.
