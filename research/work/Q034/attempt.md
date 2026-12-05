# A necessary shape at the unique occurrence of z

Master thread, Q034, #36. Base `29aed75`. Full-kind target proof. [Lean module](../../../formal/Problem5/Work/Q034NeutralObserver.lean).

In a closed normal V=λz.b with exactly one occurrence of z, the fixed observer L V has an Fω typing whenever b has no subterm **(z (λx.e)) u**. Variables use the correct shifted index beneath any number of lambdas. This covers all sizes, including z unused as a function, a single argument, and any arity with a neutral first argument. Thus every separator in this complete class has at least one lambda followed by a further argument at that same use of z.

Assign z:P=∀X.X→X and every other ordinary binder ⊥=∀X.X. A neutral whose head is one of those other binders can take any proper type. To type an application, give its head the arrow from the inferred argument type to the required result. When z is applied directly, specialize P to the inferred argument type; if that argument can take any proper type, the resulting call can too. Introduce fresh binders at ⊥ for abstractions. This gives the sound typing invariant of the four-case structural classifier.

For the coverage step, a normal expression without z is either a lambda with some type or a neutral that can take all proper types. In a failing application with an otherwise typed head and argument, the head would have to be a previous single marker application with a non-flexible argument (a syntactic lambda head is impossible by normality). That first argument contains no occurrence of z, since the whole term uses z only once. It must therefore be a lambda. This yields precisely the indicated subterm.

`typesWithoutSite` constructs V:P→t and L V:t under empty contexts. `requiredSite` and `siteCriterion` place the restriction on the original existential separator question. `neutralFirstControl` checks λz y.z y y, and `siteCanType` types the opposite control λz.z I I even though the site is present. The condition rules candidates out. It cannot certify Fω failure by itself.

Run `cd formal && lake build Problem5.Work.Q034NeutralObserver && lake env leanchecker Problem5.Work.Q034NeutralObserver`. Apply the condition to the independent size census in #35. For inputs with a protected lambda followed by further arguments, the next task is to constrain the possible types of that lambda in the surrounding positive typing.
