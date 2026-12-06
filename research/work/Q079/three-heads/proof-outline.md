# Plan for the exact minimum

Three calls are collected under one local binder f. The actual argument gives f a lambda producer. The first two calls of f put a fresh literal lambda and an outer variable p at the same input of that producer. Hence p is itself a producer. The call p f closes the reciprocal pair. Give the two heads the positive mutually recursive interfaces F = P → T and P = F → T. At the target give both constant functions the ordinary polymorphic type ∀X.X → T.

For the upper bound on the number of heads, color the three outside lambda results separately, and color everything else with one fourth color. The binder and arrow equations respect these colors. Only the fourth color can be selected, so only the three inner literal lambdas can contribute a conflict. C087's lower bound applied to a positive reciprocal witness then requires all three. The independent check also enumerates all eight subsets of the three calls.
