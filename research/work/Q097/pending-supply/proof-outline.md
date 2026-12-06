# Moving pending arguments across an earlier supply

For a lambda whose body H returns a function, a later argument V may reach that function across the earlier argument U. Moving V under the binder gives (λz.H (lift V)) U. More generally move the entire list of pending arguments under z. The shift is essential for open arguments.

1. In strict System F, recover the body of an arrow-typed lambda at the actual input type even after repeated generalization and instantiation. Replay the pending argument list with Q062SpineReplay. Close transport under all raw contexts and finite iteration.
2. Test both conflict counts directly on closed source-positive terms. Compare the counts separately for H that syntactically returns a lambda and H that ends at a variable. Explain the cause of any difference. For exposed heads, try to transport the literal producer graph by changing the isolated lambda's result edge. Check selection of the moved argument and of the new result.
3. Determine whether iterating the admissible move exposes the syntactically supplied selected binder with the same operand. If the graph can gain conflicts, state the missing condition. A target transport alone cannot settle the one-way case.

The active sibling questions handle explicitly supplied open functions. Here the mathematical target is to justify when a proof for an explicit supply also proves typability of the original raw term.
