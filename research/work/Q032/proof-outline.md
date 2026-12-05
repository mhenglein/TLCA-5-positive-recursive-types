# Q032 proof outline · One declaration for c

Base `8be5dff234b17ffcd233dd279602d8c41149918c`. Translation chat, 5 December 2026.

The input is the literal joined callback from issue #34, including every application that defines a let. The goal is a source typing and a target typing of the closed F[V] I. First check the source under the previously verified J,K,S types. For the target put N(T)=T→Q, A(f)=∀X.N(f X) and L(f)=∀Z.N²(A(f)), with Z fresh and unused. Test c and t at ∀f.N²(A(f)), w and V at ∀f.N²(L(f)). The identity constructor makes A(f) the seed scheme. A constant constructor with value N(A(g)) makes A(f) convertible to L(g). Each instance must type the exact occurrence under its original binder. The final two calls need one V declaration and one shared type for y, inhabited by the actual closed argument W. Verify the fixed observer applied to the operator directly. A witness typing rules out separation for this literal only.

## Outcome

All links in this route are now Lean theorems. The shared final width is D=N(L(H(id))) with H(g) constant at N(A(g)). W inhabits D. The two uses of V at that width use instances at H(id) and id. The [completed attempt](attempt.md) gives the ordinary derivations and scope.
