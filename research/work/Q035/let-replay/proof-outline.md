# Q035 · Let replay for the literal fixed observers

Translation chat, 5 December 2026. Base `b7e516332310acf2285bc9217239b3f17e54516d`. The input is the coordinator's published list, not an enumeration of terms.

Read each closed λz.body. Remove a direct application of the marker z while tracking its position under every binder, and retain a mark on that argument in the replay. At the exposed redex (λx.b) v, infer the type of v before b. Generalize exactly the variables free in the type of v and absent from its environment. Give every use of x its own instance. Rebuild the original lambda application using universal introduction on v and universal elimination at the occurrences of x.

Check the evidence using only proper variables, arrows and kind-* universals. Q012.marksType inserts the marker at its original position without changing the body type. Bind the marker at P and apply the literal observer λk.k I. Compare the resulting operand to the published raw de Bruijn input. A failed inference or literal comparison confers no typability verdict.

## Checked outcome

`allSize17AtP` produces the prescribed P input for all 35 operands, and `allSize17` types all 35 original applications. The [attempt](attempt.md) records the input blob, coverage by argument, the actual quantifiers for captured variables and the limits.
