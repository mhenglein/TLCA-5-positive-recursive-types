# Q039 proof outline · Invert one substituted occurrence

Base `44e5753242c5ceabba426543be8e817f098c7244`. Translation chat, 5 December 2026.

Follow a typing derivation of the reduct at its prescribed context and output. Separate the unique substituted occurrence from every unaffected variable. Extract an argument typing and a reconstruction that accepts any declaration from which the designated variable has the extracted type. Under a term binder, invert the shift on the argument to remove the local binding. Under a constructor generalization, quantify the extracted type at the same kind. Inside the rebuilt body, open the variable's new universal with the fresh constructor. These two operations should also cover open arguments without changing ambient variable declarations.

At zero uses require a typing of the erased term in the local target context. Extend exact linear expansion through all compatible term contexts using the original typing rules, then combine with positive subject reduction and strict size decrease. Check separately what minimality implies at an erasing site with a captured free variable. Test nonlinear expansion and distinguish a failure at a prescribed context from an all-types exclusion.

## Completed route

`linearExpansion` discharges the extraction obligation for unrestricted open arguments. `erasingIff` captures the exact local premise; `erasingTypableIff` uses a common bottom context for the root's existential version. The compatible theorem `compatibleIff` and direct source theorem `Source.reduction` give shrinking at every covered site. `minimalRedex` quantifies over every one-hole context of a smallest separator. The open-erasure control refutes the independent-typing strengthening through capture. The nonlinear control uses the one-step contractum of KW-FSD §4.2. [Completed proof and limits](attempt.md)
