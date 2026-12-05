# The principal graph decides whether the two-level typing proof applies

For a closed term, a link in its least producer-only graph rules out **every** admissible choice of labels and both level sets. Conversely, if there is no link, the principal graph itself supplies such a choice. This characterizes the proof method exactly. It gives a strict System F typing in the successful case. Some terms outside the method have target typings, including 22K in Fω. [Lean proof](../../../formal/Problem5/Work/Q072CanonicalCut.lean) · [Issue #74](https://github.com/mhenglein/positive-recursive-types/issues/74)

## What can vary

An annotation assigns labels to binders, results and actual arguments of the unchanged raw term. Each variable must read its bound declaration. Each lambda and each call carries its actual arrow triple. A label that contains a lambda has one arrow pair. Other labels may have any number. The alternate annotation can add edges, mark extra producers or calls, identify vertices and choose extra selected labels. The two-level condition still requires a low input and a high head whenever a selected lambda has a selected input. It propagates low status through outputs of selected producers.

## Proof

1. Recover a label for every literal site from the alternate annotation. Induction under binders shows that every bound occurrence and its declaration have equal labels in the alternate annotation.
2. Equality of the recovered labels is an equivalence. Whenever two equal heads meet a lambda, determinacy forces equality of their two inputs and their two outputs. Leastness therefore gives a map from the principal quotient into the alternate labels. The map preserves every raw arrow, lambda producer and call. It need not be injective or hit labels that the alternate annotation added.
3. Map the selection derivation, the two conflicts and every step of a link. The image is still a link when both endpoints map to the same label. In any feasible two-level assignment, the first conflict's input must be low. Every step preserves low status. The second head must be high. This contradicts existence of the link.
4. Conversely, take the principal graph itself, the least selected classes, and the output descendants of conflicting inputs as low. With no link these choices satisfy the two-level conditions. Combining this with the existing term induction types the original subject.

The equivalence requires only that all variables of the term are bound. It assumes neither a positive source typing nor normalization. The converse is about existence of an annotation and an assignment meeting these rules. A different target typing proof may type the same subject. The mathematical quotient is defined in Lean; the Python generator's general correspondence is separate. [Canonical graph](../../../formal/Problem5/Work/Q071Principal.lean) · [Five literal replays](../Q071/replay.py) · [Two-conflict follow-up](../../questions/Q068.md)
