# A single declaration for all count-indexed uses of O

The observer O first quantifies over a unary type constructor H. Its input then quantifies over the binary constructor C. The input accepts a one-step method and produces the method ∀X Y.C X (H Y) → C (H X) Y. Inside O, the first projection of C serves push, and the second serves peel. Both projections use the same H throughout that call. Taking H(X) to be n arrows D→…→X recovers the exact prior count-n arrow, including its input usable by the literal Church numeral. [Scheme and conversion proof](../../../../formal/Problem5/Work/Q089Numeral.lean)

The raw program λk.(λo.k (o n₁) … (o nⱼ)) O binds O once. Every field is retained, including when counts repeat. The induction keeps the same declaration of o for the whole list. Each application takes its own instance at the indicated count. The positive source types every call at the same ordinary recursive input and output. [Universal list and source theorems](../../../../formal/Problem5/Work/Q093SharedObserver.lean)

An independent check normalizes 85 original terms, covering all lists of at most three counts among 0, 1, 2 and 3. It also replays every positive graph. The general theorems cover all finite lists and arbitrary counts.

```sh
python3 -E -B research/work/Q093/shared-observer/check_terms.py
python3 scripts/check_formal.py
```

C112 bounds each actual arrow and any finite list of actual arrows in a well-formed context. A single type with constructor quantification provides a usable instance at every count. To force the obstruction one must constrain the actual arrow at each call. Binding O once alone admits the construction above. [Remaining question](../../../questions/Q093.md)
