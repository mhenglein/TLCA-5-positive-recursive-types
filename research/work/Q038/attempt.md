# A negative source cycle rules out a typing

Q038 · 2026-12-05 · obstruction chat · completed. Base `44e5753242c5ceabba426543be8e817f098c7244`. [Proof outline](proof-outline.md) · [Lean declarations](../../../formal/Problem5/Work/Q038SourceSemantics.lean)

## Exact question and result

**Proved.** For every source environment Γ and every source type A, the literal Q037 encoding of K has no derivation at A in Γ. The original K has the ordinary type α→β→α. The same construction on I has the source type α→α. The stronger reusable result excludes a positive typing whenever a checked graph of the literal term has a directed closed walk with an odd number of input edges.

## Source interpretation

A path is an infinite sequence of input and output directions. A value is a predicate on these paths. The arrow of predicates U and V evaluates on an input-prefixed path by complementing U on its tail. On an output-prefixed path it evaluates V on the tail. Testing both prefixes recovers U and V, using classical logic for the complement. This gives `arrowInj`. For any A and B, equality A=arrow A B contradicts the predicate's truth value on the all-input path. This gives `noInputLoop`.

Free type variables receive arbitrary values. For μX.B take the intersection of the predicates S with ⟦B⟧(S) ⊆ S. The variance induction handles positive and negative occurrences, reversing direction in the arrow input. At an inner μ, pointwise ordering of two body functions orders their intersections of pre-fixed predicates. This argument works even before proving that the functions are monotone. For a valid μ binder, positivity at index zero gives the needed monotonicity. Its least pre-fixed point is then a fixed point. No contractivity or bound on μ nesting is assumed. `denoteRename` and `denoteSubst` commute the interpretation with de Bruijn renaming and substitution, including the lifted substitution under binders. Consequently `unfoldValue` equates both sides of each permitted fold and unfold.

For every derivation h of Γ ⊢ m:A and every valuation e, `sourceEquations h e` gives a semantic derivation with the same literal m, context entries ⟦Γ⟧ and result ⟦A⟧. A variable reads its declaration. A lambda chooses its input and body result. An application chooses one common value for its argument and its function's input. Fold and unfold preserve the value of that occurrence. This also works if Γ has unused invalid entries. The unfold case uses the imported `Q001Basis.resultValid` on its actual premise.

## Literal K and the controls

Write I=λx.x, K=λx y.x and L=λk.k I. In the code for K the head is H=λl a.l (λx.l (λy.x)); its second parameter is unused. The subject is L (λz.z H I I), with applications associated to the left. The entire argument is in the scope of z. The Lean proof unfolds precisely this literal syntax.

The outer L forces z to take the value of an identity, an endomorphism. Thus z H and H share the same value. The first supplied I then forces H's l parameter to have an endomorphism value U→U. The two occurrences of l therefore return U. Let X and Y be the two inner lambda inputs. The outer call needs U=X→U, and the inner call needs U=Y→X. Injectivity gives X=Y and U=X. Substitution yields U=U→U, contradicting `noInputLoop`. This calculation is independent of the graph enumerator and of source β subject reduction. The Q037 control script independently labels the input self-edge at vertex 5. `encodedKExcluded` proves the prohibition in every context from the source typing rules themselves.

`originalK` and `encodedI` give positive derivations. `bareSelfExcluded` rejects λx.x x through a checked graph edge: both occurrences read the same binder. `evenControl` exhibits a model of two alternating input edges, using the always-true and always-false predicates. Merging these vertices would introduce a false obstruction. `mixedOddControl` rules out a graph with an output/input cycle and no input self-edge.

## Graph contract and scope

`rawAssignment` assigns a value to each literal subterm occurrence and lambda input. `RawLaws` checks each variable against its actual binder or free declaration, each lambda against its body, and each application against both operands. A graph may use any vertex type. Each outgoing entry is absent or an ordered input/output pair. `Supported` requires a representative source site per vertex and a proof that every raw assignment satisfies each claimed edge. This prevents extra identifications based only on matching infinite tree shapes. Arrow injectivity can justify decomposition of equal arrows. Edges irrelevant to the cycle may be left absent.

A `Walk` proves each edge in its direction. `walkValue` tracks complement parity along any finite word. For a closed walk, take the infinite periodic repetition of the word. Prepending one copy gives back that very path. Odd input parity forces a predicate to equal its complement there. `excludesByCycle` combines a supported graph and such a walk to exclude every positive typing, including for open terms. The empty word has even parity.

This formalizes the semantic necessity argument, with explicit certificates for a graph's connection to its term. The [C010 proof](../Q004/signed-graph.md) also gives a decision procedure and a positive reconstruction from absence of odd cycles. Correctness of the Python graph builder for all inputs and the construction in that converse are outside these Lean declarations.

## Verification and next question

From `formal/`, build and replay the new module with `lake build +Problem5.Work.Q038SourceSemantics` and `lake env leanchecker Problem5.Work.Q038SourceSemantics`. All 19 public theorem readbacks use at most `propext`, `Classical.choice` and `Quot.sound`. At the repository root, run `python3.11 research/work/Q037/check_controls.py` to compare the three literal terms with the graph script. This finite replay is separate from the unrestricted theorems.

On the branch base, the full formal audit passed under Lean 4.33.1 for 452 registered declarations plus the positive and Fω row replays. The new module passed its separate kernel replay. The infrastructure check passed 34 of 36 tests. Two fixture tests omit the Q035 replay script invoked by the copied formal checker. Both failures reproduce from the untouched base's test and checker files in an isolated temporary directory. The coordinator owns those shared files.

For [#42](https://github.com/mhenglein/positive-recursive-types/issues/42), the interface is `Equations`, `sourceEquations`, `arrowInj`, and `noInputLoop` in `Problem5.Work.Q038SourceSemantics`. The next question is whether a semantic derivation of a positively typed Q037 code forces enough uniformity in the two helper values to type its erased term in Fω at every size.
