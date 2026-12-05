# Can a Church-pair state force one successor-stable observer input?

**Date and scope.** 2026-12-05, Q018, issue #20. Base `b787e594ae1bb4b4bf8a38cf23ea727d76ce7dc3`. This tests the word version of Q005's successor question. The witness would need one *usable word type* containing the empty word and closed under the update. [Previous all-kinds bound](../Q005/round-four/word-spectrum.md)

## Exact question and verdict

Suppose a finite pure program stores a word and an observable result in a Church pair. It initializes the word to empty, iterates the same update and observes the word at every step. Must every Fω typing give the *stored word* one type closed under this update?

**No for this program.** There is one fixed state type B with Seed:B and Update:B→B, and a single ordinary Church-numeral input admitting every iteration count. The pair hides a constructor parameter recording a bound on the word's height. The observer accepts each unpacked field at a specialization depending on this parameter. This is a direct Fω typing of the same term. A second program explicitly exports the word before observing it. A set of counts fits one of its inputs iff the set is finite. Both programs satisfy the exact positive one-output-cycle test. Neither separates the calculi. [State types, exact bounds and projection exclusion](proof.md)

## Subjects

Use K=λr y.r, L=λr.r a and the two-call observer Cₐₓₕ=λw.h (w K L x) (w L K x), with a,x,h bound in the final program. Set ε=λp l z.z and G=λw p l z.p (w p l (l z)). For given g,c,j define the literal subexpressions

    U = λb k.b (λw r.(λu.k u (j r (c u))) (g w))
    B₀ = λk.k ε (c ε)
    Last = λw r.r
    First = λw r.w.

The primary program instantiates g and c only once. It forces two initial updates before allowing the externally supplied count n to iterate the same update further.

    Run = λg c n j.(λu.n u (u (u B₀)) Last) U
    P   = λa x h.(Run G) Cₐₓₕ.

The sole program change of interest in the companion is where the observation occurs. It exports the first field and passes it to c. Count n is made the first binder to state the restriction on its input directly.

    Run′ = λg c n j.(λu.c ((n u (u (u B₀))) First)) U
    P′   = λn a x h j.Run′ G Cₐₓₕ n j.

All abbreviations expand as written, without a term-conversion rule. In particular U passes the *same* updated u to the continuation and to c. In P the old observation r contributes to the new result through the free combiner j. With a Church numeral m the result is the left-associated accumulation by j of the observations at stages 0 through m+2. At stage s the word is +ˢ−ˢ, so its observation reduces to h (λy₁…yₛ.x a … a) x, with s copies of a. P′ returns only the observation at stage m+2.

## Positive typing and graph checks

Choose free type atoms q and O, R=μr.q→r, E=R→R and W=E→E→R→R. Give a:q, x:R, h:R→R→O and j:O→O→O. The two steps K and L have type E by one fold and one unfold. Thus ε:W, G:W→W and Cₐₓₕ:W→O. For P, choose the ordinary Church pair with fixed answer O, namely B=(W→O→O)→O. The seed has B and the update has B→B. Last:W→O→O, so the result has O. Lean checks the positive typing of the identical pure subject underlying the target certificate. For P′, change the pair answer to W, giving B′=(W→O→W)→W. The seed and update still type, First now returns W, and c consumes that result at O. These judgments use n:(B→B)→B→B or the corresponding B′ type.

The graph replay starts again from named term syntax and constructs the literal de Bruijn terms. P has 36 classes with sole cyclic class 30=(26,30). P′ has 37 classes with sole cyclic class 29=(25,29). Both classes occur at a lambda and as a function. In both cases the domain cannot return to the cyclic vertex. The checker replays the finite source certificate for every vertex. Starting with the two explicit updates matters: the direct aggregate program with neither warmup has two marked cyclic vertices. Two warmups keep the real empty initial word and put the program inside #16's exact fragment.

    PYTHONDONTWRITEBYTECODE=1 python3.11 research/work/Q018/graph.py

The replay also compares the full β-normal forms of both programs at all counts 0 through 7 with the claimed observations. This is a finite check; induction on the update gives the operational identity for arbitrary m. [Graph and reduction replay](graph.py) · [Source and target judgments](../../../formal/Problem5/Work/Q018Successor.lean)

## Limits and next obligation

An unbounded family of literal words can live in one fixed package type. A fixed word decoder that retrieves them all at a domain usable by C is impossible. The companion program forces the export but then loses unboundedness of a single count input. A separator by this route still needs to force both conditions in the same target derivation. Whether any other positive finite client does so is **UNKNOWN**.
