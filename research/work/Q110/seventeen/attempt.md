# A bounded experiment at seventeen nodes

[Scope](https://github.com/mhenglein/TLCA-5-positive-recursive-types/issues/112#issuecomment-7678847882).
Base 904ad2b. The size-16 coverage replay is separate.

Use C167 with the original two tests, the three redex cuts and the
repeated head inequality of C171. Avoid generating an entire large
operator when its argument must be a variable. Only applications can
serve as such operators. Split them before enumerating their children.

Compare the ordered survivors at 16 with the C167 export after an
independent C171 filter. Check both counts against the structural
recurrence. At 17 classify each graph, verify the negative walks, and
look for positive cases beyond the existing strict System F search.
Every reported count is computational. This experiment supplies no
bound. Interrupted results are unknown.
