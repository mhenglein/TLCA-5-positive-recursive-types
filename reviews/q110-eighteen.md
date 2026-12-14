# Independent review of the size-18 search

The reader checked the prefix range, splits and binder arithmetic,
including the smallest left size, variable arguments, the head test,
local use and demand, and the two projection cases. The scanner permits
a six-node operator at prefix length zero. C179 would let it skip
that split. No such term reached the size-18 output.

The comparison at 17 checks a different generation strategy against
C175 and compares the full subject-to-verdict mapping. It shares
earlier semantic helpers and the input export. It does not give an
independent proof of generation or a kernel theorem about size 18.

The reader confirmed 145,781 subjects, 114,796 odd walks, 30,985
graph passes, 286 strict misses, 261 subsequent unary trees and 25
remaining cases. The known 18-node control is among those 25.
No typing or exclusion follows from failure of these searches.
The separate proof for the fifth subject does not assume anything
about the scanner.
