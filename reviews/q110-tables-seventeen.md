# Independent review of the size-17 tables

The reader checked 220821b against the original export, the ordered
miss indices and the generated aggregate. All 56 direct entries
are in the right positions and the strict complement has 7,241
entries. All 58 generated target modules passed kernel replay. The
reader checked both axiom-free equalities and the three aggregate
axiom sets, and confirmed that the size-16 implementation supplies
the generator rather than any subject.

The reader requested a check of verdicts and global order. The
[runner](../research/work/Q110/tables-seventeen/replay.py) now checks
both and also checks size, scope and duplicates. The existing input
records matched exactly. Reproduction uses a fresh checkout to
avoid inheriting unrelated Lake caches. The target and negative
runs can share the freshly built dependencies.

The proof is about members of two exact lists. Total coverage of
least separators requires a separate argument.
