# Replaying the 40 source exclusions

From the repository root run `python3.12 -B research/work/Q116/check_prunings.py`. It regenerates all the proper prunings, extracts the 40 negative terms in the checked order and compares their generated Lean source byte for byte. Its temporary export is removed automatically. [Complete replay](../check_prunings.py)

To regenerate the Lean file from a saved JSON array, run `python3.12 -B research/work/Q116/negative/certify_pruning.py --input /path/to/negative.json --write`. The generator reuses the raw-equation certificate construction from size thirteen. Each term is paired with its own unrestricted source exclusion. [Generator](certify_pruning.py) · [Theorems](../../../../formal/Problem5/Work/Q116PruningNegative.lean)
