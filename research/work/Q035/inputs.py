"""Print stable identifiers and readable binders for the Q035 inputs."""
import json
from pathlib import Path

SITES = Path(__file__).resolve().parents[1] / "Q034/results/sites-through-17.jsonl"


def operands():
    for row in map(json.loads, SITES.read_text().splitlines()):
        for index, term in enumerate(row["remaining"], 1):
            yield f"S{row['size']}-{index:02d}", term


def pretty(term, names=()):
    if isinstance(term, int):
        return names[term]
    if term[0] == "lam":
        name = "z" if not names else chr(ord("a") + len(names) - 1)
        return f"(λ{name}.{pretty(term[1], (name,) + names)})"
    return f"({pretty(term[1], names)} {pretty(term[2], names)})"


if __name__ == "__main__":
    for key, term in operands():
        print(key, pretty(term))
