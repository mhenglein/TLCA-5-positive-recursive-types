#!/usr/bin/env python3
"""Build the paper and verify its text, links, and pinned Lean references."""
from __future__ import annotations

from collections import Counter, defaultdict
import re
import subprocess
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
PAPER = Path("paper/separation.tex")
PDF = Path("paper/separation.pdf")
REPO = "https://github.com/mhenglein/TLCA-5-positive-recursive-types/blob/"

LEAN_MACRO = re.compile(
    r"\\newcommand\{\\leanref\}\[3\]\{\\href\{"
    r"(https://github\.com/[^/]+/[^/]+/blob/)([0-9a-f]{40})"
    r"(/standalone/Problem5/)#1\.lean\\#L#2\}"
)
LEAN_LINK = re.compile(
    r"\\leanref\{([^{}]+)\}\{([1-9][0-9]*(?:-L[1-9][0-9]*)?)\}"
    r"\{(?:\\code\{([^{}]+)\}|([^{}]+))\}"
)
REPO_LINK = re.compile(r"\\hrefrepo\{([^{}]+)\}\{[^{}]*\}")
DIRECT_URL = re.compile(r"\\(?:href|url)\{(https?://[^{}]+)\}")
SPAN = re.compile(r"([1-9][0-9]*)(?:-L([1-9][0-9]*))?\Z")
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*\Z")
DECL = r"^\s*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(?:def|theorem|lemma|abbrev|opaque|instance|example|have)\s+"
Annotations = dict[int, Counter[str]]


class PaperCheckError(RuntimeError):
    pass


def run(command: list[str], root: Path) -> str:
    try:
        result = subprocess.run(
            command, cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False
        )
    except FileNotFoundError as exc:
        raise PaperCheckError(f"required command is unavailable: {command[0]}") from exc
    if result.returncode:
        output = result.stdout.strip()
        detail = f"\n{output}" if output else ""
        raise PaperCheckError(f"command failed ({result.returncode}): {' '.join(command)}{detail}")
    return result.stdout


def checked_source_urls(root: Path, text: str) -> set[str]:
    """Expand the paper's two link macros and check the named Lean declarations."""
    macro = LEAN_MACRO.search(text)
    if not macro:
        raise PaperCheckError(r"paper/separation.tex has no pinned \\leanref definition")
    lean_host, revision, lean_path = macro.groups()
    if lean_host != REPO:
        raise PaperCheckError("Lean paper links must use the canonical repository")

    urls = {url.replace(r"\#", "#") for url in DIRECT_URL.findall(text) if "#1" not in url}
    for path in REPO_LINK.findall(text):
        if Path(path).is_absolute() or ".." in Path(path).parts or not (root / path).is_file():
            raise PaperCheckError(f"missing repository file in paper link: {path!r}")
        urls.add(f"{REPO}main/{path}")

    references = LEAN_LINK.findall(text)
    if not references or len(references) != text.count(r"\leanref{"):
        raise PaperCheckError("could not read every Lean citation in the paper")
    files: dict[str, list[str]] = {}
    for path, span, code, label in references:
        name = code or label
        if not NAME.fullmatch(name):
            raise PaperCheckError(f"invalid Lean declaration name in paper link: {name!r}")
        relative = f"standalone/Problem5/{path}.lean"
        if path not in files:
            try:
                files[path] = run(["git", "show", f"{revision}:{relative}"], root).splitlines()
            except PaperCheckError as exc:
                raise PaperCheckError(
                    f"Lean paper link points to unavailable pinned source {relative} at {revision}"
                ) from exc
        bounds = SPAN.fullmatch(span)
        assert bounds is not None
        first = int(bounds.group(1))
        last = int(bounds.group(2) or bounds.group(1))
        lines = files[path]
        if not 1 <= first <= last <= len(lines):
            raise PaperCheckError(f"invalid line range {path}#L{span} in the pinned source")
        declaration = re.compile(DECL + re.escape(name) + r"(?:\s|[:({]|$)")
        if not any(declaration.search(line) for line in lines[first - 1:last]):
            raise PaperCheckError(
                f"Lean paper link {path}#L{span} does not declare {name!r} in the pinned source"
            )
        urls.add(f"{lean_host}{revision}{lean_path}{path}.lean#L{span}")
    return urls


def pdf_pages(pdf: Path, root: Path, label: str) -> None:
    info = run(["pdfinfo", str(pdf)], root)
    match = re.search(r"^Pages:\s*([0-9]+)\s*$", info, re.MULTILINE)
    if not match:
        raise PaperCheckError(f"pdfinfo did not report a page count for {label}")
    pages = int(match.group(1))
    if pages != 4:
        raise PaperCheckError(f"{label} must have four pages; found {pages}")


def pdf_text(pdf: Path, root: Path) -> tuple[str, ...]:
    text = run(["pdftotext", "-layout", "-enc", "UTF-8", str(pdf), "-"], root)
    pages = text.split("\f")
    if pages and not pages[-1].strip():
        pages.pop()
    return tuple(re.sub(r"\s+", " ", page).strip() for page in pages)


def pdf_annotations(pdf: Path, root: Path) -> Annotations:
    annotations: Annotations = defaultdict(Counter)
    for line in run(["pdfinfo", "-url", str(pdf)], root).splitlines():
        fields = line.split(None, 2)
        if len(fields) != 3 or fields[1] != "Annotation":
            continue
        url = fields[2].strip()
        if not url.startswith(("http://", "https://")):
            raise PaperCheckError(f"unsupported embedded PDF link: {url!r}")
        annotations[int(fields[0])][url] += 1
    return dict(annotations)


def compare_outputs(
    checked_text: tuple[str, ...],
    built_text: tuple[str, ...],
    checked_annotations: Annotations,
    built_annotations: Annotations,
) -> None:
    for page, (checked, built) in enumerate(zip(checked_text, built_text, strict=True), 1):
        if checked != built:
            raise PaperCheckError(f"checked-in PDF text differs from the fresh build on page {page}")
        if checked_annotations.get(page) != built_annotations.get(page):
            raise PaperCheckError(f"checked-in PDF links differ from the fresh build on page {page}")


def check(root: Path = ROOT) -> None:
    checked = root / PDF
    source_urls = checked_source_urls(root, (root / PAPER).read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory(prefix="paper-check-") as temporary:
        run(["tectonic", "--outdir", temporary, str(PAPER)], root)
        built = Path(temporary) / PDF.name
        pdf_pages(checked, root, "checked-in paper")
        pdf_pages(built, root, "fresh paper build")
        built_annotations = pdf_annotations(built, root)
        embedded = {url for page in built_annotations.values() for url in page}
        if embedded != source_urls:
            raise PaperCheckError(f"URLs differ between TeX and PDF: {sorted(embedded ^ source_urls)}")
        compare_outputs(pdf_text(checked, root), pdf_text(built, root),
                        pdf_annotations(checked, root), built_annotations)


def main() -> int:
    try:
        check()
    except (OSError, PaperCheckError) as exc:
        print(f"FAIL: {exc}")
        return 1
    print("PASS: four-page paper text, embedded links, and pinned Lean references verified")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
