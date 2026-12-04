# Contributing research

Use the [Problem 5 issue queue](research/INDEX.md) to choose independent work. Read
`AGENTS.md` for the full operating rules.

## Choose and claim work

1. Read `research/problem.md`, `STATE.md`, and the relevant records.
2. Find an open obligation or a useful next step in an existing approach.
3. Search issues and approach history before repeating an idea.
4. Post a scoped issue claim before non-trivial work:

```text
Actor/session and role:
Related approach, claim, experiment, or conjecture:
Status: ACTIVE / READY_FOR_INTEGRATION / BLOCKED / SUPERSEDED / ARCHIVE / INTEGRATED
Base commit; branch/worktree; pushed HEAD:
Exact question and deliverable:
Owned write paths:
Read-only or excluded paths:
Dependencies and limits:
Validation plan:
Local-only work: unpushed / staged / unstaged / untracked / not inspected
```

5. Use the record registry for current status and ownership. An issue refines a
   task; it does not replace the registry.

## Record an attempt

Use `templates/attempt.md` for every meaningful investigation, including a
failure or an inconclusive result. Include the exact statement, assumptions,
commands or proof, result, evidence, and what the result does not establish.

```sh
python3 scripts/research.py new A "Short route name"
python3 scripts/research.py lookup A001
python3 scripts/research.py build
```

Use `templates/proof-outline.md` before substantial supporting implementation
or formalization. A cheap falsification test can begin before the outline is
complete.

## Share a result across issues

Keep the derivation or counterexample in your issue's repo files and link it from the question record. In the GitHub handoff, give the receiving issue a short message it can use without access to your chat:

- **Result and scope.** Write the literal subject and judgment, or the exact quantified statement. Say what you proved, ruled out, or left open.
- **Evidence.** Give the pushed commit, a file link at that revision, and a theorem or page locator. Include the check you ran.
- **Use in the receiving issue.** Name the receiving issue, which premise it can reuse, when the result applies, and one next test.

Post the handoff on your issue. The coordinator links reusable results from the receiving issue and records reviewed evidence on main. A negative result about a candidate or translation can be integrated while the question stays open. See the [first pair of handoffs](https://github.com/mhenglein/positive-recursive-types/issues/13) for this project.

## Verify and hand off

Run the smallest relevant checks, then the full base check when practical:

```sh
python3 scripts/check.py
python3 scripts/check_formal.py
git diff --check
```

For a reproducibility handoff, include the exact commit, changed paths,
commands, results, source hashes, remaining obligations, and released or
retained file claims. `READY_FOR_INTEGRATION` means a pushed, commit-pinned
contribution with this evidence. It does not mean an agent stopped working.

The integrator rechecks the current combined tree, updates affected ledgers and
indexes, and records the final main commit. Do not promote a claim because an
issue closed or a test passed.
