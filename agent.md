# Codex/Claude Agent Guidance for StochasticPDE

This file is persistent local guidance for coding agents in this repository.
Keep it stable and rule-focused; track changing blockers in `TODO.md` and local proof notes.

## Project focus and execution priority

1. Protect the Itô-calculus critical path: keep `ItoFormulaProof` and its dependency chain regression-free (currently sorry-free).
2. Prioritize deep dependency-chain blockers in `TODO.md` over peripheral example polishing.
3. Prefer work that yields reusable infrastructure across modules (`ItoCalculus`, `Nonstandard`, `RegularityStructures`, `EKMS`) instead of one-off local hacks.
4. When blocked on a core theorem, invest in missing bridge lemmas/definitions first, then return to the terminal theorem.

## Core rigor rules

1. Never introduce `axiom` (or any equivalent assumption-smuggling) in Lean code.
2. Prioritize mathematically correct definitions/statements over convenience.
3. Never use fake constructions or placeholder payloads (`True := trivial`, unjustified `.choose`, arbitrary junk terms) to satisfy types.
4. Never use `sorry` in `def` / `abbrev` / `structure` bodies.
5. Unresolved theorem-level work should remain explicit `sorry` at theorem/lemma proof sites, not hidden in structure fields or witness packs.
6. Do not "simplify" definitions if it changes mathematical meaning.
7. Do not weaken theorem statements merely to make proofs easier.
8. Diagnose blockers in this order:
   1) statement correctness
   2) definition correctness
   3) missing infrastructure
   4) proof-script/tactic structure
9. Treat type-level failures as high-priority design/infrastructure signals.
10. Computational results must be proved as theorems, not assumed as structure fields.
11. Reuse existing lemmas first: search Mathlib and local `StochasticPDE` modules before re-proving.
12. Avoid wrapper-driven assumption smuggling:
   - do not add thin wrappers that hide needed hypotheses,
   - do not bury hard obligations behind existential packaging.
13. Prefer direct, transparent theorem statements over chains of compatibility wrappers unless a wrapper has clear API value.

## Mandatory workflow

1. Test-first for nontrivial proofs: prototype in `test/*.lean`, compile, then port to working files.
2. Do not commit untested proof ideas directly into core working files.
3. After 2 distinct failed in-file proof attempts, move to a scratch file, get a compiling micro-lemma, then port back.
4. If blocked, build missing local infrastructure in the nearest relevant module/subfolder before escalating.
5. After porting changes, rerun targeted compile checks immediately.
6. After editing an imported module, run `lake build <Module>` before downstream checks to avoid stale-`olean` confusion.
7. Compile-frontier rule for each change:
   - check the touched file/module,
   - check the nearest umbrella module importing it.

## Build and tooling discipline

1. Do not run bare `lake build`; use targeted checks (`lake env lean <file>` or `lake build <Module>`).
2. Never run `lake clean` unless explicitly requested by the user.
3. Use `read_references.py` for PDFs in `references/` when needed.
4. Reuse existing terminal state efficiently; avoid leaving stale long-running commands.

## Documentation discipline

1. Keep top-level `TODO.md` and module-local TODO/progress notes aligned with current blockers.
   Keep `TODO.md` as an active task list; move historical logs to `TODO_ARCHIVE.md`.
2. Record failed proof routes and counterexamples so the same dead end is not retried repeatedly.
3. Store substantial blocked-proof attempts in `test/proofideas_*.lean` or relevant `StochasticPDE/**/Proofideas/*` notes.
4. When priorities shift or blockers are removed, update notes with the next concrete targets.
5. Keep README/module docs status-honest:
   - do not describe theorem-level placeholders as completed formalizations,
   - distinguish "proved theorem", "proved infrastructure", and "research skeleton".

## API surface discipline

1. Avoid single-line compatibility wrappers with no in-repo consumers.
2. Before adding an adapter theorem, check call sites (`rg`) and document its intended external use.
3. Prefer one canonical entry point per result family (`core` or `regularity-first`), not both, unless both are actively used.

## Practical proof tactics

1. Write proof drafts early and compile frequently to inspect goal states.
2. Split long proofs into explicit helper lemmas with stable names and clear purposes.
3. Promote reusable abstractions into shared files instead of duplicating local argument fragments.
4. Re-check nearby definitions whenever a theorem is unexpectedly difficult.
5. Keep proof scripts explicit when heavy automation becomes brittle.
6. Re-validate soundness continuously; successful compilation is necessary but not sufficient.
