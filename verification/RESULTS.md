# Verification record

## Version 1.1.0

All seventeen mathematical modules and the six-statement finite-product interface compiled from the release sources against the pinned dependency cache. The declaration audit checked 34 results, including the all-argument valuation. Nanoda accepted 21,003 declarations in the combined export with the three allowed axioms. [Independent replay](v1.1.0-independent.txt)

## Earlier editions

Release 1.0.0, prepared locally on 27 November 2026 (Pacific time). The exact set of formal sources checked is recorded in [checked-sources.sha256](checked-sources.sha256). Platform-specific verifier fingerprints are in [toolchain.json](toolchain.json).

| Check | Observed result |
|---|---|
| Compiler and mathematical library | Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The nine dependency checkout revisions matched their pins, with no modifications to tracked files. |
| New project build | A new workspace started without project objects. The sixteen project modules compiled from the released sources. This first run used isolated copies of pinned upstream dependency caches. |
| Cold offline rebuild | In a second new directory, the bundled dependency archive was unpacked into local path dependencies. Both the project and all nine dependency trees began without compiled objects. With the standard Lean toolchain already installed, Lake built the required library imports and all sixteen first-party modules from source. The final build target exited successfully (6,485 Lake jobs in that target graph). On this cold build, both integer checkers, all sixteen module replays, the thirty axiom reports and independent Nanoda verification passed again. [Cold-build evidence](cold-build.txt) |
| Individual replay | Lean's kernel replayed all sixteen project modules. Each replay rechecks the module declarations against its imports. Both `Dilation` and the release entry point `PublishedStatements` also passed `leanchecker --fresh`, which replays public constants including its imports into an empty environment. [Replay output](lean-replay.txt) |
| Independent Rust implementation | Nanoda accepted the proof-term closure exported from `PublishedStatements` for 30 named declarations, including the universal starting identity, exact valuations, sharp thresholds, power-of-two conjecture, the three seven-color families and the quantified disproof. It checked 20,887 declarations. Its configuration rejects unpermitted axioms. [Axiom reports and Nanoda output](axioms-and-nanoda.txt) · [Declaration list](theorems.txt) |
| Axiom and source audit | Every listed theorem's transitive axioms are contained in `propext`, `Classical.choice` and `Quot.sound`. The sixteen original Lean sources were scanned for proof placeholders, custom axioms, native decision axioms, unsafe declarations, external implementations and kernel-check bypasses. None were found. Neither Python nor any external proof oracle is used by the theorems. |
| Coefficient computations | Both independent Python entry points reproduced their JSON byte for byte. Integer arithmetic checked the three cleared polynomials through degrees 35, 42 and 49. The boundary recurrence and odd/even controls are detailed in the proof audit. |
| Dependency source | All 9,325 archived members come from the nine upstream Git trees. The two logged ProofWidgets trace normalizations affect provenance text only. Each package's original license file is retained. |


The named manuscript and the arXiv source carry an updated author byline and AI methodology declaration. The mathematical statements and proof bodies of the sixteen checked Lean modules are preserved byte for byte. See [the proof audit](../AUDIT.md), [prior work](../PRIOR_WORK.md) and [research process](../RESEARCH_PROCESS.md) for the human-readable interpretation and scope of the literature search. Historical priority and independent human peer review have not been established.
