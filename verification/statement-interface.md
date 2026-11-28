# Statement-only challenge

`Challenge.lean` exposes six statements independently of the main proof modules. It imports only Mathlib and defines the count as a coefficient of a finite geometric product. The solution proves that this count agrees at every natural index with the count used by the paper. The six intentional `sorry` placeholders occur only in this challenge template. The solution and all seventeen mathematical modules contain zero proof placeholders. Each challenge statement has an identically named theorem in `Solution.lean` with a proof and the same type. The challenge module is absent from the solution's imports.

The first five statements cover both even-color formulas, the sharp boundary witness, the printed 5.5, the three seven-color residues at every natural argument, and the negation of the printed quantified 5.6. The three exact odd-argument orders are separately checked by `BinaryDilation.seven_odd` in the original verification.

For the v1.0.1 interface, the two files elaborated in separate Lean environments against the pinned toolchain. The solution passed Lean kernel replay. Nanoda accepted the independent proof-term export for the five interface statements, with 20,829 declarations and the same three permitted axioms. The broader 30-declaration audit accepted 20,887 declarations. These are different export selections. The v1.0.1 local environment did not include the standalone Comparator CLI.

On November 28, 2026, the [official Palomar mechanical preflight](https://github.com/sarveshkapre/exact-dilation-valuations/actions/runs/46130785883) passed for [commit 889ab86](https://github.com/sarveshkapre/exact-dilation-valuations/commit/889ab86c9163f405a2ee8c2e457ff69118d85450). Comparator checked the five theorem statements and both finite-product definitions. The external con-ron kernel accepted 19,578 declarations. The report lists no errors or warnings. This is a preflight run in the author’s public repository.

To rebuild the interface in a prepared offline proof workspace:

```sh
lake build Challenge Solution
lake env leanchecker -v Solution
```

The JSON file `comparator.json` names both modules and all six theorem statements and both finite-product definitions. The original development's file hashes remain listed in `verification/checked-sources.sha256`. The REUSE license annotations identify their copyrights without changing those checked sources. [Comparator](https://github.com/leanprover/comparator) · [Formalization metadata standard](https://github.com/mathlib-initiative/formalization.yaml)

Version 1.1.0 adds `DilationChallenge.sevenAllScales`, the exact valuation at every positive argument and every scale from five onward. The earlier hosted preflight applies to its linked commit.
