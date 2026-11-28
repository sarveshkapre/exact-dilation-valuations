# Statement-only challenge

`Challenge.lean` exposes five statements independently of the main proof modules. It imports only Mathlib and defines the count as a coefficient of a finite geometric product. The solution proves that this count agrees at every natural index with the count used by the paper. The five intentional `sorry` placeholders occur only in this challenge template. The solution and all sixteen mathematical modules contain zero proof placeholders. Each challenge statement has an identically named theorem in `Solution.lean` with a proof and the same type. The challenge module is absent from the solution's imports.

The five statements cover both even-color formulas, the sharp boundary witness, the printed 5.5, the three seven-color residues at every natural argument, and the negation of the printed quantified 5.6. The three exact odd-argument orders are separately checked by `BinaryDilation.seven_odd` in the original verification.

For the v1.0.1 interface, the two files elaborated in separate Lean environments against the pinned toolchain. The solution passed Lean kernel replay. Nanoda accepted the independent proof-term export for the five interface statements, with 20,829 declarations and the same three permitted axioms. The broader 30-declaration audit accepted 20,887 declarations. These are different export selections. The standalone Lean Comparator CLI was unavailable in the verification environment. Its configuration is provided for readers, and no Comparator run is claimed.

To rebuild the interface in a prepared offline proof workspace:

```sh
lake build Challenge Solution
lake env leanchecker -v Solution
```

The JSON file `comparator.json` names both modules and all five theorem statements and both finite-product definitions. The original development's file hashes remain listed in `verification/checked-sources.sha256`. The REUSE license annotations identify their copyrights without changing those checked sources. [Comparator](https://github.com/leanprover/comparator) · [Formalization metadata standard](https://github.com/mathlib-initiative/formalization.yaml)
