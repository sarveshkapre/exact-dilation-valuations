# Reproducing the release

All first-party source, mathematical data and pinned library source inputs are included. The ordinary platform prerequisites are Python 3.10+, GNU/BSD Make and the Lean 4.36.0 toolchain. Typesetting is optional and requires a LaTeX system. The archive contains no platform-specific compiler, no package-manager credentials and no project object files. A recipient who already has the toolchain can build the proofs without fetching a Git repository.

## Arithmetic only

Run these in the extracted package root. Both commands use only the Python standard library.

```sh
python3 -B certificates/check.py --check
python3 -B certificates/boundaries.py --check
```

Omit `--check` to write the corresponding deterministic JSON report to standard output. The first program constructs the partition counts by multiplying geometric factors, checks short prefixes by logarithmic differentiation, computes full signed seven-color denominator-cleared numerator vectors and checks even-color starting rows in the section basis. The second derives counts independently by multiplying the generating equation by (1−x)^c. In the JSON, polynomial vectors start with the constant coefficient.

## Self-contained offline Lean build

Install the toolchain identified by `lean-toolchain` before disconnecting. For this release the compiler reports Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Ensure `lean` and `lake` select that toolchain. The compiler and the type checker need no network after installation. Keep the extracted research package intact; the following prepares a new directory next to it.

```sh
python3 -B tools/prepare_offline.py ../dilation-proof-work
cd ../dilation-proof-work
make check
make independent
```

The preparation checks the bundled archive hash, expands regular files in a new directory, and converts the nine Git dependencies into local Lake path dependencies at the locked revisions. A cold build compiles the needed upstream modules, so allow disk space and time for mathlib. `make check` builds the project, kernel-replays all seventeen local modules, checks the explicit theorem axiom allowlist and runs both integer checkers. Lean's `decide +kernel` discharges the finite calculations during elaboration. Agreement of the separate Python programs is not an assumption of the Lean proof.

`make independent` uses `leanexport` and `nanoda_bin` from the toolchain's bin directory or PATH. It sends the proof terms for the 34 selected declarations and their dependencies to the separately implemented Rust kernel. The explicit axiom allowlist is in `verification/nanoda.json`. The tools fail on any missing export, unexpected axiom or kernel rejection. `make fresh` additionally replays the top module and its imported public environment into an empty Lean kernel environment. It uses substantially more resources. See [verification evidence](verification/RESULTS.md) for the checks actually executed.

The alternate Git manifest in the top-level release is also usable with standard Lake installations. `lake exe cache get` in that directory is an optional network-assisted way to obtain pinned upstream precompiled artifacts. The source-only route above is the fully local route. The package itself never publishes data or contacts a submission service.

## Rebuild the manuscript

Run `make paper` in the repository root. The named source has an inline bibliography. This edition used Tectonic 0.17.0 and cached TeX resources. To reproduce with a populated local cache, run `make paper TECTONIC='tectonic -C'`. Standard TeX Live can also process the source with two LaTeX passes.

## Integrity

Before generating any new files, run `python3 -B tools/verify_manifest.py` in the extracted distribution or in a fresh checkout. It checks the SHA-256 digest of every release file and reports missing or unexpected files. The checkout's root Git metadata is excluded. The original first-party Lean hashes are independently preserved in `verification/checked-sources.sha256`. The [declaration map](formalization.yaml) and [separately tested challenge interface](verification/statement-interface.md) identify the formal artifacts.
