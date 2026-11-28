# Pinned external sources

The upstream revisions in `upstream-lock.json` match the root Lake manifest. The source archive contains 9,325 files: mathematical library sources, build inputs, prebuilt browser widgets distributed in the upstream source tree, and upstream license/attribution files. Its SHA-256 is in `sources.sha256`. No Git history, local build products or operating-system user metadata are needed. Files are unpacked into an isolated vendor directory by `tools/prepare_offline.py`.

During the release audit the nine source checkouts were clean for tracked files and each HEAD matched its manifest revision. All regular-file members were compared with Git blob IDs at those revisions. Two upstream ProofWidgets trace files contain machine-specific build messages. Their sanitized file hashes and the original hashes are recorded in `trace-normalization.json`. No theorem source was changed. The upstream authors' publicly distributed legal notices and license files remain in the archive.

The Lean toolchain is a platform prerequisite. Compiled upstream caches are optional accelerators. The proof package does not contain cached first-party objects.
