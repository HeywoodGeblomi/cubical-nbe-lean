# Changelog

## v0.1.0

- Cubical normalization-by-evaluation kernel (`Kernel2`, `Cubical.*`) with the test executable `Tests`.
- CI workflow `.github/workflows/ci.yml`: `lake build`, `lake exe tests`, and a kernel axiom check of `Axioms.lean` limited to propext, Quot.sound and Classical.choice. Actions are pinned to full commit SHAs and the workflow uses `permissions: contents: read`.
- `SHA256SUMS` covers `Kernel2.lean`, `lakefile.lean`, `lean-toolchain` and `.github/workflows/ci.yml`.
