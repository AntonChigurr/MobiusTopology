# MobiusTopology — final proof sources

For every natural number n ≥ 4, the realization of the 3-cut complex of the Möbius ladder on 2n vertices is homotopy equivalent to a wedge of 2n² − 8n + 1 standard spheres of dimension 2n − 4.

Main theorem: `MobiusTopology.StageC.mobiusCut3_homotopy_type`.
Explicit equivalence: `MobiusTopology.StageC.mobiusCut3HomotopyEquiv`.

## Verification

This source archive preserves the supplied proof modules. The root import was updated and three numbered duplicate source files removed. The original historical file is retained in `original/` for reference.

The supplied `lean-toolchain` specifies `leanprover/lean4:v4.36.0-rc2`. The original archive did not include Lake configuration or the mathlib dependency manifest. To reproduce the build, use the exact `lakefile.lean` or `lakefile.toml` and `lake-manifest.json` from the original working project; do not substitute an unverified mathlib revision.

From that working project root:

```sh
lake build MobiusTopology.StageC_C7_FinalTheorem
lake build MobiusTopology
lake build
```

In the final theorem module the existing `#print axioms` commands should report only `propext`, `Classical.choice`, and `Quot.sound`. The user's supplied screenshots report those three axioms for the main theorem and each of its topological bridges. The updated root and clean archive have not been rebuilt independently in the audit environment, which lacks Lean.

This archive is a source bundle, not yet a standalone reproducible Lake project. Include the exact Lake configuration and manifest before distributing as a fully reproducible release.
