# TensorRankCore

Shared domain-independent Lean 4 (`v4.37.1`, module system) foundation for the
[`kejace/tensor-rank`](https://github.com/kejace/tensor-rank) research programme.

## Modules

- `TensorRankCore.SymmetricTensor.Waring` — weighted/unweighted Waring decompositions and exact ranks, algebraically closed equivalence, multinomial linear-form power expansion, and elementary-symmetric coefficient lemmas.
- `TensorRankCore.SymmetricTensor.LeadingIndices` — initial-subspace pivot indices on finite ordered coordinate bases.
- `TensorRankCore.Combinatorics.KneserDisjointness` — full rank / trivial kernel of the Kneser disjointness matrix $D_{n,k}$ over every field of characteristic zero.
- `TensorRankCore.Tensor3.Basic` — three-way tensors, decompositions, and exact maximal rank.
- `TensorRankCore.Tensor3.DiagonalizablePencil` — diagonal factors and perturbations of complex matrix pencils.
- `TensorRankCore.Tensor3.ExteriorAlgebra` — the exterior-algebra tensor and its rank-eight certificate and lower bound.
- `TensorRankCore.ForMathlib.RealClosed.*` — unconditional Cohen–Hörmander Tarski–Seidenberg quantifier elimination and first-order real-closed field transfer (including Artin–Schreier algebraic closure of `R[i]`).
- `TensorRankCore.Tensor3.RealClosedTransfer` — transfer of `MaxRankLe` and `ExactMaxRank` across arbitrary real closed fields.

## Palomar Registry Usage (Pattern B)

Each paper under [`kejace/tensor-rank`](https://github.com/kejace/tensor-rank) pins `TensorRankCore` to an exact 40-character commit SHA in `lake-manifest.json` and imports it only from `Solution.lean` and proof modules, keeping `Challenge.lean` strictly Mathlib-only.
