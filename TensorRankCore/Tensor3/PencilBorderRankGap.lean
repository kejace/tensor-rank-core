module

public import TensorRankCore.Tensor3.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Real complex-rotation pencils

The slice representation carries its usual finite product topology. Block indices
are ordered consecutively: coordinates `2 * k` and `2 * k + 1` form one block.

This file establishes the exact real rank `3 * m` and excludes real border rank
at most `2 * m`. The latter uses the continuous polynomial
`trace ((adjugate A * B)²)`: it is nonnegative on rank-at-most-`n` square pencils,
including pencils with singular first slice, and equals `-2 * m` at `(I, J)`.

Small Hessenberg perturbations are cyclic, giving the matching border-rank upper
bound `2 * m + 1` by a Vandermonde change of basis and one rank-one correction.
-/

@[expose] public section

namespace TensorRankCore

open scoped BigOperators

/-- Membership in the closure of the tensors of rank at most `r`. -/
def HasBorderRankLe {𝕜 : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    {m n p : ℕ} (T : Tensor3 𝕜 m n p) (r : ℕ) : Prop :=
  T ∈ closure {S : Tensor3 𝕜 m n p | HasRankLe S r}

/-- Consecutive two-dimensional complex-rotation blocks. -/
def rotMatrix (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  fun i j => if i.val / 2 = j.val / 2 then
    if i.val % 2 = 0 ∧ j.val % 2 = 1 then -1
    else if i.val % 2 = 1 ∧ j.val % 2 = 0 then 1 else 0
  else 0

/-- The real pencil with identity and complex-rotation slices. -/
def rotPencil (m : ℕ) : Tensor3 ℝ (2 * m) (2 * m) 2 :=
  fun k => if k = 0 then 1 else rotMatrix m

private def blockEquiv (b m : ℕ) (hb : 0 < b) : Fin (b * m) ≃ Fin m × Fin b where
  toFun i := (⟨i.val / b, (Nat.div_lt_iff_lt_mul hb).2 (by simpa only [Nat.mul_comm] using i.isLt)⟩,
    ⟨i.val % b, Nat.mod_lt _ hb⟩)
  invFun j := ⟨b * j.1.val + j.2.val, by
    have := j.1.isLt
    have := j.2.isLt
    nlinarith⟩
  left_inv i := by
    apply Fin.ext
    exact (Nat.div_add_mod i.val b)
  right_inv j := by
    apply Prod.ext <;> apply Fin.ext
    · simp [Nat.mul_add_div hb, Nat.div_eq_of_lt j.2.isLt]
    · simp [Nat.add_mod, Nat.mod_eq_of_lt j.2.isLt]

private theorem rotMatrix_block (m : ℕ) (i j : Fin (2 * m)) :
    rotMatrix m i j =
      if (blockEquiv 2 m (by decide) i).1 = (blockEquiv 2 m (by decide) j).1
      then (!![(0 : ℝ), -1; 1, 0])
        (blockEquiv 2 m (by decide) i).2 (blockEquiv 2 m (by decide) j).2 else 0 := by
  have h (a c : Fin 2) :
      (if a.val = 0 ∧ c.val = 1 then (-1 : ℝ)
        else if a.val = 1 ∧ c.val = 0 then 1 else 0) =
        (!![(0 : ℝ), -1; 1, 0]) a c := by
    fin_cases a <;> fin_cases c <;> norm_num
  simpa only [rotMatrix, blockEquiv, Equiv.coe_fn_mk, Fin.mk.injEq] using
    congrArg (fun x : ℝ => if i.val / 2 = j.val / 2 then x else 0)
      (h ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
        ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩)

/-- Squaring each rotation block gives minus the identity. -/
theorem rotMatrix_sq (m : ℕ) : rotMatrix m * rotMatrix m = -1 := by
  classical
  let e := blockEquiv 2 m (by decide)
  ext i j
  rw [Matrix.mul_apply, ← e.symm.sum_comp]
  simp only [rotMatrix_block]
  simp only [← show e = blockEquiv 2 m (by decide) from rfl, e.apply_symm_apply]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hij : i = j ↔ (e i).1 = (e j).1 ∧ (e i).2 = (e j).2 := by
    rw [← Prod.mk.injEq, Prod.mk.eta, Prod.mk.eta, e.injective.eq_iff]
  change _ = -(if i = j then (1 : ℝ) else 0)
  simp only [hij]
  generalize hxi : (e i).2 = xi
  generalize hxj : (e j).2 = xj
  fin_cases xi <;> fin_cases xj <;> simp [eq_comm]
  split_ifs <;> norm_num

private theorem block_rank {b r p : ℕ} (m : ℕ) (hb : 0 < b) (hr : 0 < r)
    {T : Tensor3 ℝ b b p} (h : HasRankLe T r) :
    HasRankLe (fun k i j =>
      if (blockEquiv b m hb i).1 = (blockEquiv b m hb j).1
      then T k (blockEquiv b m hb i).2 (blockEquiv b m hb j).2 else 0) (r * m) := by
  classical
  obtain ⟨u, v, w, hw⟩ := h
  let e := blockEquiv b m hb
  let f := blockEquiv r m hr
  refine ⟨fun l i => if (e i).1 = (f l).1 then u (f l).2 (e i).2 else 0,
    fun l j => if (e j).1 = (f l).1 then v (f l).2 (e j).2 else 0,
    fun l k => w (f l).2 k, ?_⟩
  intro k i j
  rw [← f.symm.sum_comp]
  simp only [f.apply_symm_apply, Fintype.sum_prod_type]
  change (if (e i).1 = (e j).1 then T k (e i).2 (e j).2 else 0) = _
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel]
  simp [eq_comm, hw]

private theorem rotation_two_rank :
    HasRankLe (fun k : Fin 2 => if k = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ)
      else !![0, -1; 1, 0]) 3 := by
  refine ⟨![![1, 1], ![1, -1], ![1, 0]],
    ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, -1 / 2], ![0, -2]],
    ![![1, 1], ![1, -1], ![0, 1]], ?_⟩
  intro k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, Matrix.one_apply]

/-- Three explicit rational rank-one summands per rotation block suffice. -/
theorem hasRankLe_rotPencil (m : ℕ) : HasRankLe (rotPencil m) (3 * m) := by
  classical
  have h := block_rank m (by decide : 0 < 2) (by decide : 0 < 3) rotation_two_rank
  suffices heq : rotPencil m = (fun k i j =>
      if (blockEquiv 2 m (by decide) i).1 = (blockEquiv 2 m (by decide) j).1
      then (if k = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else !![0, -1; 1, 0])
        (blockEquiv 2 m (by decide) i).2 (blockEquiv 2 m (by decide) j).2 else 0) by
    rw [heq]
    exact h
  funext k i j
  by_cases hk : k = 0
  · simp only [rotPencil, hk, ite_true, Matrix.one_apply]
    have he : i = j ↔ (blockEquiv 2 m (by decide) i).1 =
        (blockEquiv 2 m (by decide) j).1 ∧
        (blockEquiv 2 m (by decide) i).2 = (blockEquiv 2 m (by decide) j).2 := by
      rw [← Prod.mk.injEq, Prod.mk.eta, Prod.mk.eta,
        (blockEquiv 2 m (by decide)).injective.eq_iff]
    simp only [he, ite_and]
  · simp only [rotPencil, hk, ite_false, rotMatrix_block]

private theorem rotation_rank_factors {n r : ℕ}
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J * J = -1)
    (P : Matrix (Fin n) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin n) ℝ)
    (d : Fin r → ℝ) (hPQ : P * Q = 1)
    (hPDQ : P * Matrix.diagonal d * Q = J) : 3 * n ≤ 2 * r := by
  classical
  let D := Matrix.diagonal d
  let M := D * D + 1
  let E : Matrix (Fin r) (Fin r) ℝ := 1 - Q * P
  have hP : P.rank = n := by
    have hlo := Matrix.rank_mul_le_left P Q
    rw [hPQ, Matrix.rank_one, Fintype.card_fin] at hlo
    exact le_antisymm (by simpa using Matrix.rank_le_card_height P) hlo
  have hQ : Q.rank = n := by
    have hlo := Matrix.rank_mul_le_right P Q
    rw [hPQ, Matrix.rank_one, Fintype.card_fin] at hlo
    exact le_antisymm (by simpa using Matrix.rank_le_card_width Q) hlo
  have hM : M.det ≠ 0 := by
    have heq : M = Matrix.diagonal (fun l => d l ^ 2 + 1) := by
      simp [M, D, ← Matrix.diagonal_add, pow_two]
    rw [heq, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun l _ => ne_of_gt (by positivity)
  have hMQ : (M * Q).rank = n := by
    rw [Matrix.rank_mul_eq_right_of_det_ne_zero M Q hM, hQ]
  have hPE : P * E = 0 := by
    dsimp [E]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hPQ, Matrix.one_mul,
      sub_self]
  have hE := Matrix.rank_add_rank_le_card_of_mul_eq_zero hPE
  rw [hP, Fintype.card_fin] at hE
  have hfac : P * M * Q = P * D * E * D * Q := by
    have hJJ : P * D * Q * (P * D * Q) = -1 := by
      change P * Matrix.diagonal d * Q * (P * Matrix.diagonal d * Q) = -1
      rw [hPDQ, hJ]
    simp only [M, E, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, hPQ]
    simp only [Matrix.mul_assoc] at hJJ ⊢
    rw [hJJ]
    simp
  have hle : (P * M * Q).rank ≤ E.rank := by
    rw [hfac]
    calc
      _ ≤ (P * D * E * D).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (P * D * E).rank := Matrix.rank_mul_le_left _ _
      _ ≤ E.rank := Matrix.rank_mul_le_right _ _
  have hlo := Matrix.rank_mul_ge P (M * Q)
  rw [hP, hMQ, Fintype.card_fin, ← Matrix.mul_assoc] at hlo
  omega

private theorem rotation_normalize {n r : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : J * J = -1)
    (h : HasRankLe (fun k : Fin 2 => if k = 0 then 1 else J) r) :
    ∃ (P : Matrix (Fin n) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin n) ℝ)
      (d : Fin r → ℝ), P * Q = 1 ∧ P * Matrix.diagonal d * Q = J := by
  classical
  obtain ⟨u, v, w, hw⟩ := h
  obtain ⟨t, ht⟩ := (Set.finite_range (fun l : Fin r => -w l 0 / w l 1)).exists_notMem
  let a : Fin r → ℝ := fun l => w l 0 + t * w l 1
  let b : Fin r → ℝ := fun l => w l 1 - t * w l 0
  let d : Fin r → ℝ := fun l => b l / a l
  have hba (l : Fin r) : a l * d l = b l := by
    by_cases ha : a l = 0
    · have hz : w l 1 = 0 := by
        by_contra hn
        apply ht
        refine ⟨l, ?_⟩
        apply (div_eq_iff hn).2
        dsimp [a] at ha
        linarith
      have hz' : w l 0 = 0 := by simpa [a, hz] using ha
      simp [a, b, hz, hz']
    · exact mul_div_cancel₀ (b l) ha
  let U : Matrix (Fin n) (Fin r) ℝ := fun i l => a l * u l i
  let Q : Matrix (Fin r) (Fin n) ℝ := fun l j => v l j
  let A : Matrix (Fin n) (Fin n) ℝ := 1 + t • J
  let B : Matrix (Fin n) (Fin n) ℝ := J - t • 1
  have hU : U * Q = A := by
    ext i j
    have h0 : (1 : Matrix (Fin n) (Fin n) ℝ) i j =
        ∑ l, u l i * v l j * w l 0 := by simpa using hw 0 i j
    have h1 : J i j = ∑ l, u l i * v l j * w l 1 := by simpa using hw 1 i j
    change (∑ l, (a l * u l i) * v l j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j + t * J i j
    rw [h0, h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    dsimp [a]
    ring
  have hD : U * Matrix.diagonal d * Q = B := by
    ext i j
    have h0 : (1 : Matrix (Fin n) (Fin n) ℝ) i j =
        ∑ l, u l i * v l j * w l 0 := by simpa using hw 0 i j
    have h1 : J i j = ∑ l, u l i * v l j * w l 1 := by simpa using hw 1 i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    change (∑ l, a l * u l i * d l * v l j) = J i j - t * (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [h0, h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    calc
      a l * u l i * d l * v l j = (a l * d l) * u l i * v l j := by ring
      _ = _ := by rw [hba]; dsimp [b]; ring
  have hAJ : A * J = B := by
    simp [A, B, Matrix.add_mul, hJ, sub_eq_add_neg]
  let L : Matrix (Fin n) (Fin n) ℝ := (1 + t ^ 2)⁻¹ • (1 - t • J)
  have hLA : L * A = 1 := by
    have hc : (1 - t • J) * (1 + t • J) = (1 + t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, hJ, smul_neg, pow_two,
        add_smul, one_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    dsimp [L, A]
    rw [Matrix.smul_mul, hc, smul_smul, inv_mul_cancel₀ (by positivity : (1 + t ^ 2 : ℝ) ≠ 0),
      one_smul]
  refine ⟨L * U, Q, d, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hU, hLA]
  · rw [Matrix.mul_assoc L U, Matrix.mul_assoc L, hD, ← hAJ,
      ← Matrix.mul_assoc, hLA, Matrix.one_mul]

/-- Every real decomposition needs at least three summands per rotation block. -/
theorem not_hasRankLe_rotPencil (m : ℕ) (hm : 1 ≤ m) :
    ¬ HasRankLe (rotPencil m) (3 * m - 1) := by
  intro h
  obtain ⟨P, Q, d, hPQ, hPDQ⟩ := rotation_normalize (rotMatrix m) (rotMatrix_sq m) h
  have hr := rotation_rank_factors (rotMatrix m) (rotMatrix_sq m) P Q d hPQ hPDQ
  omega

/- The adjugate removes all denominators from the trace-of-square obstruction.
It remains valid even at singular first slices. -/
private def traceObstruction {n : ℕ} (T : Tensor3 ℝ n n 2) : ℝ :=
  Matrix.trace (((T 0).adjugate * T 1) * ((T 0).adjugate * T 1))

private theorem traceObstruction_nonneg {n : ℕ} (T : Tensor3 ℝ n n 2)
    (h : HasRankLe T n) : 0 ≤ traceObstruction T := by
  classical
  obtain ⟨u, v, w, hw⟩ := h
  let U : Matrix (Fin n) (Fin n) ℝ := fun i l => u l i
  let V : Matrix (Fin n) (Fin n) ℝ := fun l j => v l j
  let a : Fin n → ℝ := fun l => w l 0
  let b : Fin n → ℝ := fun l => w l 1
  let A := Matrix.diagonal a
  let B := Matrix.diagonal b
  let C := A.adjugate * B
  have hT (k : Fin 2) : T k = U * Matrix.diagonal (fun l => w l k) * V := by
    ext i j
    rw [hw, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    apply Finset.sum_congr rfl
    intro l _
    change u l i * v l j * w l k = u l i * w l k * v l j
    ring
  have hN : (T 0).adjugate * T 1 = U.det • (V.adjugate * C * V) := by
    rw [hT 0, hT 1]
    change (U * A * V).adjugate * (U * B * V) = _
    calc
      _ = V.adjugate * A.adjugate * (U.adjugate * U) * B * V := by
        rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.adjugate_mul]
        simp [C, Matrix.mul_assoc]
  have hC : 0 ≤ Matrix.trace (C * C) := by
    have heq : C = Matrix.diagonal (fun i => (∏ j ∈ Finset.univ.erase i, a j) * b i) := by
      simp [C, A, B, Matrix.adjugate_diagonal, Matrix.diagonal_mul_diagonal]
    rw [heq, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have htr : Matrix.trace ((V.adjugate * C * V) * (V.adjugate * C * V)) =
      V.det * (V.det * Matrix.trace (C * C)) := by
    calc
      _ = Matrix.trace ((C * V * V.adjugate) * (C * V * V.adjugate)) := by
        simpa only [pow_two, Matrix.mul_assoc] using
          Matrix.trace_mul_pow_comm V.adjugate (C * V) 2
      _ = _ := by
        rw [Matrix.mul_assoc C V, Matrix.mul_adjugate]
        simp [Matrix.trace_smul]
  change 0 ≤ Matrix.trace (((T 0).adjugate * T 1) * ((T 0).adjugate * T 1))
  rw [hN, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, htr]
  have hp := mul_nonneg (mul_self_nonneg U.det)
    (mul_nonneg (mul_self_nonneg V.det) hC)
  simpa only [smul_eq_mul, mul_assoc] using hp

/-- The trace polynomial separates the rotation pencil from the closure of rank `2m`. -/
theorem not_hasBorderRankLe_rotPencil (m : ℕ) (hm : 1 ≤ m) :
    ¬ HasBorderRankLe (rotPencil m) (2 * m) := by
  have hc : Continuous (traceObstruction (n := 2 * m)) := by
    have hN : Continuous (fun T : Tensor3 ℝ (2 * m) (2 * m) 2 =>
        (T 0).adjugate * T 1) :=
      (continuous_apply 0).matrix_adjugate.matrix_mul (continuous_apply 1)
    exact (hN.matrix_mul hN).matrix_trace
  have hs : IsClosed {T : Tensor3 ℝ (2 * m) (2 * m) 2 | 0 ≤ traceObstruction T} :=
    isClosed_le continuous_const hc
  intro h
  have hmem := closure_minimal (fun T hT => traceObstruction_nonneg T hT) hs h
  have heval : traceObstruction (rotPencil m) = -(2 * m : ℝ) := by
    simp [traceObstruction, rotPencil, rotMatrix_sq, Matrix.trace_one]
  change 0 ≤ traceObstruction (rotPencil m) at hmem
  rw [heval] at hmem
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- A cyclic square pencil has rank at most its size plus one. -/
private theorem cyclic_pencil_rank {n : ℕ} (hn : 0 < n)
    (B K : Matrix (Fin n) (Fin n) ℝ) (hK : IsUnit K.det)
    (hshift : ∀ (i j : Fin n) (h : j.val + 1 < n),
      (B * K) i j = K i ⟨j.val + 1, h⟩) :
    HasRankLe (fun k : Fin 2 => if k = 0 then 1 else B) (n + 1) := by
  classical
  let d : Fin n → ℝ := fun i => i.val
  let V := Matrix.vandermonde d
  have hV : IsUnit V.det := by
    apply isUnit_iff_ne_zero.mpr
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j hij
    apply Fin.ext
    change (i.val : ℝ) = j.val at hij
    exact_mod_cast hij
  let C := V⁻¹ * Matrix.diagonal d * V
  have hC (i j : Fin n) (h : j.val + 1 < n) :
      C i j = (1 : Matrix (Fin n) (Fin n) ℝ) i ⟨j.val + 1, h⟩ := by
    change (V⁻¹ * Matrix.diagonal d * V) i j = _
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have he : ∀ l : Fin n, (Matrix.diagonal d * V) l j =
        V l ⟨j.val + 1, h⟩ := by
      intro l
      simp [V, Matrix.vandermonde_apply, pow_succ, mul_comm]
    simp_rw [he]
    change (V⁻¹ * V) i ⟨j.val + 1, h⟩ = _
    rw [Matrix.nonsing_inv_mul _ hV]
  let F := B * K - K * C
  let last : Fin n := ⟨n - 1, by omega⟩
  have hF (i j : Fin n) (hj : j ≠ last) : F i j = 0 := by
    have hj' : j.val + 1 < n := by
      have : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
      omega
    change (B * K) i j - (K * C) i j = 0
    have he : (K * C) i j = (K * (1 : Matrix (Fin n) (Fin n) ℝ)) i ⟨j.val + 1, hj'⟩ := by
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => congrArg (K i l * ·) (hC l j hj')
    rw [he, Matrix.mul_one, hshift i j hj', sub_self]
  have hFK (i j : Fin n) : (F * K⁻¹) i j = F i last * K⁻¹ last j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single last]
    · intro l _ hl
      rw [hF i l hl, zero_mul]
    · simp
  let P := K * V⁻¹
  let Q := V * K⁻¹
  have hPQ : P * Q = 1 := by
    dsimp [P, Q]
    rw [Matrix.mul_assoc K, ← Matrix.mul_assoc V⁻¹,
      Matrix.nonsing_inv_mul _ hV, Matrix.one_mul, Matrix.mul_nonsing_inv _ hK]
  have hB : P * Matrix.diagonal d * Q + F * K⁻¹ = B := by
    dsimp [P, Q, F, C]
    simp only [Matrix.sub_mul, Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hK, Matrix.mul_one]
    abel
  have hd := hasRankLe_mul_right Q (hasRankLe_mul_left P
    (hasRankLe_of_diag (fun k : Fin 2 => if k = 0 then fun _ => 1 else d)))
  have hf : HasRankLe (fun k : Fin 2 => if k = 0 then 0 else F * K⁻¹) 1 := by
    convert hasRankLe_rankOne (fun i => F i last) (fun j => K⁻¹ last j)
      (fun k : Fin 2 => if k = 0 then 0 else 1) using 1
    funext k i j
    simp only [rankOne, Matrix.of_apply]
    split_ifs <;> simp_all
  have hadd := hasRankLe_add hd hf
  convert hadd using 1
  funext k
  by_cases hk : k = 0
  · simp [hk, Matrix.diagonal_one, hPQ]
  · simpa [hk] using hB.symm

/-- An unreduced upper Hessenberg matrix has a triangular, nonsingular Krylov matrix. -/
private theorem hessenberg_pencil_rank {n : ℕ} (hn : 0 < n)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hz : ∀ i j : Fin n, j.val + 1 < i.val → B i j = 0)
    (hs : ∀ i j : Fin n, i.val = j.val + 1 → B i j ≠ 0) :
    HasRankLe (fun k : Fin 2 => if k = 0 then 1 else B) (n + 1) := by
  classical
  let z : Fin n := ⟨0, hn⟩
  let v : ℕ → Fin n → ℝ := fun k => (B ^ k).mulVec (Pi.single z 1)
  have hv (k : ℕ) : v (k + 1) = B.mulVec (v k) := by
    dsimp only [v]
    rw [pow_succ', Matrix.mulVec_mulVec]
  have hsupport : ∀ k, (∀ i : Fin n, k < i.val → v k i = 0) ∧
      (∀ i : Fin n, i.val = k → v k i ≠ 0) := by
    intro k
    induction k with
    | zero =>
      constructor
      · intro i hi
        have hi' : i ≠ z := by intro h; subst i; simp [z] at hi
        simp [v, hi']
      · intro i hi
        have hi' : i = z := Fin.ext hi
        simp [v, hi']
    | succ k ih =>
      constructor
      · intro i hi
        rw [hv, Matrix.mulVec, dotProduct]
        apply Finset.sum_eq_zero
        intro j _
        by_cases hj : k < j.val
        · rw [ih.1 j hj, mul_zero]
        · rw [hz i j (by omega), zero_mul]
      · intro i hi
        let j : Fin n := ⟨k, by omega⟩
        have he : v (k + 1) i = B i j * v k j := by
          rw [hv, Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
          · intro l _ hl
            by_cases hkl : k < l.val
            · rw [ih.1 l hkl, mul_zero]
            · have hne : l.val ≠ k := fun h => hl (Fin.ext h)
              rw [hz i l (by omega), zero_mul]
          · simp
        rw [he]
        exact mul_ne_zero (hs i j (by simpa [j] using hi)) (ih.2 j rfl)
  let K : Matrix (Fin n) (Fin n) ℝ := fun i j => v j.val i
  have htri : K.IsUpperTriangular := fun i j hij => hsupport j.val |>.1 i hij
  have hK : IsUnit K.det := by
    apply isUnit_iff_ne_zero.mpr
    exact htri.det_ne_zero_iff.mpr fun i => (hsupport i.val).2 i rfl
  apply cyclic_pencil_rank hn B K hK
  intro i j h
  change (∑ l, B i l * v j.val l) = v (j.val + 1) i
  rw [hv]
  rfl

/-- Small entries joining the rotation blocks give cyclic pencils of rank `2m + 1`. -/
theorem hasBorderRankLe_rotPencil (m : ℕ) (hm : 1 ≤ m) :
    HasBorderRankLe (rotPencil m) (2 * m + 1) := by
  classical
  let B : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := fun t i j =>
    rotMatrix m i j + if i.val = j.val + 1 ∧ i.val % 2 = 0 then t else 0
  let T : ℝ → Tensor3 ℝ (2 * m) (2 * m) 2 :=
    fun t k => if k = 0 then 1 else B t
  have hc : Continuous T := by
    apply continuous_pi
    intro k
    by_cases hk : k = 0
    · simp only [T, ite_eq_left hk]
      exact continuous_const
    · simp only [T, ite_eq_right hk]
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      change Continuous (fun t : ℝ => rotMatrix m i j +
        if i.val = j.val + 1 ∧ i.val % 2 = 0 then t else 0)
      split_ifs <;> fun_prop
  have hr (t : ℝ) (ht : 0 < t) : HasRankLe (T t) (2 * m + 1) := by
    apply hessenberg_pencil_rank (by omega) (B t)
    · intro i j hij
      have hd : i.val / 2 ≠ j.val / 2 := by omega
      have he : i.val ≠ j.val + 1 := by omega
      simp [B, rotMatrix, hd, he]
    · intro i j hij
      by_cases hi : i.val % 2 = 0
      · have hd : i.val / 2 ≠ j.val / 2 := by omega
        have he : i.val = j.val + 1 ∧ i.val % 2 = 0 := ⟨hij, hi⟩
        simpa only [B, rotMatrix, ite_eq_right hd, zero_add, ite_eq_left he]
          using ne_of_gt ht
      · have hi' : i.val % 2 = 1 := by omega
        have hj : j.val % 2 = 0 := by omega
        have hd : i.val / 2 = j.val / 2 := by omega
        simp [B, rotMatrix, hd, hi', hj]
  have hzero : T 0 = rotPencil m := by
    funext k i j
    simp [T, B, rotPencil]
  have hmem : T 0 ∈ closure (T '' Set.Ioi (0 : ℝ)) :=
    mem_closure_image hc.continuousAt (by simp)
  rw [hzero] at hmem
  exact closure_mono (by
    rintro _ ⟨t, ht, rfl⟩
    exact hr t ht) hmem

/-- Exact real border rank `2m + 1` and real rank `3m` for the rotation pencil. -/
theorem rotPencil_exact_border_and_rank_gap (m : ℕ) (hm : 2 ≤ m) :
    HasBorderRankLe (rotPencil m) (2 * m + 1) ∧
      ¬ HasBorderRankLe (rotPencil m) (2 * m) ∧
      HasRankLe (rotPencil m) (3 * m) ∧
      ¬ HasRankLe (rotPencil m) (3 * m - 1) ∧ 2 * m + 1 < 3 * m := by
  exact ⟨hasBorderRankLe_rotPencil m (by omega),
    not_hasBorderRankLe_rotPencil m (by omega), hasRankLe_rotPencil m,
    not_hasRankLe_rotPencil m (by omega), by omega⟩

end TensorRankCore
