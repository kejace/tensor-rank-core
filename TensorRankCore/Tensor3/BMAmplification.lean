module

public import TensorRankCore.Tensor3.RegularDecompositionOfZero

import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Split-algebra blocks for BM amplification

The coordinates in each enlarged factor are ordered by `finProdFinEquiv`.
The block consists of the multiplication table of a split algebra, followed
by its negative evaluation decomposition.
-/

@[expose] public section

noncomputable section

namespace TensorRankCore

/-- A coordinate vector in a factor of the split algebra. -/
def splitAlgebraStd (K : Type*) [Zero K] [One K] (k : ℕ) (a : Fin k) : Fin k → K :=
  Pi.single a 1

/-- The Vandermonde units in the split algebra. -/
def splitAlgebraUnit (K : Type*) [CommSemiring K] (k : ℕ) (i t : Fin k) : K :=
  ((t.val + 1 : ℕ) : K) ^ i.val

/-- The multiplication-table block and its negative evaluation decomposition. -/
def splitAlgebraBlock (K : Type*) [CommRing K] (k : ℕ) :
    FactorSpace K k k k (k * k + k) :=
  (Fin.append (fun l => splitAlgebraStd K k (finProdFinEquiv.symm l).1)
      (fun t i => splitAlgebraUnit K k i t),
   Fin.append (fun l => splitAlgebraStd K k (finProdFinEquiv.symm l).2)
      (fun t j => splitAlgebraUnit K k j t),
   Fin.append (fun l t => splitAlgebraUnit K k (finProdFinEquiv.symm l).1 t *
      splitAlgebraUnit K k (finProdFinEquiv.symm l).2 t)
      (fun t => -splitAlgebraStd K k t))

/-- Every coordinate of every Vandermonde unit is nonzero. -/
theorem splitAlgebraUnit_ne_zero {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (i t : Fin k) : splitAlgebraUnit K k i t ≠ 0 := by
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

/-- The two parts of the split-algebra block cancel coordinate by coordinate. -/
theorem addMap_splitAlgebraBlock (K : Type*) [CommRing K] (k : ℕ) :
    addMap (splitAlgebraBlock K k) = 0 := by
  classical
  ext t i j
  simp only [addMap, Matrix.of_apply, splitAlgebraBlock, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right]
  rw [← (finProdFinEquiv : Fin k × Fin k ≃ Fin (k * k)).sum_comp]
  simp [Fintype.sum_prod_type, splitAlgebraStd, Pi.single_apply, mul_ite, ite_mul]
private theorem splitAlgebraUnit_expansion {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (z : Fin k → K) :
    ∃ c : Fin k → K, ∀ t, ∑ j, c j * splitAlgebraUnit K k j t = z t := by
  classical
  let V := Matrix.vandermonde (fun t : Fin k => ((t.val + 1 : ℕ) : K))
  have hV : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr (by
    intro a b h
    exact Fin.ext (Nat.add_right_cancel (Nat.cast_injective h)))
  obtain ⟨c, hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    (V.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hV))) z
  refine ⟨c, fun t => ?_⟩
  simpa [Matrix.mulVec, dotProduct, V, Matrix.vandermonde, splitAlgebraUnit, mul_comm]
    using congrFun hc t
private theorem splitAlgebra_product_expansion {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (i : Fin k) (z : Fin k → K) :
    ∃ c : Fin k → K, ∀ t,
      ∑ j, c j * (splitAlgebraUnit K k i t * splitAlgebraUnit K k j t) = z t := by
  obtain ⟨c, hc⟩ := splitAlgebraUnit_expansion
    (fun t => z t / splitAlgebraUnit K k i t)
  refine ⟨c, fun t => ?_⟩
  calc
    _ = splitAlgebraUnit K k i t * ∑ j, c j * splitAlgebraUnit K k j t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = z t := by rw [hc]; exact mul_div_cancel₀ _ (splitAlgebraUnit_ne_zero i t)
/-- The AB pairs of the first square block include every standard matrix unit. -/
theorem splitAlgebraBlock_pairAB {K : Type*} [Field K] {k : ℕ} (a b : Fin k) :
    (fun (i j : Fin k) => (splitAlgebraStd K k a) i * (splitAlgebraStd K k b) j) ∈
      rdzPairSpan
        (fun l : Fin (k*k) => (splitAlgebraBlock K k).1 (Fin.castAdd k l))
        (fun l : Fin (k*k) => (splitAlgebraBlock K k).2.1 (Fin.castAdd k l)) := by
  classical
  apply Submodule.subset_span
  exact ⟨finProdFinEquiv (a, b), by simp only [splitAlgebraBlock, Fin.append_left, Equiv.symm_apply_apply]⟩
/-- The AC pairs of the first square block span every standard matrix unit. -/
theorem splitAlgebraBlock_pairAC {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (a b : Fin k) :
    (fun (i t : Fin k) => (splitAlgebraStd K k a) i * (splitAlgebraStd K k b) t) ∈
      rdzPairSpan
        (fun l : Fin (k*k) => (splitAlgebraBlock K k).1 (Fin.castAdd k l))
        (fun l : Fin (k*k) => (splitAlgebraBlock K k).2.2 (Fin.castAdd k l)) := by
  classical
  obtain ⟨c, hc⟩ := splitAlgebra_product_expansion a (splitAlgebraStd K k b)
  let g := fun (j i t : Fin k) => (splitAlgebraStd K k a) i *
    (splitAlgebraUnit K k a t * splitAlgebraUnit K k j t)
  have hg (j : Fin k) : g j ∈ rdzPairSpan
      (fun l : Fin (k*k) => (splitAlgebraBlock K k).1 (Fin.castAdd k l))
      (fun l : Fin (k*k) => (splitAlgebraBlock K k).2.2 (Fin.castAdd k l)) := by
    apply Submodule.subset_span
    exact ⟨finProdFinEquiv (a, j), by simp only [splitAlgebraBlock, Fin.append_left, Equiv.symm_apply_apply, g]⟩
  have he : (∑ j, c j • g j) =
      (fun (i t : Fin k) => (splitAlgebraStd K k a) i * (splitAlgebraStd K k b) t) := by
    ext i t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g]
    calc
      _ = (splitAlgebraStd K k a) i *
          ∑ j, c j * (splitAlgebraUnit K k a t * splitAlgebraUnit K k j t) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [hc]
  rw [← he]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hg j))
/-- The BC pairs of the first square block span every standard matrix unit. -/
theorem splitAlgebraBlock_pairBC {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (a b : Fin k) :
    (fun (i t : Fin k) => (splitAlgebraStd K k a) i * (splitAlgebraStd K k b) t) ∈
      rdzPairSpan
        (fun l : Fin (k*k) => (splitAlgebraBlock K k).2.1 (Fin.castAdd k l))
        (fun l : Fin (k*k) => (splitAlgebraBlock K k).2.2 (Fin.castAdd k l)) := by
  classical
  obtain ⟨c, hc⟩ := splitAlgebra_product_expansion a (splitAlgebraStd K k b)
  let g := fun (j i t : Fin k) => (splitAlgebraStd K k a) i *
    (splitAlgebraUnit K k a t * splitAlgebraUnit K k j t)
  have hg (j : Fin k) : g j ∈ rdzPairSpan
      (fun l : Fin (k*k) => (splitAlgebraBlock K k).2.1 (Fin.castAdd k l))
      (fun l : Fin (k*k) => (splitAlgebraBlock K k).2.2 (Fin.castAdd k l)) := by
    apply Submodule.subset_span
    exact ⟨finProdFinEquiv (j, a), by simp only [splitAlgebraBlock, Fin.append_left, Equiv.symm_apply_apply, g, mul_comm]⟩
  have he : (∑ j, c j • g j) =
      (fun (i t : Fin k) => (splitAlgebraStd K k a) i * (splitAlgebraStd K k b) t) := by
    ext i t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g]
    calc
      _ = (splitAlgebraStd K k a) i *
          ∑ j, c j * (splitAlgebraUnit K k a t * splitAlgebraUnit K k j t) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [hc]
  rw [← he]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hg j))
/-- Kronecker product of two ordered configurations. -/
def kronFactors {K : Type*} [CommSemiring K] {m n p r k s : ℕ}
    (x : FactorSpace K m n p r) (y : FactorSpace K k k k s) :
    FactorSpace K (k*m) (k*n) (k*p) (r*s) :=
  (fun l i => y.1 (finProdFinEquiv.symm l).2 (finProdFinEquiv.symm i).1 *
      x.1 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm i).2,
   fun l j => y.2.1 (finProdFinEquiv.symm l).2 (finProdFinEquiv.symm j).1 *
      x.2.1 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm j).2,
   fun l t => y.2.2 (finProdFinEquiv.symm l).2 (finProdFinEquiv.symm t).1 *
      x.2.2 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm t).2)
/-- BM amplification of a configuration by the split-algebra block. -/
def ampFactors {K : Type*} [CommRing K] {m n p r : ℕ}
    (x : FactorSpace K m n p r) (k : ℕ) :
    FactorSpace K (k*m) (k*n) (k*p) (r*(k*k+k)) :=
  kronFactors x (splitAlgebraBlock K k)
/-- The addition map of a product configuration factors into the two sums. -/
theorem addMap_kronFactors {K : Type*} [CommSemiring K] {m n p r k s : ℕ}
    (x : FactorSpace K m n p r) (y : FactorSpace K k k k s)
    (a : Fin k) (i : Fin m) (b : Fin k) (j : Fin n) (c : Fin k) (t : Fin p) :
    addMap (kronFactors x y) (finProdFinEquiv (c,t))
      (finProdFinEquiv (a,i)) (finProdFinEquiv (b,j)) =
      addMap x t i j * addMap y c a b := by
  classical
  simp only [addMap, Matrix.of_apply, kronFactors, Equiv.symm_apply_apply]
  rw [← (finProdFinEquiv : Fin r × Fin s ≃ Fin (r*s)).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro q _
  ring
/-- Amplification sums to zero even when the original configuration does not. -/
theorem addMap_ampFactors {K : Type*} [CommRing K] {m n p r : ℕ}
    (x : FactorSpace K m n p r) (k : ℕ) : addMap (ampFactors x k) = 0 := by
  ext t i j
  obtain ⟨⟨c,t⟩, rfl⟩ := finProdFinEquiv.surjective t
  obtain ⟨⟨a,i⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b,j⟩, rfl⟩ := finProdFinEquiv.surjective j
  change addMap (kronFactors x (splitAlgebraBlock K k)) _ _ _ = 0
  rw [addMap_kronFactors, addMap_splitAlgebraBlock]
  exact mul_zero _
private theorem pair_coefficients {K : Type*} [Field K] {k : ℕ}
    (u v : Fin (k*k+k) → Fin k → K) (a b : Fin k)
    (h : (fun i j => splitAlgebraStd K k a i * splitAlgebraStd K k b j) ∈
      rdzPairSpan (fun l : Fin (k*k) => u (Fin.castAdd k l))
        (fun l : Fin (k*k) => v (Fin.castAdd k l))) :
    ∃ c : Fin (k*k+k) → K, ∀ i j,
      ∑ l, c l * (u l i * v l j) = splitAlgebraStd K k a i * splitAlgebraStd K k b j := by
  classical
  have hm : (fun i j => splitAlgebraStd K k a i * splitAlgebraStd K k b j) ∈
      rdzPairSpan u v := (Submodule.span_mono (by
        rintro _ ⟨l, rfl⟩
        exact ⟨Fin.castAdd k l, rfl⟩)) h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
  exact ⟨c, fun i j => by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun (congrFun hc i) j⟩
private theorem sum_three_products {K : Type*} [CommSemiring K] {s : ℕ}
    (α β γ u v w : Fin s → K) (A B C du dv dw x y z : K) :
    (∑ q : Fin s, ((α q * A * du) * (v q * y) * (w q * z) +
      (u q * x) * (β q * B * dv) * (w q * z) +
      (u q * x) * (v q * y) * (γ q * C * dw))) =
    A * (du*y*z) * (∑ q : Fin s, α q * (v q * w q)) +
      B * (x*dv*z) * (∑ q : Fin s, β q * (u q * w q)) +
      C * (x*y*dw) * (∑ q : Fin s, γ q * (u q * v q)) := by
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring
/-- Place a tensor in one coordinate block of the enlarged tensor space. -/
def blockTensor {K : Type*} [CommSemiring K] {m n p k : ℕ}
    (a b c : Fin k) (T : Tensor3 K m n p) : Tensor3 K (k*m) (k*n) (k*p) :=
  fun t i j => splitAlgebraStd K k a (finProdFinEquiv.symm i).1 *
    splitAlgebraStd K k b (finProdFinEquiv.symm j).1 *
    splitAlgebraStd K k c (finProdFinEquiv.symm t).1 *
    T (finProdFinEquiv.symm t).2 (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
private theorem blockTensor_deriv_mem {K : Type*} [Field K] [CharZero K]
    {m n p r k : ℕ} (x d : FactorSpace K m n p r) (a b c : Fin k) :
    blockTensor a b c (addMapDerivLin x d) ∈ LinearMap.range (addMapDerivLin (ampFactors x k)) := by
  classical
  let y := splitAlgebraBlock K k
  obtain ⟨α, hα⟩ := pair_coefficients y.2.1 y.2.2 b c (splitAlgebraBlock_pairBC b c)
  obtain ⟨β, hβ⟩ := pair_coefficients y.1 y.2.2 a c (splitAlgebraBlock_pairAC a c)
  obtain ⟨γ, hγ⟩ := pair_coefficients y.1 y.2.1 a b (splitAlgebraBlock_pairAB a b)
  dsimp only [y] at hα hβ hγ
  let D : FactorSpace K (k*m) (k*n) (k*p) (r*(k*k+k)) :=
    (fun l i => α (finProdFinEquiv.symm l).2 *
        splitAlgebraStd K k a (finProdFinEquiv.symm i).1 *
        d.1 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm i).2,
     fun l j => β (finProdFinEquiv.symm l).2 *
        splitAlgebraStd K k b (finProdFinEquiv.symm j).1 *
        d.2.1 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm j).2,
     fun l t => γ (finProdFinEquiv.symm l).2 *
        splitAlgebraStd K k c (finProdFinEquiv.symm t).1 *
        d.2.2 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm t).2)
  refine ⟨D, ?_⟩
  ext t i j
  obtain ⟨⟨C,t⟩, rfl⟩ := finProdFinEquiv.surjective t
  obtain ⟨⟨A,i⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨B,j⟩, rfl⟩ := finProdFinEquiv.surjective j
  change (∑ l : Fin (r*(k*k+k)), _) = _
  rw [← (finProdFinEquiv : Fin r × Fin (k*k+k) ≃ Fin (r*(k*k+k))).sum_comp]
  simp only [ampFactors, kronFactors, D, Equiv.symm_apply_apply, Fintype.sum_prod_type,
    blockTensor]
  simp only [sum_three_products, hα, hβ, hγ]
  change _ = splitAlgebraStd K k a A * splitAlgebraStd K k b B *
    splitAlgebraStd K k c C * ∑ l : Fin r,
      (d.1 l i * x.2.1 l j * x.2.2 l t + x.1 l i * d.2.1 l j * x.2.2 l t +
        x.1 l i * x.2.1 l j * d.2.2 l t)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring
/-- Fullness of the differential is preserved by split-algebra amplification. -/
theorem surjective_addMapDerivLin_ampFactors {K : Type*} [Field K] [CharZero K]
    {m n p r : ℕ} (x : FactorSpace K m n p r)
    (hx : Function.Surjective (addMapDerivLin x)) (k : ℕ) :
    Function.Surjective (addMapDerivLin (ampFactors x k)) := by
  classical
  intro T
  let slice := fun a b c => fun t i j => T (finProdFinEquiv (c,t))
    (finProdFinEquiv (a,i)) (finProdFinEquiv (b,j))
  have hm (a b c : Fin k) : blockTensor a b c (slice a b c) ∈
      LinearMap.range (addMapDerivLin (ampFactors x k)) := by
    obtain ⟨d, hd⟩ := hx (slice a b c)
    rw [← hd]
    exact blockTensor_deriv_mem x d a b c
  have he : (∑ a, ∑ b, ∑ c, blockTensor a b c (slice a b c)) = T := by
    ext t i j
    obtain ⟨⟨C,t⟩, rfl⟩ := finProdFinEquiv.surjective t
    obtain ⟨⟨A,i⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨B,j⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [Finset.sum_apply, Matrix.sum_apply, blockTensor, Equiv.symm_apply_apply]
    simp [splitAlgebraStd, Pi.single_apply, mul_ite, ite_mul, slice]
  have hT : T ∈ LinearMap.range (addMapDerivLin (ampFactors x k)) := by
    rw [← he]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.sum_mem _ fun c _ => hm a b c
  exact hT
/-- The real continuous differential is surjective after amplification. -/
theorem surjective_addMapDeriv_ampFactors {m n p r : ℕ}
    (x : FactorSpace ℝ m n p r) (hx : Function.Surjective (addMapDeriv x)) (k : ℕ) :
    Function.Surjective (addMapDeriv (ampFactors x k)) :=
  surjective_addMapDerivLin_ampFactors x hx k
/-- BM amplification bounds real tensor rank from any regular configuration. -/
theorem bm_amplification_real {n₁ n₂ n₃ r : ℕ}
    (x : FactorSpace ℝ n₁ n₂ n₃ r) (hx : Function.Surjective (addMapDeriv x))
    (k : ℕ) (_hk : 1 ≤ k) :
    MaxRankLe ℝ (k*n₁) (k*n₂) (k*n₃) (r*(k*k+k)) :=
  maxRankLe_real_of_regularZeroDecomp (ampFactors x k) (addMap_ampFactors x k)
    (surjective_addMapDeriv_ampFactors x hx k)
/-- The same amplified real configuration bounds complex tensor rank. -/
theorem bm_amplification_complex {n₁ n₂ n₃ r : ℕ}
    (x : FactorSpace ℝ n₁ n₂ n₃ r) (hx : Function.Surjective (addMapDeriv x))
    (k : ℕ) (_hk : 1 ≤ k) :
    MaxRankLe ℂ (k*n₁) (k*n₂) (k*n₃) (r*(k*k+k)) :=
  maxRankLe_complex_of_real_regularZeroDecomp (ampFactors x k) (addMap_ampFactors x k)
    (surjective_addMapDeriv_ampFactors x hx k)
/-- BM amplification over every real closed field, by transfer from the real bound. -/
theorem bm_amplification_realClosed (R : Type*) [Field R] [IsRealClosed R]
    {n₁ n₂ n₃ r : ℕ} (x : FactorSpace ℝ n₁ n₂ n₃ r)
    (hx : Function.Surjective (addMapDeriv x)) (k : ℕ) (_hk : 1 ≤ k) :
    MaxRankLe R (k*n₁) (k*n₂) (k*n₃) (r*(k*k+k)) :=
  maxRankLe_realClosed_of_regularZeroDecomp R (ampFactors x k) (addMap_ampFactors x k)
    (surjective_addMapDeriv_ampFactors x hx k)

end TensorRankCore
