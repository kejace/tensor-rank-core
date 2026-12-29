module

public import TensorRankCore.Tensor3.RealClosedTransfer
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Regular decompositions of zero

The addition map and its algebraic differential use the same coordinates as
`HasRankLe`. The analytic differential is the continuous realization of that
linear map, with no restriction to real scalars.
-/

@[expose] public section

noncomputable section

namespace TensorRankCore

/-- The three ordered families of factors in a length `r` decomposition. -/
abbrev FactorSpace (K : Type*) (m n p r : ℕ) :=
  (Fin r → Fin m → K) × (Fin r → Fin n → K) × (Fin r → Fin p → K)

/-- Sum of the rank-one tensors specified by a family of factors. -/
def addMap {K : Type*} [CommSemiring K] {m n p r : ℕ}
    (x : FactorSpace K m n p r) : Tensor3 K m n p :=
  fun k => Matrix.of fun i j => ∑ l : Fin r, x.1 l i * x.2.1 l j * x.2.2 l k

/-- The coordinate and map formulations of a rank bound agree. -/
theorem hasRankLe_iff_exists_addMap {K : Type*} [CommSemiring K] {m n p r : ℕ}
    {T : Tensor3 K m n p} :
    HasRankLe T r ↔ ∃ x : FactorSpace K m n p r, addMap x = T := by
  constructor
  · rintro ⟨u, v, w, h⟩
    exact ⟨(u, v, w), funext fun k => funext fun i => funext fun j => (h k i j).symm⟩
  · rintro ⟨⟨u, v, w⟩, h⟩
    exact ⟨u, v, w, fun k i j => (congrFun (congrFun (congrFun h k) i) j).symm⟩

/-- Scaling the first family of factors scales their sum. -/
theorem addMap_smul_first {K : Type*} [CommSemiring K] {m n p r : ℕ}
    (x : FactorSpace K m n p r) (c : K) :
    addMap (c • x.1, x.2) = c • addMap x := by
  ext k i j
  simp only [addMap, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Scalar multiplication cannot increase rank. -/
theorem hasRankLe_smul {K : Type*} [CommSemiring K] {m n p r : ℕ}
    {T : Tensor3 K m n p} (h : HasRankLe T r) (c : K) : HasRankLe (c • T) r := by
  obtain ⟨x, rfl⟩ := hasRankLe_iff_exists_addMap.mp h
  exact hasRankLe_iff_exists_addMap.mpr ⟨(c • x.1, x.2), addMap_smul_first x c⟩

/-- The algebraic differential, defined over every commutative semiring. -/
def addMapDerivLin {K : Type*} [CommSemiring K] {m n p r : ℕ}
    (x : FactorSpace K m n p r) : FactorSpace K m n p r →ₗ[K] Tensor3 K m n p where
  toFun d := fun k i j => ∑ l : Fin r,
    (d.1 l i * x.2.1 l j * x.2.2 l k +
      x.1 l i * d.2.1 l j * x.2.2 l k + x.1 l i * x.2.1 l j * d.2.2 l k)
  map_add' d e := by
    ext k i j
    change (∑ l : Fin r, _) = (∑ l : Fin r,
      (d.1 l i * x.2.1 l j * x.2.2 l k + x.1 l i * d.2.1 l j * x.2.2 l k +
        x.1 l i * x.2.1 l j * d.2.2 l k)) + (∑ l : Fin r,
      (e.1 l i * x.2.1 l j * x.2.2 l k + x.1 l i * e.2.1 l j * x.2.2 l k +
        x.1 l i * x.2.1 l j * e.2.2 l k))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' c d := by
    ext k i j
    change (∑ l : Fin r, _) = c * (∑ l : Fin r,
      (d.1 l i * x.2.1 l j * x.2.2 l k + x.1 l i * d.2.1 l j * x.2.2 l k +
        x.1 l i * x.2.1 l j * d.2.2 l k))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    ring

/-- The tangent image of the addition map at a decomposition. -/
def rdzTangentSubmodule {K : Type*} [Field K] {m n p r : ℕ}
    (x : FactorSpace K m n p r) : Submodule K (Tensor3 K m n p) :=
  LinearMap.range (addMapDerivLin x)

/-- Surjectivity of the algebraic differential is exactly fullness of the tangent image. -/
theorem rdzTangentSubmodule_eq_top_iff {K : Type*} [Field K] {m n p r : ℕ}
    (x : FactorSpace K m n p r) :
    rdzTangentSubmodule x = ⊤ ↔ Function.Surjective (addMapDerivLin x) :=
  LinearMap.range_eq_top

section Normed

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] {m n p r : ℕ}

/-- The continuous polynomial differential of the tensor addition map. -/
def addMapDeriv (x : FactorSpace K m n p r) :
    FactorSpace K m n p r →L[K] Tensor3 K m n p :=
  (addMapDerivLin x).toContinuousLinearMap

@[simp] theorem addMapDeriv_apply (x d : FactorSpace K m n p r)
    (k : Fin p) (i : Fin m) (j : Fin n) :
    addMapDeriv x d k i j = ∑ l : Fin r,
      (d.1 l i * x.2.1 l j * x.2.2 l k +
        x.1 l i * d.2.1 l j * x.2.2 l k + x.1 l i * x.2.1 l j * d.2.2 l k) := rfl

/-- The explicit differential is a strict derivative at every point. -/
theorem hasStrictFDerivAt_addMap (x : FactorSpace K m n p r) :
    HasStrictFDerivAt (addMap (K := K) (m := m) (n := n) (p := p) (r := r))
      (addMapDeriv x) x := by
  change HasStrictFDerivAt (fun z k i j => ∑ l : Fin r,
    z.1 l i * z.2.1 l j * z.2.2 l k) _ x
  apply hasStrictFDerivAt_pi'.mpr
  intro k
  apply hasStrictFDerivAt_pi'.mpr
  intro i
  apply hasStrictFDerivAt_pi'.mpr
  intro j
  let a (l : Fin r) : FactorSpace K m n p r →L[K] K :=
    (ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin m => K) i).comp
      ((ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin r => Fin m → K) l).comp
      (ContinuousLinearMap.fst K _ _))
  let b (l : Fin r) : FactorSpace K m n p r →L[K] K :=
    (ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin n => K) j).comp
      ((ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin r => Fin n → K) l).comp
      ((ContinuousLinearMap.fst K _ _).comp (ContinuousLinearMap.snd K _ _)))
  let c (l : Fin r) : FactorSpace K m n p r →L[K] K :=
    (ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin p => K) k).comp
      ((ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin r => Fin p → K) l).comp
      ((ContinuousLinearMap.snd K _ _).comp (ContinuousLinearMap.snd K _ _)))
  have h := HasStrictFDerivAt.sum (u := Finset.univ) (fun l _ =>
    (((a l).hasStrictFDerivAt (x := x)).mul
      ((b l).hasStrictFDerivAt (x := x))).mul ((c l).hasStrictFDerivAt (x := x)))
  convert! h using 1
  · funext z
    simp [a, b, c, Finset.sum_apply]
  · apply ContinuousLinearMap.ext
    intro d
    change addMapDeriv x d k i j = _
    simp [a, b, c, addMapDeriv_apply]
    apply Finset.sum_congr rfl
    intro l _
    ring

omit [CompleteSpace K] in
/-- A neighborhood of representable tensors suffices, by scalar invariance. -/
theorem maxRankLe_of_addMap_range_mem_nhds
    (h : Set.range (addMap (K := K) (m := m) (n := n) (p := p) (r := r)) ∈
      nhds (0 : Tensor3 K m n p)) : MaxRankLe K m n p r := by
  let : NormedAddCommGroup (Tensor3 K m n p) :=
    inferInstanceAs (NormedAddCommGroup (Fin p → Fin m → Fin n → K))
  let : NormedSpace K (Tensor3 K m n p) :=
    inferInstanceAs (NormedSpace K (Fin p → Fin m → Fin n → K))
  obtain ⟨δ, hδ, hball⟩ := (Metric.mem_nhds_iff (α := Tensor3 K m n p)).mp h
  intro T
  obtain ⟨c, hc, hcδ⟩ := NormedField.exists_norm_lt K
    (show 0 < δ / (‖T‖ + 1) by positivity)
  have hc0 : c ≠ 0 := norm_pos_iff.mp hc
  have hsmall : ‖c • T‖ < δ := by
    rw [norm_smul]
    have hb := (lt_div_iff₀ (show 0 < ‖T‖ + 1 by positivity)).mp hcδ
    nlinarith
  obtain ⟨x, hx⟩ := hball (show c • T ∈ Metric.ball 0 δ by simpa using hsmall)
  have hrank : HasRankLe (c • T) r := hasRankLe_iff_exists_addMap.mpr ⟨x, hx⟩
  simpa [smul_smul, hc0] using hasRankLe_smul hrank c⁻¹

/-- A surjective strict differential at a zero decomposition bounds every tensor rank.

This uses the submersion form of the inverse function theorem, and applies over
any complete nontrivially normed field.
-/
theorem maxRankLe_of_regularZeroDecomp (x : FactorSpace K m n p r)
    (L : FactorSpace K m n p r →L[K] Tensor3 K m n p)
    (hzero : addMap x = 0) (hderiv : HasStrictFDerivAt addMap L x)
    (hsurj : Function.Surjective L) : MaxRankLe K m n p r := by
  let : NormedAddCommGroup (Tensor3 K m n p) :=
    inferInstanceAs (NormedAddCommGroup (Fin p → Fin m → Fin n → K))
  let : NormedSpace K (Tensor3 K m n p) :=
    inferInstanceAs (NormedSpace K (Fin p → Fin m → Fin n → K))
  let : CompleteSpace (Tensor3 K m n p) :=
    inferInstanceAs (CompleteSpace (Fin p → Fin m → Fin n → K))
  apply maxRankLe_of_addMap_range_mem_nhds
  have hmap := hderiv.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj)
  rw [hzero] at hmap
  rw [← hmap]
  exact Filter.range_mem_map

/-- Callers can check the explicit differential instead of supplying a derivative proof. -/
theorem maxRankLe_of_surjective_addMapDeriv (x : FactorSpace K m n p r)
    (hzero : addMap x = 0) (hsurj : Function.Surjective (addMapDeriv x)) :
    MaxRankLe K m n p r :=
  maxRankLe_of_regularZeroDecomp x (addMapDeriv x) hzero (hasStrictFDerivAt_addMap x) hsurj

end Normed

/-- The submersion criterion over the real numbers. -/
theorem maxRankLe_real_of_regularZeroDecomp {m n p r : ℕ}
    (x : FactorSpace ℝ m n p r) (hzero : addMap x = 0)
    (hsurj : Function.Surjective (addMapDeriv x)) : MaxRankLe ℝ m n p r :=
  maxRankLe_of_surjective_addMapDeriv x hzero hsurj

/-- A real regular zero decomposition bounds rank over every real closed field. -/
theorem maxRankLe_realClosed_of_regularZeroDecomp {m n p r : ℕ}
    (R : Type*) [Field R] [IsRealClosed R]
    (x : FactorSpace ℝ m n p r) (hzero : addMap x = 0)
    (hsurj : Function.Surjective (addMapDeriv x)) : MaxRankLe R m n p r :=
  (maxRankLe_realClosed_iff ℝ R).mp (maxRankLe_real_of_regularZeroDecomp x hzero hsurj)


/-- Apply a homomorphism to each coordinate of a factor family. -/
def mapFactors {K F : Type*} [CommSemiring K] [CommSemiring F]
    (σ : K →+* F) {m n p r : ℕ} (x : FactorSpace K m n p r) : FactorSpace F m n p r :=
  (fun l i => σ (x.1 l i), fun l j => σ (x.2.1 l j), fun l k => σ (x.2.2 l k))

/-- Apply a homomorphism to each tensor entry. -/
def mapTensor {K F : Type*} [CommSemiring K] [CommSemiring F]
    (σ : K →+* F) {m n p : ℕ} (T : Tensor3 K m n p) : Tensor3 F m n p :=
  fun k i j => σ (T k i j)

/-- Formation of the addition map commutes with change of scalars. -/
theorem addMap_mapFactors {K F : Type*} [CommSemiring K] [CommSemiring F]
    (σ : K →+* F) {m n p r : ℕ} (x : FactorSpace K m n p r) :
    addMap (mapFactors σ x) = mapTensor σ (addMap x) := by
  ext k i j
  simp [addMap, mapFactors, mapTensor, map_sum, map_mul]

/-- The polynomial differential also commutes with change of scalars. -/
theorem addMapDerivLin_mapFactors {K F : Type*} [CommSemiring K] [CommSemiring F]
    (σ : K →+* F) {m n p r : ℕ} (x d : FactorSpace K m n p r) :
    addMapDerivLin (mapFactors σ x) (mapFactors σ d) =
      mapTensor σ (addMapDerivLin x d) := by
  ext k i j
  change (∑ l : Fin r,
    (σ (d.1 l i) * σ (x.2.1 l j) * σ (x.2.2 l k) +
      σ (x.1 l i) * σ (d.2.1 l j) * σ (x.2.2 l k) +
      σ (x.1 l i) * σ (x.2.1 l j) * σ (d.2.2 l k))) =
    σ (∑ l : Fin r, (d.1 l i * x.2.1 l j * x.2.2 l k +
      x.1 l i * d.2.1 l j * x.2.2 l k + x.1 l i * x.2.1 l j * d.2.2 l k))
  simp only [map_sum, map_add, map_mul]

/-- Complexification of the continuous differential at a real point. -/
theorem addMapDeriv_complexify {m n p r : ℕ} (x d : FactorSpace ℝ m n p r) :
    addMapDeriv (mapFactors Complex.ofRealHom x) (mapFactors Complex.ofRealHom d) =
      mapTensor Complex.ofRealHom (addMapDeriv x d) :=
  addMapDerivLin_mapFactors Complex.ofRealHom x d

/-- Surjectivity of a real differential implies surjectivity of its complexification.

Lift real and imaginary parts separately and combine the lifts by complex linearity.
-/
theorem surjective_addMapDeriv_complexify {m n p r : ℕ} (x : FactorSpace ℝ m n p r)
    (h : Function.Surjective (addMapDeriv x)) :
    Function.Surjective (addMapDeriv (mapFactors Complex.ofRealHom x)) := by
  intro T
  obtain ⟨a, ha⟩ := h (fun k i j => (T k i j).re)
  obtain ⟨b, hb⟩ := h (fun k i j => (T k i j).im)
  refine ⟨mapFactors Complex.ofRealHom a + Complex.I • mapFactors Complex.ofRealHom b, ?_⟩
  rw [map_add, map_smul, addMapDeriv_complexify, addMapDeriv_complexify, ha, hb]
  ext k i j
  change ((T k i j).re : ℂ) + Complex.I * ((T k i j).im : ℂ) = T k i j
  simpa [mul_comm] using Complex.re_add_im (T k i j)

/-- A single real regular decomposition of zero bounds complex tensor rank. -/
theorem maxRankLe_complex_of_real_regularZeroDecomp {m n p r : ℕ}
    (x : FactorSpace ℝ m n p r) (hzero : addMap x = 0)
    (hsurj : Function.Surjective (addMapDeriv x)) : MaxRankLe ℂ m n p r := by
  apply maxRankLe_of_surjective_addMapDeriv (mapFactors Complex.ofRealHom x)
  · rw [addMap_mapFactors, hzero]
    ext k i j
    exact map_zero Complex.ofRealHom
  · exact surjective_addMapDeriv_complexify x hsurj

private theorem linearIndependent_lift_nonzero
    {K V ι β : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] [Fintype β] (v : ι → V) (w : ι → β → K)
    (hv : LinearIndependent K v) (hw : ∀ i, w i ≠ 0) :
    LinearIndependent K (fun i b => w i b • v i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hb (b : β) : ∑ j, (c j * w j b) • v j = 0 := by
    simpa [Finset.sum_apply, smul_smul] using congrArg (fun f => f b) hc
  have hcoeff (b : β) : c i * w i b = 0 :=
    Fintype.linearIndependent_iff.mp hv _ (hb b) i
  obtain ⟨b, hb⟩ : ∃ b, w i b ≠ 0 := by
    by_contra h
    exact hw i (funext fun b => by simpa using not_exists.mp h b)
  exact (mul_eq_zero.mp (hcoeff b)).resolve_right hb

/-- Lifting vectors by nonzero factors cannot decrease the dimension of their span.

Contract a linear relation in the lifted family at each coordinate. Independence
of the original family then forces each coefficient to vanish. A basis selected
from the original family gives the dimension inequality.
-/
theorem finrank_span_le_finrank_span_lift
    {K V ι β : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [Fintype ι] [Fintype β]
    (v : ι → V) (w : ι → β → K) (hw : ∀ i, w i ≠ 0) :
    Module.finrank K (Submodule.span K (Set.range v)) ≤
      Module.finrank K (Submodule.span K (Set.range (fun i b => w i b • v i))) := by
  classical
  obtain ⟨f, hf, _, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose t ht using hf
  have hv : LinearIndependent K (fun i => v (t i)) := by
    simpa only [ht] using hind
  have hlift := linearIndependent_lift_nonzero (fun i => v (t i))
    (fun i => w (t i)) hv (fun i => hw (t i))
  have hle := Submodule.finrank_mono (R := K) (Submodule.span_mono
    (show Set.range (fun i b => w (t i) b • v (t i)) ⊆
      Set.range (fun i b => w i b • v i) from
      by rintro _ ⟨i, rfl⟩; exact ⟨t i, rfl⟩))
  rw [finrank_span_eq_card hlift, Fintype.card_fin] at hle
  exact hle

/-- Span of the products of two factor families. -/
def rdzPairSpan {K : Type*} [Field K] {a b r : ℕ}
    (u : Fin r → Fin a → K) (v : Fin r → Fin b → K) :
    Submodule K (Fin a → Fin b → K) :=
  Submodule.span K (Set.range (fun l i j => u l i * v l j))

/-- Span of the individual summands, with coordinates ordered by the three modes. -/
def rdzZeroSpan {K : Type*} [Field K] {m n p r : ℕ}
    (x : FactorSpace K m n p r) : Submodule K (Fin m → Fin n → Fin p → K) :=
  Submodule.span K (Set.range (fun l i j k => x.1 l i * x.2.1 l j * x.2.2 l k))

private theorem finrank_pair_le_of_equiv
    {K : Type*} [Field K] {a b c m n p r : ℕ}
    (u : Fin r → Fin a → K) (v : Fin r → Fin b → K) (w : Fin r → Fin c → K)
    (x : FactorSpace K m n p r)
    (e : (Fin c → Fin a → Fin b → K) ≃ₗ[K] (Fin m → Fin n → Fin p → K))
    (hw : ∀ l, w l ≠ 0)
    (he : ∀ l, e (fun k i j => w l k * (u l i * v l j)) =
      fun i j k => x.1 l i * x.2.1 l j * x.2.2 l k) :
    Module.finrank K (rdzPairSpan u v) ≤ Module.finrank K (rdzZeroSpan x) := by
  have h := finrank_span_le_finrank_span_lift (fun l i j => u l i * v l j) w hw
  have hm : (Submodule.span K (Set.range (fun l k i j => w l k * (u l i * v l j)))).map
      e.toLinearMap = rdzZeroSpan x := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    exact congrArg Set.range (funext he)
  rw [← hm, e.finrank_map_eq]
  exact h

/-- The span of the triple products has dimension at least that of every pair span.

This is the contraction step in the strengthened RDZ lower bound. It requires
only nonvanishing of the factor contracted away, and holds over every field.
-/
theorem finrank_zeroSpan_ge_max_pairSpan {K : Type*} [Field K] {m n p r : ℕ}
    (x : FactorSpace K m n p r)
    (hne : ∀ l, x.1 l ≠ 0 ∧ x.2.1 l ≠ 0 ∧ x.2.2 l ≠ 0) :
    max (Module.finrank K (rdzPairSpan x.2.1 x.2.2))
      (max (Module.finrank K (rdzPairSpan x.1 x.2.2))
        (Module.finrank K (rdzPairSpan x.1 x.2.1))) ≤
      Module.finrank K (rdzZeroSpan x) := by
  apply max_le
  · let e : (Fin m → Fin n → Fin p → K) ≃ₗ[K] (Fin m → Fin n → Fin p → K) :=
      LinearEquiv.refl K _
    apply finrank_pair_le_of_equiv x.2.1 x.2.2 x.1 x e (fun l => (hne l).1)
    intro l
    funext i j k
    change x.1 l i * (x.2.1 l j * x.2.2 l k) = _
    ring
  · apply max_le
    · let e : (Fin n → Fin m → Fin p → K) ≃ₗ[K] (Fin m → Fin n → Fin p → K) :=
        { toFun := fun f i j k => f j i k
          invFun := fun f j i k => f i j k
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      apply finrank_pair_le_of_equiv x.1 x.2.2 x.2.1 x e (fun l => (hne l).2.1)
      intro l
      funext i j k
      change x.2.1 l j * (x.1 l i * x.2.2 l k) = _
      ring
    · let e : (Fin p → Fin m → Fin n → K) ≃ₗ[K] (Fin m → Fin n → Fin p → K) :=
        { toFun := fun f i j k => f k i j
          invFun := fun f k i j => f i j k
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      apply finrank_pair_le_of_equiv x.1 x.2.1 x.2.2 x e (fun l => (hne l).2.2)
      intro l
      funext i j k
      change x.2.2 l k * (x.1 l i * x.2.1 l j) = _
      ring

/-- A zero decomposition forces the pair span and the opposite factor span
into complementary dimensions in the space of coefficients. -/
theorem finrank_pairSpan_add_finrank_factorSpan_le {K : Type*} [Field K] {m n p r : ℕ}
    (x : FactorSpace K m n p r) (hzero : addMap x = 0) :
    Module.finrank K (rdzPairSpan x.2.1 x.2.2) +
      Module.finrank K (Submodule.span K (Set.range x.1)) ≤ r := by
  let A : Matrix (Fin n × Fin p) (Fin r) K := fun jk l => x.2.1 l jk.1 * x.2.2 l jk.2
  let B : Matrix (Fin r) (Fin m) K := fun l i => x.1 l i
  have hAB : A * B = 0 := by
    ext jk i
    change (∑ l : Fin r, (x.2.1 l jk.1 * x.2.2 l jk.2) * x.1 l i) = 0
    calc
      _ = ∑ l : Fin r, x.1 l i * x.2.1 l jk.1 * x.2.2 l jk.2 := by
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = 0 := congrFun (congrFun (congrFun hzero jk.2) i) jk.1
  let e : ((Fin n × Fin p) → K) ≃ₗ[K] (Fin n → Fin p → K) :=
    { toFun := fun f j k => f (j, k)
      invFun := fun f jk => f jk.1 jk.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hA : A.rank = Module.finrank K (rdzPairSpan x.2.1 x.2.2) := by
    have hm : (Submodule.span K (Set.range A.col)).map e.toLinearMap =
        rdzPairSpan x.2.1 x.2.2 := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← hm, e.finrank_map_eq, Matrix.finrank_span_range_col]
  have hB : B.rank = Module.finrank K (Submodule.span K (Set.range x.1)) :=
    B.finrank_span_range_row.symm
  simpa only [hA, hB, Fintype.card_fin] using Matrix.rank_add_rank_le_card_of_mul_eq_zero hAB

/-- All three opposite pair-span bounds, without any nonvanishing assumption. -/
theorem finrank_pairSpan_bounds {K : Type*} [Field K] {m n p r : ℕ}
    (x : FactorSpace K m n p r) (hzero : addMap x = 0) :
    Module.finrank K (rdzPairSpan x.2.1 x.2.2) ≤
        r - Module.finrank K (Submodule.span K (Set.range x.1)) ∧
    Module.finrank K (rdzPairSpan x.1 x.2.2) ≤
        r - Module.finrank K (Submodule.span K (Set.range x.2.1)) ∧
    Module.finrank K (rdzPairSpan x.1 x.2.1) ≤
        r - Module.finrank K (Submodule.span K (Set.range x.2.2)) := by
  have h₁ := finrank_pairSpan_add_finrank_factorSpan_le x hzero
  have hz₂ : addMap (x.2.1, x.1, x.2.2) = 0 := by
    ext k j i
    change (∑ l, x.2.1 l j * x.1 l i * x.2.2 l k) = 0
    convert congrFun (congrFun (congrFun hzero k) i) j using 1
    apply Finset.sum_congr rfl
    intro l _
    ring
    rfl
  have hz₃ : addMap (x.2.2, x.1, x.2.1) = 0 := by
    ext j k i
    change (∑ l, x.2.2 l k * x.1 l i * x.2.1 l j) = 0
    convert congrFun (congrFun (congrFun hzero k) i) j using 1
    apply Finset.sum_congr rfl
    intro l _
    ring
    rfl
  have h₂ := finrank_pairSpan_add_finrank_factorSpan_le _ hz₂
  have h₃ := finrank_pairSpan_add_finrank_factorSpan_le _ hz₃
  exact ⟨Nat.le_sub_of_add_le h₁, Nat.le_sub_of_add_le h₂, Nat.le_sub_of_add_le h₃⟩

end TensorRankCore
