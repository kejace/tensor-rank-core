module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-!
# Quantitative Krawczyk certificates

All vector norms are the supremum norm. Matrix bounds use the maximum absolute row sum,
including the value zero for a matrix with no rows.
-/

@[expose] public section

namespace TensorRankCore.Krawczyk

open scoped BigOperators NNReal

/-- Maximum absolute row sum, with value zero when the row index is empty. -/
noncomputable def matInfNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ((Finset.univ.sup fun i => ∑ j, ‖A i j‖₊ : ℝ≥0) : ℝ)

variable {m n k : ℕ}

theorem matInfNorm_nonneg (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ matInfNorm A :=
  NNReal.coe_nonneg _

theorem matInfNorm_le_iff (A : Matrix (Fin m) (Fin n) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    matInfNorm A ≤ c ↔ ∀ i, ∑ j, |A i j| ≤ c := by
  lift c to ℝ≥0 using hc
  rw [matInfNorm, NNReal.coe_le_coe, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_const]
  congr! 1
  rw [← NNReal.coe_le_coe]
  simp [NNReal.coe_sum, Real.norm_eq_abs]

private theorem matInfNorm_eq_aux (A : Matrix (Fin m) (Fin n) ℝ) :
    matInfNorm A = @norm _ Matrix.linftyOpSeminormedAddCommGroup.toSeminormedAddGroup.toNorm A := by
  exact (Matrix.linfty_opNorm_def A).symm

theorem norm_mulVec_le (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    ‖A.mulVec x‖ ≤ matInfNorm A * ‖x‖ := by
  rw [matInfNorm_eq_aux]
  exact Matrix.linfty_opNorm_mulVec A x

theorem matInfNorm_mul_le (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) :
    matInfNorm (A * B) ≤ matInfNorm A * matInfNorm B := by
  simp only [matInfNorm_eq_aux]
  exact Matrix.linfty_opNorm_mul A B

theorem matInfNorm_add_le (A B : Matrix (Fin m) (Fin n) ℝ) :
    matInfNorm (A + B) ≤ matInfNorm A + matInfNorm B := by
  let := Matrix.linftyOpSeminormedAddCommGroup (m := Fin m) (n := Fin n) (α := ℝ)
  simpa only [matInfNorm_eq_aux] using norm_add_le A B

theorem matInfNorm_neg (A : Matrix (Fin m) (Fin n) ℝ) : matInfNorm (-A) = matInfNorm A := by
  simp [matInfNorm]

theorem matInfNorm_sub_le (A B : Matrix (Fin m) (Fin n) ℝ) :
    matInfNorm (A - B) ≤ matInfNorm A + matInfNorm B := by
  simpa only [sub_eq_add_neg, matInfNorm_neg] using matInfNorm_add_le A (-B)

theorem opNorm_mulVecLin_le (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A.mulVecLin.toContinuousLinearMap‖ ≤ matInfNorm A := by
  exact ContinuousLinearMap.opNorm_le_bound _ (matInfNorm_nonneg A) (norm_mulVec_le A)

theorem injective_of_matInfNorm_one_sub_lt_one (A : Matrix (Fin n) (Fin n) ℝ)
    (h : matInfNorm (1 - A) < 1) : Function.Injective A.mulVec := by
  intro x y hxy
  have hz : A.mulVec (x - y) = 0 := by simp [Matrix.mulVec_sub, hxy]
  have he : (1 - A).mulVec (x - y) = x - y := by simp [Matrix.sub_mulVec, hz]
  have hb := norm_mulVec_le (1 - A) (x - y)
  rw [he] at hb
  have hn : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

theorem surjective_of_matInfNorm_one_sub_lt_one (A : Matrix (Fin n) (Fin n) ℝ)
    (h : matInfNorm (1 - A) < 1) : Function.Surjective A.mulVec :=
  LinearMap.surjective_of_injective (f := A.mulVecLin)
    (injective_of_matInfNorm_one_sub_lt_one A h)

theorem isUnit_of_matInfNorm_one_sub_lt_one (A : Matrix (Fin n) (Fin n) ℝ)
    (h : matInfNorm (1 - A) < 1) : IsUnit A :=
  Matrix.mulVec_injective_iff_isUnit.mp (injective_of_matInfNorm_one_sub_lt_one A h)

theorem det_ne_zero_of_matInfNorm_one_sub_lt_one (A : Matrix (Fin n) (Fin n) ℝ)
    (h : matInfNorm (1 - A) < 1) : A.det ≠ 0 :=
  (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_of_matInfNorm_one_sub_lt_one A h) |>.ne_zero

/-- A Jacobian row-sum bound gives a Lipschitz bound on a closed ball. -/
theorem norm_image_sub_le (g : (Fin n → ℝ) → (Fin n → ℝ))
    (Dg : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ρ θ : ℝ)
    (hg : ∀ y ∈ Metric.closedBall 0 ρ,
      HasFDerivAt g (Dg y).mulVecLin.toContinuousLinearMap y)
    (hDg : ∀ y ∈ Metric.closedBall 0 ρ, matInfNorm (Dg y) ≤ θ)
    {y₁ y₂ : Fin n → ℝ} (h₁ : y₁ ∈ Metric.closedBall 0 ρ)
    (h₂ : y₂ ∈ Metric.closedBall 0 ρ) : ‖g y₁ - g y₂‖ ≤ θ * ‖y₁ - y₂‖ := by
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y hy => (hg y hy).hasFDerivWithinAt)
    (fun y hy => (opNorm_mulVecLin_le _).trans (hDg y hy))
    (convex_closedBall 0 ρ) h₂ h₁

private theorem exists_fixedPoint_ball_aux (g : (Fin n → ℝ) → (Fin n → ℝ))
    {ρ θ ε : ℝ} (hρ : 0 ≤ ρ) (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    (hε : ‖g 0‖ ≤ ε) (hcontr : ε ≤ (1 - θ) * ρ)
    (hLip : ∀ x ∈ Metric.closedBall 0 ρ, ∀ y ∈ Metric.closedBall 0 ρ,
      ‖g x - g y‖ ≤ θ * ‖x - y‖) :
    ∃ y, ‖y‖ ≤ ρ ∧ g y = y := by
  let B := Metric.closedBall (0 : Fin n → ℝ) ρ
  have hzero : (0 : Fin n → ℝ) ∈ B := by simpa [B] using hρ
  have hmaps : Set.MapsTo g B B := by
    intro y hy
    have hy' : ‖y‖ ≤ ρ := by simpa [B] using hy
    have hb := hLip y hy 0 hzero
    have ht := norm_add_le (g y - g 0) (g 0)
    have hm := mul_le_mul_of_nonneg_left hy' hθ₀
    simp only [sub_zero, sub_add_cancel] at hb ht
    simp only [B, Metric.mem_closedBall, dist_zero_right]
    linarith
  let f : B → B := fun y => ⟨g y, hmaps y.property⟩
  have hf : ContractingWith ⟨θ, hθ₀⟩ f := by
    refine ⟨hθ, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    exact hLip x x.property y y.property
  let : Nonempty B := ⟨⟨0, hzero⟩⟩
  let y := hf.fixedPoint f
  refine ⟨y, ?_, ?_⟩
  · simpa only [B, Metric.mem_closedBall, dist_zero_right] using y.property
  · exact congrArg Subtype.val hf.fixedPoint_isFixedPt

private theorem hasFDerivAt_krawczyk_aux
    (F : (Fin m → ℝ) → (Fin n → ℝ))
    (J : (Fin m → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin m → ℝ) (R : Matrix (Fin m) (Fin n) ℝ)
    (hF : ∀ x, HasStrictFDerivAt F (J x).mulVecLin.toContinuousLinearMap x)
    (y : Fin n → ℝ) :
    HasFDerivAt (fun y => y - F (x₀ + R.mulVec y))
      (1 - J (x₀ + R.mulVec y) * R).mulVecLin.toContinuousLinearMap y := by
  have hd := (hasFDerivAt_id y).sub ((hF _).hasFDerivAt.comp y
    (R.mulVecLin.toContinuousLinearMap.hasFDerivAt.const_add x₀))
  convert hd using 1 <;> ext z i <;>
    simp [Matrix.mulVec_mulVec]

private theorem jacobian_bound_aux
    (J : (Fin m → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin m → ℝ) (R : Matrix (Fin m) (Fin n) ℝ)
    {α rNorm C₁ C₂ ρ : ℝ} (hρ : 0 ≤ ρ) (hr : 0 ≤ rNorm)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (hα : matInfNorm (1 - J x₀ * R) ≤ α) (hR : matInfNorm R ≤ rNorm)
    (hLip : ∀ Δ, ‖Δ‖ ≤ rNorm * ρ →
      matInfNorm (J (x₀ + Δ) - J x₀) ≤ C₁ * ‖Δ‖ + C₂ * ‖Δ‖ ^ 2)
    {y : Fin n → ℝ} (hy : ‖y‖ ≤ ρ) :
    matInfNorm (1 - J (x₀ + R.mulVec y) * R) ≤
      α + C₁ * rNorm ^ 2 * ρ + C₂ * rNorm ^ 3 * ρ ^ 2 := by
  have hd : ‖R.mulVec y‖ ≤ rNorm * ρ :=
    (norm_mulVec_le R y).trans (mul_le_mul hR hy (norm_nonneg _) hr)
  have hl := hLip (R.mulVec y) hd
  have hs : ‖R.mulVec y‖ ^ 2 ≤ (rNorm * ρ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hb : matInfNorm (J (x₀ + R.mulVec y) - J x₀) ≤
      C₁ * (rNorm * ρ) + C₂ * (rNorm * ρ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hd h₁, mul_le_mul_of_nonneg_left hs h₂]
  have he : 1 - J (x₀ + R.mulVec y) * R =
      (1 - J x₀ * R) - (J (x₀ + R.mulVec y) - J x₀) * R := by rw [Matrix.sub_mul]; abel
  rw [he]
  calc
    _ ≤ matInfNorm (1 - J x₀ * R) +
        matInfNorm ((J (x₀ + R.mulVec y) - J x₀) * R) := matInfNorm_sub_le _ _
    _ ≤ α + (C₁ * (rNorm * ρ) + C₂ * (rNorm * ρ) ^ 2) * rNorm :=
      add_le_add hα ((matInfNorm_mul_le _ _).trans
        (mul_le_mul hb hR (matInfNorm_nonneg _) (by positivity)))
    _ = _ := by ring

/-- A quantitative Krawczyk certificate gives a root with a surjective Jacobian. -/
theorem exists_root_and_surjective
    (F : (Fin m → ℝ) → (Fin n → ℝ))
    (J : (Fin m → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin m → ℝ) (R : Matrix (Fin m) (Fin n) ℝ)
    (ε α rNorm C₁ C₂ ρ : ℝ) (hρ : 0 < ρ) (hr : 0 ≤ rNorm)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (hF : ∀ x, HasStrictFDerivAt F (J x).mulVecLin.toContinuousLinearMap x)
    (hε : ‖F x₀‖ ≤ ε) (hα : matInfNorm (1 - J x₀ * R) ≤ α)
    (hR : matInfNorm R ≤ rNorm)
    (hLip : ∀ Δ, ‖Δ‖ ≤ rNorm * ρ →
      matInfNorm (J (x₀ + Δ) - J x₀) ≤ C₁ * ‖Δ‖ + C₂ * ‖Δ‖ ^ 2)
    (hθ : α + C₁ * rNorm ^ 2 * ρ + C₂ * rNorm ^ 3 * ρ ^ 2 < 1)
    (hcontr : ε ≤ (1 - (α + C₁ * rNorm ^ 2 * ρ + C₂ * rNorm ^ 3 * ρ ^ 2)) * ρ) :
    ∃ y : Fin n → ℝ, ‖y‖ ≤ ρ ∧ F (x₀ + R.mulVec y) = 0 ∧
      Function.Surjective (J (x₀ + R.mulVec y)).mulVecLin ∧
      IsUnit (J (x₀ + R.mulVec y) * R) := by
  let θ := α + C₁ * rNorm ^ 2 * ρ + C₂ * rNorm ^ 3 * ρ ^ 2
  let g := fun y => y - F (x₀ + R.mulVec y)
  have hθ₀ : 0 ≤ θ := by
    have ha := (matInfNorm_nonneg _).trans hα
    dsimp [θ]
    positivity
  have hb : ∀ y, ‖y‖ ≤ ρ → matInfNorm (1 - J (x₀ + R.mulVec y) * R) ≤ θ :=
    fun _ hy => jacobian_bound_aux J x₀ R hρ.le hr h₁ h₂ hα hR hLip hy
  have hg : ‖g 0‖ ≤ ε := by simpa [g] using hε
  obtain ⟨y, hy, hfix⟩ := exists_fixedPoint_ball_aux g hρ.le hθ₀ hθ hg hcontr
    (fun x hx y hy => norm_image_sub_le g _ ρ θ
      (fun z _ => hasFDerivAt_krawczyk_aux F J x₀ R hF z)
      (fun z hz => hb z (by simpa using hz)) hx hy)
  have hu := isUnit_of_matInfNorm_one_sub_lt_one _ ((hb y hy).trans_lt hθ)
  refine ⟨y, hy, ?_, ?_, hu⟩
  · exact sub_eq_self.mp hfix
  · have hs := surjective_of_matInfNorm_one_sub_lt_one _ ((hb y hy).trans_lt hθ)
    intro z
    obtain ⟨w, hw⟩ := hs z
    exact ⟨R.mulVec w, by simpa [Matrix.mulVec_mulVec] using hw⟩

/-- Rational arithmetic suffices for the scalar inequalities in a Krawczyk certificate. -/
theorem exists_root_and_surjective_rat
    (F : (Fin m → ℝ) → (Fin n → ℝ))
    (J : (Fin m → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin m → ℝ) (R : Matrix (Fin m) (Fin n) ℝ)
    (ε α rNorm C₁ C₂ ρ : ℚ) (hρ : 0 < ρ) (hr : 0 ≤ rNorm)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (hF : ∀ x, HasStrictFDerivAt F (J x).mulVecLin.toContinuousLinearMap x)
    (hε : ‖F x₀‖ ≤ (ε : ℝ)) (hα : matInfNorm (1 - J x₀ * R) ≤ (α : ℝ))
    (hR : matInfNorm R ≤ (rNorm : ℝ))
    (hLip : ∀ Δ, ‖Δ‖ ≤ (rNorm : ℝ) * (ρ : ℝ) →
      matInfNorm (J (x₀ + Δ) - J x₀) ≤ (C₁ : ℝ) * ‖Δ‖ + (C₂ : ℝ) * ‖Δ‖ ^ 2)
    (hθ : α + C₁ * rNorm ^ 2 * ρ + C₂ * rNorm ^ 3 * ρ ^ 2 < 1)
    (hcontr : ε ≤ (1 - (α + C₁ * rNorm ^ 2 * ρ + C₂ * rNorm ^ 3 * ρ ^ 2)) * ρ) :
    ∃ y : Fin n → ℝ, ‖y‖ ≤ (ρ : ℝ) ∧ F (x₀ + R.mulVec y) = 0 ∧
      Function.Surjective (J (x₀ + R.mulVec y)).mulVecLin ∧
      IsUnit (J (x₀ + R.mulVec y) * R) := by
  apply exists_root_and_surjective F J x₀ R ε α rNorm C₁ C₂ ρ
    (by exact_mod_cast hρ) (by exact_mod_cast hr)
    (by exact_mod_cast h₁) (by exact_mod_cast h₂) hF hε hα hR hLip
  · exact_mod_cast hθ
  · exact_mod_cast hcontr

/-- Block layout: all `u` coordinates, followed by all `v`, followed by all `w`. -/
def tensorInEquiv (a b c r : ℕ) :
    (Fin r × Fin a) ⊕ ((Fin r × Fin b) ⊕ (Fin r × Fin c)) ≃
      Fin (r * a + (r * b + r * c)) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans
      finSumFinEquiv

/-- Row-major flattening of the three output indices. -/
def tensorOutEquiv (a b c : ℕ) : Fin a × (Fin b × Fin c) ≃ Fin (a * (b * c)) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- Sum of `r` decomposable tensors, in block coordinates. -/
noncomputable def tensorPhi {a b c r : ℕ}
    (x : Fin (r * a + (r * b + r * c)) → ℝ) : Fin (a * (b * c)) → ℝ :=
  fun q => let ijk := (tensorOutEquiv a b c).symm q
    ∑ t, x (tensorInEquiv a b c r (.inl (t, ijk.1))) *
      x (tensorInEquiv a b c r (.inr (.inl (t, ijk.2.1)))) *
      x (tensorInEquiv a b c r (.inr (.inr (t, ijk.2.2))))

/-- Exact Jacobian of the tensor addition map. -/
noncomputable def tensorPhiJac {a b c r : ℕ}
    (x : Fin (r * a + (r * b + r * c)) → ℝ) :
    Matrix (Fin (a * (b * c))) (Fin (r * a + (r * b + r * c))) ℝ :=
  fun q p => let ijk := (tensorOutEquiv a b c).symm q
    match (tensorInEquiv a b c r).symm p with
    | .inl (t, i) => if i = ijk.1 then
        x (tensorInEquiv a b c r (.inr (.inl (t, ijk.2.1)))) *
        x (tensorInEquiv a b c r (.inr (.inr (t, ijk.2.2)))) else 0
    | .inr (.inl (t, j)) => if j = ijk.2.1 then
        x (tensorInEquiv a b c r (.inl (t, ijk.1))) *
        x (tensorInEquiv a b c r (.inr (.inr (t, ijk.2.2)))) else 0
    | .inr (.inr (t, k)) => if k = ijk.2.2 then
        x (tensorInEquiv a b c r (.inl (t, ijk.1))) *
        x (tensorInEquiv a b c r (.inr (.inl (t, ijk.2.1)))) else 0

private theorem tensorPhiJac_apply_aux {a b c r : ℕ}
    (x d : Fin (r * a + (r * b + r * c)) → ℝ) (q : Fin (a * (b * c))) :
    (tensorPhiJac x).mulVec d q =
      let ijk := (tensorOutEquiv a b c).symm q
      ∑ t, (d (tensorInEquiv a b c r (.inl (t, ijk.1))) *
        x (tensorInEquiv a b c r (.inr (.inl (t, ijk.2.1)))) *
        x (tensorInEquiv a b c r (.inr (.inr (t, ijk.2.2)))) +
        x (tensorInEquiv a b c r (.inl (t, ijk.1))) *
        d (tensorInEquiv a b c r (.inr (.inl (t, ijk.2.1)))) *
        x (tensorInEquiv a b c r (.inr (.inr (t, ijk.2.2)))) +
        x (tensorInEquiv a b c r (.inl (t, ijk.1))) *
        x (tensorInEquiv a b c r (.inr (.inl (t, ijk.2.1)))) *
        d (tensorInEquiv a b c r (.inr (.inr (t, ijk.2.2))))) := by
  unfold Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp (tensorInEquiv a b c r)]
  simp [tensorPhiJac, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- The tensor addition map is strictly differentiable with the stated exact Jacobian. -/
theorem hasStrictFDerivAt_tensorPhi {a b c r : ℕ}
    (x : Fin (r * a + (r * b + r * c)) → ℝ) :
    HasStrictFDerivAt tensorPhi (tensorPhiJac x).mulVecLin.toContinuousLinearMap x := by
  let e := tensorInEquiv a b c r
  let o := (tensorOutEquiv a b c).symm
  have hd (q : Fin (a * (b * c))) :=
    HasStrictFDerivAt.sum (u := Finset.univ) (fun t _ =>
      (((hasStrictFDerivAt_apply (𝕜 := ℝ) (e (.inl (t, (o q).1))) x).mul
        (hasStrictFDerivAt_apply (𝕜 := ℝ) (e (.inr (.inl (t, (o q).2.1)))) x)).mul
        (hasStrictFDerivAt_apply (𝕜 := ℝ) (e (.inr (.inr (t, (o q).2.2)))) x)))
  convert hasStrictFDerivAt_pi.mpr hd using 1 <;> ext d q <;>
    simp [tensorPhiJac_apply_aux, e, o, Finset.sum_apply] <;>
    apply Finset.sum_congr rfl <;> intro t ht <;> ring

/-- Twice the sum of the three maximum factor-column absolute sums. -/
noncomputable def tensorC₁ {a b c r : ℕ}
    (x : Fin (r * a + (r * b + r * c)) → ℝ) : ℝ :=
  2 * (matInfNorm (fun i t => x (tensorInEquiv a b c r (.inl (t, i)))) +
    matInfNorm (fun j t => x (tensorInEquiv a b c r (.inr (.inl (t, j))))) +
    matInfNorm (fun k t => x (tensorInEquiv a b c r (.inr (.inr (t, k))))))

theorem tensorC₁_nonneg {a b c r : ℕ}
    (x : Fin (r * a + (r * b + r * c)) → ℝ) : 0 ≤ tensorC₁ x := by
  unfold tensorC₁
  exact mul_nonneg (by norm_num)
    (add_nonneg (add_nonneg (matInfNorm_nonneg _) (matInfNorm_nonneg _))
      (matInfNorm_nonneg _))

private theorem abs_pair_perturb_aux {d u v du dv : ℝ} (hd : 0 ≤ d)
    (hu : |du| ≤ d) (hv : |dv| ≤ d) :
    |(u + du) * (v + dv) - u * v| ≤ (|u| + |v|) * d + d ^ 2 := by
  calc
    _ = |u * dv + v * du + du * dv| := by congr 1; ring
    _ ≤ |u * dv| + |v * du| + |du * dv| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |u| * |dv| + |v| * |du| + |du| * |dv| := by simp only [abs_mul]
    _ ≤ |u| * d + |v| * d + d * d := by gcongr
    _ = _ := by ring

private theorem tensorPhiJac_row_aux {a b c r : ℕ}
    (x z : Fin (r * a + (r * b + r * c)) → ℝ) (q : Fin (a * (b * c))) :
    (∑ p, |(tensorPhiJac x - tensorPhiJac z) q p|) =
      let ijk := (tensorOutEquiv a b c).symm q
      ∑ t, (|x (tensorInEquiv a b c r (.inr (.inl (t, ijk.2.1)))) *
          x (tensorInEquiv a b c r (.inr (.inr (t, ijk.2.2)))) -
        z (tensorInEquiv a b c r (.inr (.inl (t, ijk.2.1)))) *
          z (tensorInEquiv a b c r (.inr (.inr (t, ijk.2.2))))| +
        |x (tensorInEquiv a b c r (.inl (t, ijk.1))) *
          x (tensorInEquiv a b c r (.inr (.inr (t, ijk.2.2)))) -
        z (tensorInEquiv a b c r (.inl (t, ijk.1))) *
          z (tensorInEquiv a b c r (.inr (.inr (t, ijk.2.2))))| +
        |x (tensorInEquiv a b c r (.inl (t, ijk.1))) *
          x (tensorInEquiv a b c r (.inr (.inl (t, ijk.2.1)))) -
        z (tensorInEquiv a b c r (.inl (t, ijk.1))) *
          z (tensorInEquiv a b c r (.inr (.inl (t, ijk.2.1))))|) := by
  rw [← Equiv.sum_comp (tensorInEquiv a b c r)]
  simp [tensorPhiJac, Fintype.sum_sum_type, Fintype.sum_prod_type,
    ite_sub_ite, abs_ite, Finset.sum_add_distrib, add_assoc]

private theorem sum_pairs_perturb_aux {r : ℕ} (u v w du dv dw : Fin r → ℝ)
    {d U V W : ℝ} (hd : 0 ≤ d)
    (hdu : ∀ t, |du t| ≤ d) (hdv : ∀ t, |dv t| ≤ d) (hdw : ∀ t, |dw t| ≤ d)
    (hu : ∑ t, |u t| ≤ U) (hv : ∑ t, |v t| ≤ V) (hw : ∑ t, |w t| ≤ W) :
    (∑ t, (|(v t + dv t) * (w t + dw t) - v t * w t| +
      |(u t + du t) * (w t + dw t) - u t * w t| +
      |(u t + du t) * (v t + dv t) - u t * v t|)) ≤
      2 * (U + V + W) * d + (3 * r : ℝ) * d ^ 2 := by
  calc
    _ ≤ ∑ t, (((|v t| + |w t|) * d + d ^ 2) +
        ((|u t| + |w t|) * d + d ^ 2) + ((|u t| + |v t|) * d + d ^ 2)) := by
      apply Finset.sum_le_sum
      intro t _
      exact add_le_add
        (add_le_add (abs_pair_perturb_aux hd (hdv t) (hdw t))
          (abs_pair_perturb_aux hd (hdu t) (hdw t)))
        (abs_pair_perturb_aux hd (hdu t) (hdv t))
    _ = 2 * ((∑ t, |u t|) + (∑ t, |v t|) + (∑ t, |w t|)) * d +
        (3 * r : ℝ) * d ^ 2 := by
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := by gcongr

/-- The exact quadratic Jacobian bound, with quadratic coefficient `3r`. -/
theorem tensorPhiJac_sub_le {a b c r : ℕ}
    (x Δ : Fin (r * a + (r * b + r * c)) → ℝ) :
    matInfNorm (tensorPhiJac (x + Δ) - tensorPhiJac x) ≤
      tensorC₁ x * ‖Δ‖ + (3 * r : ℝ) * ‖Δ‖ ^ 2 := by
  apply (matInfNorm_le_iff _ (add_nonneg
    (mul_nonneg (tensorC₁_nonneg x) (norm_nonneg _)) (by positivity))).mpr
  intro q
  rw [tensorPhiJac_row_aux]
  let e := tensorInEquiv a b c r
  let ijk := (tensorOutEquiv a b c).symm q
  have hcoord (p) : |Δ p| ≤ ‖Δ‖ := norm_le_pi_norm Δ p
  have hu := (matInfNorm_le_iff
    (fun i t => x (e (.inl (t, i)))) (matInfNorm_nonneg _)).mp le_rfl ijk.1
  have hv := (matInfNorm_le_iff
    (fun j t => x (e (.inr (.inl (t, j))))) (matInfNorm_nonneg _)).mp le_rfl ijk.2.1
  have hw := (matInfNorm_le_iff
    (fun k t => x (e (.inr (.inr (t, k))))) (matInfNorm_nonneg _)).mp le_rfl ijk.2.2
  exact sum_pairs_perturb_aux
    (fun t => x (e (.inl (t, ijk.1))))
    (fun t => x (e (.inr (.inl (t, ijk.2.1)))))
    (fun t => x (e (.inr (.inr (t, ijk.2.2)))))
    (fun t => Δ (e (.inl (t, ijk.1))))
    (fun t => Δ (e (.inr (.inl (t, ijk.2.1)))))
    (fun t => Δ (e (.inr (.inr (t, ijk.2.2)))))
    (norm_nonneg Δ) (fun _ => hcoord _) (fun _ => hcoord _) (fun _ => hcoord _) hu hv hw

end TensorRankCore.Krawczyk
