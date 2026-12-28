module

public import TensorRankCore.ForMathlib.RealClosed.OrderAndIVT
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Galois.Sylow
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic intermediate value and Rolle theorems

We first prove Artin–Schreier using Sylow intermediate fields: odd-degree
extensions are trivial, finite Galois extensions have power-of-two degree, and
the imaginary extension has square roots and hence no quadratic extensions.
This makes the imaginary extension algebraically closed.

Irreducible polynomials consequently have degree at most two. Their signs give
algebraic IVT; consecutive roots and their multiplicities give algebraic Rolle.
We deduce mean value, sign constancy and strict monotonicity statements, and
export the factorization into linear and strictly positive quadratic factors.
All order statements use the canonical ordering constructed in `OrderAndIVT`.
-/

@[expose] public section

noncomputable section

namespace TensorRankCore.RealClosed

open Polynomial

variable {R : Type*} [Field R] [IsRealClosed R]

attribute [local instance] linearOrder isStrictOrderedRing

/-- The polynomial defining the imaginary quadratic extension is irreducible. -/
theorem irreducible_X_sq_add_one : Irreducible (X ^ 2 + 1 : R[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp
  · intro x hx
    have h : x ^ 2 + 1 = 0 := by simpa [IsRoot] using hx
    nlinarith [sq_nonneg x]

instance imaginary_irreducible : Fact (Irreducible (X ^ 2 + 1 : R[X])) :=
  ⟨irreducible_X_sq_add_one⟩

/-- The imaginary quadratic extension of a real-closed field. -/
abbrev ImaginaryExtension (R : Type*) [Field R] := AdjoinRoot (X ^ 2 + 1 : R[X])

/-- The distinguished square root of minus one. -/
def imaginaryUnit (R : Type*) [Field R] : ImaginaryExtension R :=
  AdjoinRoot.root (X ^ 2 + 1)

theorem imaginaryUnit_sq : imaginaryUnit R ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + 1 : R[X])
  simpa [imaginaryUnit, eq_neg_iff_add_eq_zero] using h

/-- The homomorphism underlying conjugation. -/
def conjugationHom : ImaginaryExtension R →ₐ[R] ImaginaryExtension R :=
  AdjoinRoot.liftAlgHom (X ^ 2 + 1) (Algebra.ofId R (ImaginaryExtension R))
    (-imaginaryUnit R) (by simp [imaginaryUnit_sq])

theorem conjugationHom_comp :
    (conjugationHom (R := R)).comp conjugationHom = AlgHom.id R _ := by
  apply AdjoinRoot.algHom_ext
  simp [conjugationHom, imaginaryUnit]

/-- Conjugation fixes the base field and negates the imaginary unit. -/
def conjugation : ImaginaryExtension R ≃ₐ[R] ImaginaryExtension R :=
  AlgEquiv.ofAlgHom conjugationHom conjugationHom conjugationHom_comp conjugationHom_comp

@[simp] theorem conjugation_imaginaryUnit :
    conjugation (imaginaryUnit R) = -imaginaryUnit R := by
  simp [conjugation, conjugationHom, imaginaryUnit]

@[simp] theorem conjugation_apply_apply (z : ImaginaryExtension R) :
    conjugation (conjugation z) = z :=
  AlgHom.congr_fun conjugationHom_comp z

@[simp] theorem conjugation_add_mul_imaginaryUnit (a b : R) :
    conjugation (algebraMap R _ a + algebraMap R _ b * imaginaryUnit R) =
      algebraMap R _ a - algebraMap R _ b * imaginaryUnit R := by
  rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes,
    conjugation_imaginaryUnit, mul_neg, sub_eq_add_neg]

/-- Every element has real and imaginary coordinates. -/
theorem exists_eq_add_mul_imaginaryUnit (z : ImaginaryExtension R) :
    ∃ a b : R, z = algebraMap R _ a + algebraMap R _ b * imaginaryUnit R := by
  let hm : (X ^ 2 + 1 : R[X]).Monic := by
    simpa using monic_X_pow_add_C (1 : R) (by decide : 2 ≠ 0)
  let pb := AdjoinRoot.powerBasis' hm
  have hd : pb.dim = 2 := by simp [pb]
  let B := pb.basis.reindex (finCongr hd)
  have h := B.sum_repr z
  refine ⟨B.repr z 0, B.repr z 1, ?_⟩
  simpa [B, Fin.sum_univ_two, pb.basis_eq_pow,
    Algebra.smul_def, pb, imaginaryUnit] using h.symm

/-- Squaring in real and imaginary coordinates. -/
theorem add_mul_imaginaryUnit_sq (u v : R) :
    (algebraMap R _ u + algebraMap R _ v * imaginaryUnit R) ^ 2 =
      algebraMap R _ (u ^ 2 - v ^ 2) + algebraMap R _ (2 * u * v) * imaginaryUnit R := by
  simp only [map_sub, map_pow, map_mul, map_ofNat]
  calc
    _ = algebraMap R _ u ^ 2 + 2 * algebraMap R _ u * algebraMap R _ v *
        imaginaryUnit R + algebraMap R _ v ^ 2 * imaginaryUnit R ^ 2 := by ring
    _ = _ := by rw [imaginaryUnit_sq]; ring

/-- The real and imaginary equations for a square root are always solvable. -/
theorem exists_sq_coordinates (a b : R) :
    ∃ u v : R, u ^ 2 - v ^ 2 = a ∧ 2 * u * v = b := by
  by_cases hb : b = 0
  · subst b
    rcases IsRealClosed.isSquare_or_isSquare_neg a with ⟨u, hu⟩ | ⟨v, hv⟩
    · exact ⟨u, 0, by nlinarith [hu], by ring⟩
    · exact ⟨0, v, by nlinarith [hv], by ring⟩
  · obtain ⟨r, hr, hr2⟩ := exists_pos_sq_eq (show 0 < a ^ 2 + b ^ 2 by
      nlinarith [sq_nonneg a, sq_pos_of_ne_zero hb])
    have har : |a| < r := (sq_lt_sq₀ (abs_nonneg a) hr.le).mp (by
      rw [sq_abs, hr2]
      nlinarith [sq_pos_of_ne_zero hb])
    have hra : 0 < (r + a) / 2 := by linarith [neg_abs_le a]
    obtain ⟨u, hu, hu2⟩ := exists_pos_sq_eq hra
    refine ⟨u, b / (2 * u), ?_, ?_⟩
    · have hu0 := ne_of_gt hu
      field_simp
      nlinarith [sq_nonneg (r + a)]
    · exact mul_div_cancel₀ b (mul_ne_zero (by norm_num) hu.ne')

/-- Every element of the imaginary extension has a square root. -/
theorem exists_sq_eq_imaginaryExtension (z : ImaginaryExtension R) :
    ∃ w : ImaginaryExtension R, w ^ 2 = z := by
  obtain ⟨a, b, rfl⟩ := exists_eq_add_mul_imaginaryUnit z
  obtain ⟨u, v, huv, huv'⟩ := exists_sq_coordinates a b
  exact ⟨algebraMap R _ u + algebraMap R _ v * imaginaryUnit R, by
    rw [add_mul_imaginaryUnit_sq, huv, huv']⟩

/-- A finite extension of odd degree of a real-closed field is trivial. -/
theorem finrank_eq_one_of_odd (E : Type*) [Field E] [Algebra R E]
    [FiniteDimensional R E] (hodd : Odd (Module.finrank R E)) :
    Module.finrank R E = 1 := by
  let pb := Field.powerBasisOfFiniteOfSeparable R E
  obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree
    (f := minpoly R pb.gen) (by simpa [pb.natDegree_minpoly, ← pb.finrank] using hodd)
  have hdvd : minpoly R pb.gen ∣ X - C x :=
    (irreducible_X_sub_C x).dvd_symm (minpoly.irreducible pb.isIntegral_gen)
      (dvd_iff_isRoot.mpr hx)
  have hle := natDegree_le_of_dvd hdvd (X_sub_C_ne_zero x)
  rw [natDegree_X_sub_C, pb.natDegree_minpoly, ← pb.finrank] at hle
  exact le_antisymm hle (Module.finrank_pos : 0 < Module.finrank R E)

/-- Every finite Galois extension has degree a power of two. -/
theorem finrank_eq_two_pow (E : Type*) [Field E] [Algebra R E]
    [FiniteDimensional R E] [IsGalois R E] :
    ∃ k : ℕ, Module.finrank R E = 2 ^ k := by
  obtain ⟨k, m, hm, hdeg⟩ := Nat.exists_eq_two_pow_mul_odd
    (ne_of_gt (Module.finrank_pos : 0 < Module.finrank R E))
  obtain ⟨K, hK⟩ := IsGalois.exists_intermediateField_finrank_pow_prime
    (K := R) (L := E) Nat.prime_two (show 2 ^ k ∣ Module.finrank R E by
      rw [hdeg]; exact dvd_mul_right _ _)
  have ht := Module.finrank_mul_finrank R K E
  rw [hK, hdeg] at ht
  have heq : Module.finrank R K = m := by
    nlinarith [pow_pos (by decide : 0 < (2 : ℕ)) k]
  have htriv : Module.finrank R K = 1 := finrank_eq_one_of_odd K (heq ▸ hm)
  refine ⟨k, ?_⟩
  rw [hdeg, ← heq, htriv, mul_one]

/-- A quadratic over the imaginary extension has a root. -/
theorem exists_isRoot_of_natDegree_eq_two (p : (ImaginaryExtension R)[X])
    (hp : p.natDegree = 2) : ∃ z, p.IsRoot z := by
  let : CharZero (ImaginaryExtension R) :=
    charZero_of_injective_algebraMap (algebraMap R (ImaginaryExtension R)).injective
  obtain ⟨s, hs⟩ := exists_sq_eq_imaginaryExtension (discrim (p.coeff 2) (p.coeff 1) (p.coeff 0))
  obtain ⟨z, hz⟩ := exists_quadratic_eq_zero
    (show p.coeff 2 ≠ 0 by
      have h := leadingCoeff_ne_zero.mpr (show p ≠ 0 by
        intro h; simp [h] at hp)
      simpa only [leadingCoeff, hp] using h) ⟨s, by simpa [pow_two] using hs.symm⟩
  refine ⟨z, ?_⟩
  rw [IsRoot, eval_eq_sum_range, hp]
  simpa [Finset.sum_range_succ, pow_two, mul_assoc, add_comm, add_left_comm, add_assoc] using hz

/-- The imaginary extension admits no extension of degree two. -/
theorem finrank_ne_two (E : Type*) [Field E] [Algebra (ImaginaryExtension R) E]
    [FiniteDimensional (ImaginaryExtension R) E] :
    Module.finrank (ImaginaryExtension R) E ≠ 2 := by
  let : CharZero (ImaginaryExtension R) :=
    charZero_of_injective_algebraMap (algebraMap R (ImaginaryExtension R)).injective
  intro h
  let pb := Field.powerBasisOfFiniteOfSeparable (ImaginaryExtension R) E
  obtain ⟨z, hz⟩ := exists_isRoot_of_natDegree_eq_two (minpoly (ImaginaryExtension R) pb.gen)
    (by rw [pb.natDegree_minpoly, ← pb.finrank, h])
  have hdvd := (irreducible_X_sub_C z).dvd_symm (minpoly.irreducible pb.isIntegral_gen)
    (dvd_iff_isRoot.mpr hz)
  have hle := natDegree_le_of_dvd hdvd (X_sub_C_ne_zero z)
  rw [natDegree_X_sub_C, pb.natDegree_minpoly, ← pb.finrank, h] at hle
  omega

/-- A finite Galois extension of the base field containing the imaginary
extension is already the imaginary extension. -/
theorem finrank_imaginaryExtension_eq_one (E : Type*) [Field E] [Algebra R E]
    [Algebra (ImaginaryExtension R) E] [IsScalarTower R (ImaginaryExtension R) E]
    [FiniteDimensional R E] [IsGalois R E] :
    Module.finrank (ImaginaryExtension R) E = 1 := by
  let : CharZero (ImaginaryExtension R) :=
    charZero_of_injective_algebraMap (algebraMap R (ImaginaryExtension R)).injective
  let : FiniteDimensional (ImaginaryExtension R) E :=
    FiniteDimensional.right R (ImaginaryExtension R) E
  let : IsGalois (ImaginaryExtension R) E :=
    IsGalois.tower_top_of_isGalois R (ImaginaryExtension R) E
  obtain ⟨n, hn⟩ := finrank_eq_two_pow (R := R) E
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show Module.finrank (ImaginaryExtension R) E ∣ 2 ^ n by
      rw [← hn]; exact Module.finrank_dvd_finrank_left R (ImaginaryExtension R) E)
  cases k with
  | zero => simpa using hk
  | succ k =>
    obtain ⟨K, hK⟩ := IsGalois.exists_intermediateField_finrank_pow_prime
      (K := ImaginaryExtension R) (L := E) Nat.prime_two
      (show 2 ^ k ∣ Module.finrank (ImaginaryExtension R) E by
        rw [hk, pow_succ]; exact dvd_mul_right _ _)
    have ht := Module.finrank_mul_finrank (ImaginaryExtension R) K E
    rw [hK, hk] at ht
    have ht' := ht.trans (pow_succ (2 : ℕ) k)
    have htwo : Module.finrank (ImaginaryExtension R) K = 2 := by
      nlinarith [pow_pos (by decide : 0 < (2 : ℕ)) k]
    exact False.elim (finrank_ne_two (R := R) K htwo)

/-- Artin–Schreier: adjoining a square root of minus one gives an algebraically
closed field. The descent uses Sylow intermediate fields. -/
instance isAlgClosed_imaginaryExtension : IsAlgClosed (ImaginaryExtension R) := by
  let hm : (X ^ 2 + 1 : R[X]).Monic := by
    simpa using monic_X_pow_add_C (1 : R) (by decide : 2 ≠ 0)
  let : FiniteDimensional R (ImaginaryExtension R) := hm.finite_adjoinRoot
  apply IsAlgClosed.of_finiteDimensional_imp_finrank_eq_one
  intro E _ _ _
  let : Algebra R E :=
    ((algebraMap (ImaginaryExtension R) E).comp (algebraMap R (ImaginaryExtension R))).toAlgebra
  let : IsScalarTower R (ImaginaryExtension R) E := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional R E := Module.Finite.trans (ImaginaryExtension R) E
  let N := IntermediateField.normalClosure R E (AlgebraicClosure E)
  let : Algebra E N := _root_.normalClosure.algebra R E (AlgebraicClosure E)
  let : IsScalarTower R E N := inferInstance
  let : Algebra (ImaginaryExtension R) N :=
    ((algebraMap E N).comp (algebraMap (ImaginaryExtension R) E)).toAlgebra
  let : IsScalarTower (ImaginaryExtension R) E N := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R (ImaginaryExtension R) N := IsScalarTower.of_algebraMap_eq' (by
    ext x
    simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra]
    rw [← IsScalarTower.algebraMap_apply R (ImaginaryExtension R) E]
    exact congrArg Subtype.val (IsScalarTower.algebraMap_apply R E N x))
  let : FiniteDimensional E N := FiniteDimensional.right R E N
  have hN : Module.finrank (ImaginaryExtension R) N = 1 :=
    finrank_imaginaryExtension_eq_one N
  have ht := Module.finrank_mul_finrank (ImaginaryExtension R) E N
  have hpos := Module.finrank_pos (R := E) (M := N)
  nlinarith [Module.finrank_pos (R := ImaginaryExtension R) (M := E)]

/-- Irreducible polynomials over a real-closed field have degree at most two. -/
theorem natDegree_le_two_of_irreducible {p : R[X]} (hp : Irreducible p) :
    p.natDegree ≤ 2 := by
  let hm : (X ^ 2 + 1 : R[X]).Monic := by
    simpa using monic_X_pow_add_C (1 : R) (by decide : 2 ≠ 0)
  let : FiniteDimensional R (ImaginaryExtension R) := hm.finite_adjoinRoot
  obtain ⟨z, hz⟩ : ∃ z : ImaginaryExtension R, aeval z p = 0 :=
    IsAlgClosed.exists_aeval_eq_zero _ p (degree_pos_of_irreducible hp).ne'
  have hdim : Module.finrank R (ImaginaryExtension R) = 2 := by
    simpa using (AdjoinRoot.powerBasis' hm).finrank
  rw [← hdim]
  suffices p.natDegree = (minpoly R z).natDegree from this ▸ minpoly.natDegree_le z
  rw [← minpoly.eq_of_irreducible hp hz, natDegree_mul hp.ne_zero (by simpa using hp.ne_zero),
    natDegree_C, add_zero]

omit [IsRealClosed R] in
/-- Evaluation of a polynomial of degree at most two. -/
theorem eval_eq_quadratic {p : R[X]} (hp : p.natDegree ≤ 2) (x : R) :
    p.eval x = p.coeff 2 * x ^ 2 + p.coeff 1 * x + p.coeff 0 := by
  rw [eval_eq_sum_range' (show p.natDegree < 3 by omega)]
  simp [Finset.sum_range_succ]
  ring

/-- The discriminant of an irreducible quadratic is strictly negative. -/
theorem discrim_neg_of_irreducible_quadratic {p : R[X]} (hp : Irreducible p)
    (hd : p.natDegree = 2) : discrim (p.coeff 2) (p.coeff 1) (p.coeff 0) < 0 := by
  have hcoeff : p.coeff 2 ≠ 0 := by
    simpa only [leadingCoeff, hd] using leadingCoeff_ne_zero.mpr hp.ne_zero
  by_contra! h
  obtain ⟨s, hs⟩ := IsRealClosed.nonneg_iff_isSquare.mp h
  obtain ⟨x, hx⟩ := exists_quadratic_eq_zero hcoeff ⟨s, hs⟩
  have hroot : p.IsRoot x := by
    rw [IsRoot, eval_eq_quadratic hd.le]
    simpa only [pow_two, mul_assoc] using hx
  have hlin := (irreducible_X_sub_C x).dvd_symm hp (dvd_iff_isRoot.mpr hroot)
  have hle := natDegree_le_of_dvd hlin (X_sub_C_ne_zero x)
  rw [hd, natDegree_X_sub_C] at hle
  omega

/-- An irreducible quadratic has the same nonzero sign everywhere. -/
theorem mul_eval_pos_of_irreducible_quadratic {p : R[X]} (hp : Irreducible p)
    (hd : p.natDegree = 2) (a b : R) : 0 < p.eval a * p.eval b := by
  have hdisc := discrim_neg_of_irreducible_quadratic hp hd
  have hpos (x : R) : 0 < p.coeff 2 * p.eval x := by
    rw [eval_eq_quadratic hd.le]
    dsimp [discrim] at hdisc
    nlinarith [sq_nonneg (2 * p.coeff 2 * x + p.coeff 1)]
  have h := mul_pos (hpos a) (hpos b)
  have heq : (p.coeff 2 * p.eval a) * (p.coeff 2 * p.eval b) =
      p.coeff 2 ^ 2 * (p.eval a * p.eval b) := by ring
  rw [heq] at h
  exact (mul_pos_iff.mp h).resolve_right (by rintro ⟨hn, _⟩; nlinarith [sq_nonneg (p.coeff 2)]) |>.2

/-- A sign change of an irreducible polynomial comes from a linear factor. -/
theorem exists_isRoot_between_of_irreducible {p : R[X]} (hp : Irreducible p)
    {a b : R} (hab : a < b) (h : p.eval a * p.eval b < 0) :
    ∃ c : R, a < c ∧ c < b ∧ p.eval c = 0 := by
  have hd := natDegree_le_two_of_irreducible hp
  have hdpos := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
  have hd1 : p.natDegree = 1 := by
    by_contra hne
    have hd2 : p.natDegree = 2 := by omega
    exact (mul_eval_pos_of_irreducible_quadratic hp hd2 a b).not_gt h
  obtain ⟨c, hc⟩ := exists_root_of_natDegree_eq_one hd1
  have hpform : p = C p.leadingCoeff * (X - C c) :=
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (monic_X_sub_C c)
      (dvd_iff_isRoot.mpr hc) (by simp [hd1])
  rw [hpform] at h
  simp only [eval_mul, eval_C, eval_sub, eval_X] at h
  have hcbetween : a < c ∧ c < b := by
    have hsq := sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hp.ne_zero)
    have heq : p.leadingCoeff * (a - c) * (p.leadingCoeff * (b - c)) =
        p.leadingCoeff ^ 2 * ((a - c) * (b - c)) := by ring
    rw [heq] at h
    have hn : (a - c) * (b - c) < 0 := (mul_neg_iff.mp h).resolve_right (by rintro ⟨hn, _⟩; nlinarith [hsq]) |>.2
    rcases mul_neg_iff.mp hn with hn | hn <;> constructor <;> linarith
  exact ⟨c, hcbetween.1, hcbetween.2, hc⟩

/-- Algebraic intermediate value theorem: a strict sign change has a root
strictly between the endpoints. -/
theorem exists_isRoot_of_mul_eval_lt_zero (p : R[X]) {a b : R} (hab : a < b)
    (h : p.eval a * p.eval b < 0) :
    ∃ c : R, a < c ∧ c < b ∧ p.eval c = 0 := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at h
  | unit p hp =>
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hp)] at h
    simp only [eval_C] at h
    nlinarith [sq_nonneg (p.coeff 0)]
  | mul q p _ hp ih =>
    have hprod : (p.eval a * p.eval b) * (q.eval a * q.eval b) < 0 := by
      simpa only [eval_mul, mul_mul_mul_comm] using h
    rcases mul_neg_iff.mp hprod with hh | hh
    · obtain ⟨c, hac, hcb, hc⟩ := ih hh.2
      exact ⟨c, hac, hcb, by simp [eval_mul, hc]⟩
    · obtain ⟨c, hac, hcb, hc⟩ := exists_isRoot_between_of_irreducible hp hab hh.1
      exact ⟨c, hac, hcb, by simp [eval_mul, hc]⟩

/-- The negative-to-positive form of algebraic IVT. -/
theorem exists_isRoot_between (p : R[X]) {a b : R} (hab : a < b)
    (ha : p.eval a < 0) (hb : 0 < p.eval b) :
    ∃ c : R, a < c ∧ c < b ∧ p.eval c = 0 :=
  exists_isRoot_of_mul_eval_lt_zero p hab (mul_neg_of_neg_of_pos ha hb)

/-- The positive-to-negative form of algebraic IVT. -/
theorem exists_isRoot_between_of_pos_neg (p : R[X]) {a b : R} (hab : a < b)
    (ha : 0 < p.eval a) (hb : p.eval b < 0) :
    ∃ c : R, a < c ∧ c < b ∧ p.eval c = 0 :=
  exists_isRoot_of_mul_eval_lt_zero p hab (mul_neg_of_pos_of_neg ha hb)

/-- Nonvanishing on an interval forces equal signs at its endpoints. -/
theorem mul_eval_pos_of_no_root_between (p : R[X]) {a b : R} (hab : a < b)
    (ha : p.eval a ≠ 0) (hb : p.eval b ≠ 0)
    (h : ∀ c, a < c → c < b → p.eval c ≠ 0) : 0 < p.eval a * p.eval b := by
  by_contra! hn
  have hlt := lt_of_le_of_ne hn (mul_ne_zero ha hb)
  obtain ⟨c, hac, hcb, hc⟩ := exists_isRoot_of_mul_eval_lt_zero p hab hlt
  exact h c hac hcb hc

/-- The sign is constant throughout an open interval containing no roots. -/
theorem sign_eval_eq_of_no_root_between (p : R[X]) {a b x y : R}
    (h : ∀ c, a < c → c < b → p.eval c ≠ 0)
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    SignType.sign (p.eval x) = SignType.sign (p.eval y) := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx (le_of_not_ge hxy)).symm
  rcases hxy.eq_or_lt with rfl | hxy
  · rfl
  have hprod := mul_eval_pos_of_no_root_between p hxy (h x hx.1 hx.2) (h y hy.1 hy.2)
    (fun c hxc hcy => h c (hx.1.trans hxc) (hcy.trans hy.2))
  rcases mul_pos_iff.mp hprod with hh | hh
  · rw [sign_pos hh.1, sign_pos hh.2]
  · rw [sign_neg hh.1, sign_neg hh.2]

/-- Algebraic Rolle's theorem, with no completeness or Archimedean assumption. -/
theorem exists_deriv_isRoot_between (p : R[X]) {a b : R} (hab : a < b)
    (ha : p.eval a = 0) (hb : p.eval b = 0) :
    ∃ c : R, a < c ∧ c < b ∧ p.derivative.eval c = 0 := by
  classical
  by_cases hp : p = 0
  · subst p
    exact ⟨(a + b) / 2, by linarith, by linarith, by simp⟩
  let S := p.roots.toFinset.filter (a < ·)
  have hSb : b ∈ S := by simp [S, mem_roots hp, IsRoot, hb, hab]
  let d := S.min' ⟨b, hSb⟩
  have hdS : d ∈ S := Finset.min'_mem S ⟨b, hSb⟩
  have had : a < d := (Finset.mem_filter.mp hdS).2
  have hdb : d ≤ b := Finset.min'_le S b hSb
  have hd : p.eval d = 0 := (mem_roots hp).mp
    (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hdS).1)
  have hgap (x : R) (hax : a < x) (hxd : x < d) : p.eval x ≠ 0 := by
    intro hx
    have hxS : x ∈ S := by simp [S, mem_roots hp, IsRoot, hx, hax]
    exact (Finset.min'_le S x hxS).not_gt hxd
  obtain ⟨q, hpq, hqa⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp a
  have hq0 : q ≠ 0 := by intro h; simp [h] at hpq; exact hp hpq
  have hqa' : q.eval a ≠ 0 := fun h => hqa (dvd_iff_isRoot.mpr h)
  have hqd : q.eval d = 0 := by
    rw [hpq, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hd
    exact (mul_eq_zero.mp hd).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr had.ne'))
  obtain ⟨g, hqg, hgd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq0 d
  have hga : g.eval a ≠ 0 := by
    intro h
    apply hqa'
    rw [hqg, eval_mul, h, mul_zero]
  have hgd' : g.eval d ≠ 0 := fun h => hgd (dvd_iff_isRoot.mpr h)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (ne_of_gt ((rootMultiplicity_pos hp).mpr ha))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (ne_of_gt ((rootMultiplicity_pos hq0).mpr hqd))
  have hpf : p = (X - C a) ^ (m + 1) * (X - C d) ^ (k + 1) * g := by
    rw [hpq, hqg, hm, hk, mul_assoc]
  have hgprod : 0 < g.eval a * g.eval d :=
    mul_eval_pos_of_no_root_between g had hga hgd' (by
      intro x hax hxd hx
      exact hgap x hax hxd (by simp [hpf, hx]))
  let H : R[X] := (C (m + 1 : R) * (X - C d) + C (k + 1 : R) * (X - C a)) * g +
    (X - C a) * (X - C d) * g.derivative
  have hderiv : p.derivative = (X - C a) ^ m * (X - C d) ^ k * H := by
    rw [hpf]
    simp only [derivative_mul, derivative_pow_succ, derivative_sub, derivative_X,
      derivative_C, sub_zero, mul_one]
    dsimp [H]
    simp only [pow_succ]
    ring
  have hHa : H.eval a = (m + 1 : R) * (a - d) * g.eval a := by simp [H]
  have hHd : H.eval d = (k + 1 : R) * (d - a) * g.eval d := by simp [H]
  have hHprod : H.eval a * H.eval d < 0 := by
    rw [hHa, hHd]
    have heq : (m + 1 : R) * (a - d) * g.eval a * ((k + 1 : R) * (d - a) * g.eval d) =
        -((m + 1 : R) * (k + 1 : R) * (d - a) ^ 2 * (g.eval a * g.eval d)) := by ring
    rw [heq]
    exact neg_neg_of_pos (by positivity)
  obtain ⟨c, hac, hcd, hc⟩ := exists_isRoot_of_mul_eval_lt_zero H had hHprod
  exact ⟨c, hac, hcd.trans_le hdb, by simp [hderiv, hc]⟩

/-- Algebraic mean value theorem in a form avoiding division. -/
theorem exists_deriv_eval_mul_sub_eq (p : R[X]) {a b : R} (hab : a < b) :
    ∃ c : R, a < c ∧ c < b ∧ (b - a) * p.derivative.eval c = p.eval b - p.eval a := by
  let q := C (b - a) * p - C (p.eval b - p.eval a) * X
  obtain ⟨c, hac, hcb, hc⟩ := exists_deriv_isRoot_between (q - C (q.eval a)) hab
    (by simp) (by dsimp [q]; simp only [eval_sub, eval_mul, eval_C, eval_X]; ring)
  refine ⟨c, hac, hcb, ?_⟩
  simpa [q, derivative_mul, sub_eq_zero] using hc

/-- A positive formal derivative implies strict increase between endpoints. -/
theorem eval_lt_eval_of_deriv_pos (p : R[X]) {a b : R} (hab : a < b)
    (h : ∀ c, a < c → c < b → 0 < p.derivative.eval c) : p.eval a < p.eval b := by
  obtain ⟨c, hac, hcb, hc⟩ := exists_deriv_eval_mul_sub_eq p hab
  have hpos := mul_pos (sub_pos.mpr hab) (h c hac hcb)
  rw [hc] at hpos
  exact sub_pos.mp hpos

/-- Positivity of the derivative on an open interval gives strict monotonicity. -/
theorem strictMono_of_deriv_pos_on_Ioo (p : R[X]) {a b : R}
    (h : ∀ c ∈ Set.Ioo a b, 0 < p.derivative.eval c) :
    StrictMonoOn (fun x => p.eval x) (Set.Ioo a b) := by
  intro x hx y hy hxy
  exact eval_lt_eval_of_deriv_pos p hxy
    (fun c hxc hcy => h c ⟨hx.1.trans hxc, hcy.trans hy.2⟩)

/-- Completing the square of an irreducible quadratic gives a strictly positive
monic quadratic times a nonzero scalar. -/
theorem eq_positive_quadratic_of_irreducible {p : R[X]} (hp : Irreducible p)
    (hd : p.natDegree = 2) :
    ∃ u v : R, v ≠ 0 ∧ p = C p.leadingCoeff * ((X - C u) ^ 2 + C (v ^ 2)) := by
  let A := p.coeff 2
  let B := p.coeff 1
  let D := p.coeff 0
  have hA : A ≠ 0 := by
    simpa only [A, leadingCoeff, hd] using leadingCoeff_ne_zero.mpr hp.ne_zero
  have hdisc : 0 < 4 * A * D - B ^ 2 := by
    have h := discrim_neg_of_irreducible_quadratic hp hd
    dsimp [discrim] at h
    dsimp [A, B, D]
    nlinarith
  obtain ⟨v, hv, hv2⟩ := exists_pos_sq_eq
    (div_pos hdisc (show 0 < 4 * A ^ 2 by positivity))
  let u := -B / (2 * A)
  have hlin : A * (-2 * u) = B := by dsimp [u]; field_simp
  have hconst : A * (u ^ 2 + v ^ 2) = D := by
    rw [hv2]
    dsimp [u]
    field_simp
    ring
  refine ⟨u, v, hv.ne', ?_⟩
  have hpform : p = C A * X ^ 2 + C B * X + C D := by
    rw [p.as_sum_range_C_mul_X_pow, hd]
    simp [Finset.sum_range_succ, A, B, D]
    ring
  conv_lhs => rw [hpform]
  have hlead : p.leadingCoeff = A := by simp [leadingCoeff, hd, A]
  rw [hlead]
  calc
    _ = C A * X ^ 2 + C (A * (-2 * u)) * X + C (A * (u ^ 2 + v ^ 2)) := by
      rw [hlin, hconst]
    _ = _ := by simp only [map_add, map_mul, map_pow, map_neg, map_ofNat]; ring

/-- The quadratic factors used in the real factorization are strictly positive. -/
theorem positive_quadratic_eval_pos (u v x : R) (hv : v ≠ 0) :
    0 < ((X - C u) ^ 2 + C (v ^ 2) : R[X]).eval x := by
  simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv)

/-- Every nonzero polynomial is a nonzero scalar times a product of linear
factors and strictly positive monic quadratic factors. Lists retain multiplicities. -/
theorem exists_linear_quadratic_factorization (p : R[X]) (hp : p ≠ 0) :
    ∃ (c : R) (L : List R) (Q : List (R × R)), c ≠ 0 ∧
      (∀ q ∈ Q, q.2 ≠ 0) ∧
      p = C c * (L.map (fun r => X - C r)).prod *
        (Q.map (fun q => (X - C q.1) ^ 2 + C (q.2 ^ 2))).prod := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hp rfl).elim
  | unit p hu =>
    have heq := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu)
    refine ⟨p.coeff 0, [], [], ?_, by simp, ?_⟩
    · intro h
      exact hp (by rw [heq, h, C_0])
    · simpa using heq
  | mul q p hq hpirr ih =>
    obtain ⟨c, L, Q, hc, hQ, hqform⟩ := ih hq
    have hlead := leadingCoeff_ne_zero.mpr hpirr.ne_zero
    have hd := natDegree_le_two_of_irreducible hpirr
    have hdpos := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hpirr)
    rcases (show p.natDegree = 1 ∨ p.natDegree = 2 by omega) with hd | hd
    · obtain ⟨r, hr⟩ := exists_root_of_natDegree_eq_one hd
      have hpform : p = C p.leadingCoeff * (X - C r) :=
        eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (monic_X_sub_C r)
          (dvd_iff_isRoot.mpr hr) (by simp [hd])
      refine ⟨p.leadingCoeff * c, r :: L, Q, mul_ne_zero hlead hc, hQ, ?_⟩
      conv_lhs => rw [hpform, hqform]
      simp only [List.map_cons, List.prod_cons, map_mul]
      ring
    · obtain ⟨u, v, hv, hpform⟩ := eq_positive_quadratic_of_irreducible hpirr hd
      refine ⟨p.leadingCoeff * c, L, (u, v) :: Q, mul_ne_zero hlead hc, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hv
        · exact hQ z hz
      · conv_lhs => rw [hpform, hqform]
        simp only [List.map_cons, List.prod_cons, map_mul]
        ring

end TensorRankCore.RealClosed
