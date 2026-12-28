module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Algebra.Order.Ring.Cone
public import Mathlib.Algebra.Order.Ring.Ordering.Basic
public import Mathlib.Topology.Algebra.Order.Polynomial
public import Mathlib.Basic.Sign.Basic

/-!
# The canonical ordering of a real-closed field

The positive cone is the subsemiring of sums of squares. Real closedness makes this
cone spanning, and semireality makes it pointed. We keep the resulting ordering an
explicit definition rather than a global instance, so it can coexist with an order
already supplied by a caller.
Finite families have simultaneous, degree-sensitive sign vectors on both infinite tails.

The algebraic intermediate value and Rolle theorems are not yet established here.
-/

@[expose] public section

namespace TensorRankCore.RealClosed

variable (R : Type*) [Field R] [IsRealClosed R]

/-- The sums of squares form a proper preordering. -/
theorem sumSq_isPreordering : (Subsemiring.sumSq R).IsPreordering where
  mem_of_isSquare hx := by simpa using hx.isSumSq
  neg_one_notMem := by simpa using IsSemireal.not_isSumSq_neg_one R

/-- Every element or its negative lies in the positive cone. -/
theorem sumSq_isSpanning : (Subsemiring.sumSq R).IsSpanning := by
  intro x
  rcases IsRealClosed.isSquare_or_isSquare_neg x with hx | hx
  · exact Or.inl (by simpa using hx.isSumSq)
  · exact Or.inr (by simpa using hx.isSumSq)

/-- The canonical order, with sums of squares as its nonnegative cone. -/
@[instance_reducible] noncomputable def linearOrder : LinearOrder R := by
  classical
  exact LinearOrder.ofAddSubmonoid (sumSq_isPreordering R).isPointed (sumSq_isSpanning R)

/-- The canonical order is compatible with the field operations. -/
theorem isStrictOrderedRing : letI := linearOrder R; IsStrictOrderedRing R := by
  let := linearOrder R
  let : IsOrderedRing R := IsOrderedRing.ofSubsemiring (sumSq_isPreordering R).isPointed
  infer_instance

attribute [local instance] linearOrder isStrictOrderedRing

variable {R}

/-- The canonical comparison has a purely algebraic characterization. -/
theorem le_iff_isSquare_sub (a b : R) : a ≤ b ↔ IsSquare (b - a) := by
  rw [← sub_nonneg, IsRealClosed.nonneg_iff_isSquare]

/-- Strict comparison is a nonzero square difference. -/
theorem lt_iff_isSquare_sub_and_ne (a b : R) :
    a < b ↔ IsSquare (b - a) ∧ a ≠ b := by
  rw [lt_iff_le_and_ne, le_iff_isSquare_sub]

/-- Integer signs are unchanged by the embedding into the canonical order. -/
theorem intCast_lt_zero_iff (z : ℤ) : (z : R) < 0 ↔ z < 0 := by
  exact Int.cast_lt_zero

/-- Integer nonnegativity is unchanged by the embedding. -/
theorem intCast_nonneg_iff (z : ℤ) : 0 ≤ (z : R) ↔ 0 ≤ z := by
  exact Int.cast_nonneg_iff

/-- Positive elements have a positive square root. -/
theorem exists_pos_sq_eq {a : R} (ha : 0 < a) : ∃ b : R, 0 < b ∧ b ^ 2 = a := by
  obtain ⟨b, hb⟩ := (IsRealClosed.nonneg_iff_isSquare.mp ha.le)
  have hb0 : b ≠ 0 := by
    intro h
    simp [h] at hb
    exact ha.ne' hb
  refine ⟨|b|, abs_pos.mpr hb0, ?_⟩
  simpa [sq_abs, pow_two] using hb.symm

open Filter Polynomial SignType
open scoped Topology

private theorem sign_eq_of_div_pos_aux {a b : R} (h : 0 < a / b) : sign a = sign b := by
  rcases div_pos_iff.mp h with h | h
  · rw [sign_pos h.1, sign_pos h.2]
  · rw [sign_neg h.1, sign_neg h.2]

/-- At positive infinity, polynomial signs equal the sign of the leading coefficient. -/
theorem eventually_sign_eval_atTop (p : R[X]) :
    ∀ᶠ x in atTop, sign (p.eval x) = sign p.leadingCoeff := by
  let := Preorder.topology R
  have : OrderTopology R := ⟨rfl⟩
  by_cases hp : p = 0
  · subst p
    simp
  have h := (p.tendsTo_atTop_div_nhds_one hp).eventually
    (eventually_gt_nhds (show (0 : R) < 1 from zero_lt_one))
  filter_upwards [h, eventually_gt_atTop (0 : R)] with x hx hx0
  calc
    sign (p.eval x) = sign (p.leadingCoeff * x ^ p.natDegree) :=
      sign_eq_of_div_pos_aux hx
    _ = sign p.leadingCoeff := by rw [sign_mul, sign_pos (pow_pos hx0 _), mul_one]

/-- At negative infinity, degree parity gives the extra sign factor. -/
theorem eventually_sign_eval_atBot (p : R[X]) :
    ∀ᶠ x in atBot, sign (p.eval x) = sign p.leadingCoeff * (-1) ^ p.natDegree := by
  let := Preorder.topology R
  have : OrderTopology R := ⟨rfl⟩
  by_cases hp : p = 0
  · subst p
    simp
  have h := (p.tendsTo_atBot_div_nhds_one hp).eventually
    (eventually_gt_nhds (show (0 : R) < 1 from zero_lt_one))
  filter_upwards [h, eventually_lt_atBot (0 : R)] with x hx hx0
  calc
    sign (p.eval x) = sign (p.leadingCoeff * x ^ p.natDegree) :=
      sign_eq_of_div_pos_aux hx
    _ = sign p.leadingCoeff * (-1) ^ p.natDegree := by
      rw [sign_mul, sign_pow, sign_neg hx0]

/-- An explicit threshold formulation of the sign at positive infinity. -/
theorem exists_sign_eval_eq_atTop (p : R[X]) :
    ∃ b : R, ∀ x, b ≤ x → sign (p.eval x) = sign p.leadingCoeff :=
  eventually_atTop.mp (eventually_sign_eval_atTop p)

/-- An explicit threshold formulation of the sign at negative infinity. -/
theorem exists_sign_eval_eq_atBot (p : R[X]) :
    ∃ b : R, ∀ x, x ≤ b → sign (p.eval x) = sign p.leadingCoeff * (-1) ^ p.natDegree :=
  eventually_atBot.mp (eventually_sign_eval_atBot p)

/-- A finite family has a simultaneous sign vector at positive infinity. -/
theorem eventually_sign_eval_list_atTop (P : List R[X]) :
    ∀ᶠ x in atTop, ∀ p ∈ P, sign (p.eval x) = sign p.leadingCoeff := by
  induction P with
  | nil => simp
  | cons p P ih =>
    filter_upwards [eventually_sign_eval_atTop p, ih] with x hx hP
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hx
    · exact hP q hq

/-- A finite family has a simultaneous sign vector at negative infinity. -/
theorem eventually_sign_eval_list_atBot (P : List R[X]) :
    ∀ᶠ x in atBot, ∀ p ∈ P,
      sign (p.eval x) = sign p.leadingCoeff * (-1) ^ p.natDegree := by
  induction P with
  | nil => simp
  | cons p P ih =>
    filter_upwards [eventually_sign_eval_atBot p, ih] with x hx hP
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hx
    · exact hP q hq

/-- There is a common right threshold for a finite polynomial family. -/
theorem exists_sign_eval_list_eq_atTop (P : List R[X]) :
    ∃ b : R, ∀ x, b ≤ x → ∀ p ∈ P, sign (p.eval x) = sign p.leadingCoeff :=
  eventually_atTop.mp (eventually_sign_eval_list_atTop P)

/-- There is a common left threshold for a finite polynomial family. -/
theorem exists_sign_eval_list_eq_atBot (P : List R[X]) :
    ∃ b : R, ∀ x, x ≤ b → ∀ p ∈ P,
      sign (p.eval x) = sign p.leadingCoeff * (-1) ^ p.natDegree :=
  eventually_atBot.mp (eventually_sign_eval_list_atBot P)

/-- The canonical order agrees with any compatible field order. -/
theorem canonical_le_iff [o : LinearOrder R] [IsStrictOrderedRing R] (a b : R) :
    (linearOrder R).le a b ↔ a ≤ b :=
  (le_iff_isSquare_sub a b).trans
    (IsRealClosed.nonneg_iff_isSquare.symm.trans sub_nonneg)

/-- A single positive threshold controls the sign vectors on both infinite tails. -/
theorem exists_pos_sign_eval_list_eq_tails (P : List R[X]) :
    ∃ b : R, 0 < b ∧
      (∀ x, b ≤ x → ∀ p ∈ P, sign (p.eval x) = sign p.leadingCoeff) ∧
      (∀ x, x ≤ -b → ∀ p ∈ P,
        sign (p.eval x) = sign p.leadingCoeff * (-1) ^ p.natDegree) := by
  obtain ⟨a, ha⟩ := exists_sign_eval_list_eq_atTop P
  obtain ⟨c, hc⟩ := exists_sign_eval_list_eq_atBot P
  let b := max (max a (-c)) 1
  have hab : a ≤ b := le_trans (le_max_left a (-c)) (le_max_left _ _)
  have hcb : -c ≤ b := le_trans (le_max_right a (-c)) (le_max_left _ _)
  refine ⟨b, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_, ?_⟩
  · intro x hx
    exact ha x (hab.trans hx)
  · intro x hx
    apply hc x
    exact hx.trans (by simpa using neg_le_neg hcb)

/-- A nonzero polynomial is nonzero on a sufficiently far right tail. -/
theorem eventually_eval_ne_zero_atTop (p : R[X]) (hp : p ≠ 0) :
    ∀ᶠ x in atTop, p.eval x ≠ 0 := by
  filter_upwards [eventually_sign_eval_atTop p] with x hx
  intro h
  have hz : sign p.leadingCoeff = 0 := by simpa [h] using hx.symm
  exact hp (leadingCoeff_eq_zero.mp (sign_eq_zero_iff.mp hz))

end TensorRankCore.RealClosed
