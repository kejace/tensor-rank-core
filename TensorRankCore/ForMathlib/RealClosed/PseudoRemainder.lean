module

public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-!
# Pseudo-division with a square multiplier

Each cancellation multiplies by the square of the divisor's leading coefficient.
Unused steps are padded with the same square multiplier. The resulting identity
is valid over every commutative ring, including under noninjective specialization.
-/

@[expose] public section

noncomputable section

namespace TensorRankCore.RealClosed

attribute [local instance] Classical.propDecidable

open Polynomial

variable {A : Type*} [CommRing A]

/-- One leading-term cancellation, with a square multiplier. -/
def pseudoStep (p q : A[X]) : A[X] :=
  C (q.leadingCoeff ^ 2) * p -
    (C (q.leadingCoeff * p.leadingCoeff) * X ^ (p.natDegree - q.natDegree)) * q

/-- Padded pseudo-remainder with a prescribed number of cancellation steps. -/
noncomputable def posPseudoRemAux : ℕ → A[X] → A[X] → A[X]
  | 0, p, _ => p
  | k + 1, p, q =>
    if q.natDegree ≤ p.natDegree ∧ p ≠ 0 then
      posPseudoRemAux k (pseudoStep p q) q
    else C (q.leadingCoeff ^ (2 * (k + 1))) * p

/-- The padded positive pseudo-remainder. No division of coefficients is used. -/
noncomputable def posPseudoRem (p q : A[X]) : A[X] :=
  posPseudoRemAux (p.natDegree + 1) p q

/-- Pseudo-division is a universal polynomial identity. -/
theorem posPseudoRemAux_identity (k : ℕ) (p q : A[X]) :
    ∃ u : A[X], C (q.leadingCoeff ^ (2 * k)) * p = u * q + posPseudoRemAux k p q := by
  induction k generalizing p with
  | zero => exact ⟨0, by simp [posPseudoRemAux]⟩
  | succ k ih =>
    classical
    rw [posPseudoRemAux]
    split
    · obtain ⟨u, hu⟩ := ih (pseudoStep p q)
      refine ⟨u + C (q.leadingCoeff ^ (2 * k)) *
        (C (q.leadingCoeff * p.leadingCoeff) * X ^ (p.natDegree - q.natDegree)), ?_⟩
      calc
        _ = C (q.leadingCoeff ^ (2 * k)) * pseudoStep p q +
            C (q.leadingCoeff ^ (2 * k)) *
              (C (q.leadingCoeff * p.leadingCoeff) * X ^ (p.natDegree - q.natDegree)) * q := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, map_mul]
          dsimp [pseudoStep]
          ring
        _ = _ := by rw [hu]; ring
    · exact ⟨0, by simp⟩

/-- The universal identity for the chosen fuel. -/
theorem posPseudoRem_identity (p q : A[X]) :
    ∃ (s : ℕ) (u : A[X]),
      C (q.leadingCoeff ^ (2 * s)) * p = u * q + posPseudoRem p q :=
  ⟨p.natDegree + 1, posPseudoRemAux_identity _ p q⟩

variable [IsDomain A]

/-- Cancellation strictly decreases degree in a domain. -/
theorem degree_pseudoStep_lt {p q : A[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hd : q.natDegree ≤ p.natDegree) :
    (pseudoStep p q).degree < (C (q.leadingCoeff ^ 2) * p).degree := by
  apply degree_sub_lt_left
  · rw [degree_mul, degree_C (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hq)), zero_add,
      degree_mul, degree_C_mul_X_pow _
        (mul_ne_zero (leadingCoeff_ne_zero.mpr hq) (leadingCoeff_ne_zero.mpr hp)),
      degree_eq_natDegree hp, degree_eq_natDegree hq, ← Nat.cast_add,
      Nat.sub_add_cancel hd]
  · exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hq))) hp
  · simp only [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
    ring

/-- The fuel bound permits both nonzero inputs and the zero polynomial. -/
theorem posPseudoRemAux_degree (k : ℕ) (p q : A[X]) (hq : 0 < q.natDegree)
    (hb : p = 0 ∨ p.natDegree < k + q.natDegree) :
    posPseudoRemAux k p q = 0 ∨ (posPseudoRemAux k p q).natDegree < q.natDegree := by
  induction k generalizing p with
  | zero => simpa [posPseudoRemAux] using hb
  | succ k ih =>
    rw [posPseudoRemAux]
    split
    · rename_i h
      apply ih
      by_cases hs : pseudoStep p q = 0
      · exact Or.inl hs
      · right
        have hq0 : q ≠ 0 := fun h => by simp [h] at hq
        have ht := degree_pseudoStep_lt h.2 hq0 h.1
        rw [degree_C_mul (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hq0))] at ht
        have hn := natDegree_lt_natDegree hs ht
        rcases hb with hp | hb
        · exact (h.2 hp).elim
        · omega
    · rename_i h
      by_cases hp : p = 0
      · simp [hp]
      · right
        have hd : p.natDegree < q.natDegree := lt_of_not_ge (fun hd => h ⟨hd, hp⟩)
        exact (natDegree_C_mul_le _ _).trans_lt hd

/-- The positive pseudo-remainder has smaller degree than a nonconstant divisor. -/
theorem natDegree_posPseudoRem_lt (p q : A[X]) (hq : 1 ≤ q.natDegree) :
    posPseudoRem p q = 0 ∨ (posPseudoRem p q).natDegree < q.natDegree :=
  posPseudoRemAux_degree _ p q hq (Or.inr (by omega))

end TensorRankCore.RealClosed
