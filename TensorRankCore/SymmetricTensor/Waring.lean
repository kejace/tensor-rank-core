module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Shared definitions and monomial-coefficient lemmas for Waring decompositions

This module establishes:
- the weighted and unweighted Waring decomposition definitions and their equivalence over
  algebraically closed fields (in particular `ℂ`);
- the exact monomial-coefficient formula for `MvPolynomial.esymm (Fin n) K d`;
- the multinomial coefficient identity
  `(∏ i, (γ i)!) * coeff γ ((∑ i, C (a i) * X i) ^ d) = d! * ∏ i, a i ^ (γ i)`
  proved by induction on `d` over any commutative semiring.
-/

@[expose] public section

namespace TensorRankCore

open Finset MvPolynomial

/-- A linear form `∑ i : Fin n, C (a i) * X i` over a commutative semiring `K`. -/
noncomputable def linearForm {K : Type*} [CommSemiring K] {n : ℕ} (a : Fin n → K) :
    MvPolynomial (Fin n) K :=
  ∑ i : Fin n, C (a i) * X i

/-- Weighted Waring decomposition of degree `d` and length `r` over a commutative ring `K`. -/
def HasWaringDecomp {K : Type*} [CommRing K] {n : ℕ} (d r : ℕ)
    (F : MvPolynomial (Fin n) K) : Prop :=
  ∃ (w : Fin r → K) (a : Fin r → Fin n → K),
    F = ∑ j : Fin r, C (w j) * (∑ i : Fin n, C (a j i) * X i) ^ d

/-- Exact weighted Waring rank of `F` in degree `d` equals `r`. -/
def ExactWaringRank {K : Type*} [CommRing K] {n : ℕ} (d r : ℕ)
    (F : MvPolynomial (Fin n) K) : Prop :=
  HasWaringDecomp d r F ∧ ∀ r' < r, ¬ HasWaringDecomp d r' F

/-- Unweighted Waring decomposition of degree `d` and length `r` over a commutative ring `K`. -/
def HasUnweightedWaringDecomp {K : Type*} [CommRing K] {n : ℕ} (d r : ℕ)
    (F : MvPolynomial (Fin n) K) : Prop :=
  ∃ (a : Fin r → Fin n → K),
    F = ∑ j : Fin r, (∑ i : Fin n, C (a j i) * X i) ^ d

/-- Exact unweighted Waring rank of `F` in degree `d` equals `r`. -/
def ExactUnweightedWaringRank {K : Type*} [CommRing K] {n : ℕ} (d r : ℕ)
    (F : MvPolynomial (Fin n) K) : Prop :=
  HasUnweightedWaringDecomp d r F ∧ ∀ r' < r, ¬ HasUnweightedWaringDecomp d r' F

/-- Every unweighted Waring decomposition is a weighted Waring decomposition (with unit weights). -/
lemma HasUnweightedWaringDecomp.toWeighted {K : Type*} [CommRing K] {n d r : ℕ}
    {F : MvPolynomial (Fin n) K} (h : HasUnweightedWaringDecomp d r F) :
    HasWaringDecomp d r F := by
  rcases h with ⟨a, hF⟩
  refine ⟨fun _ => 1, a, ?_⟩
  simpa using hF

/-- Over an algebraically closed field, weighted and unweighted Waring decompositions coincide
for every positive degree `d ≥ 1`. -/
lemma hasWaringDecomp_iff_hasUnweightedWaringDecomp {K : Type*} [Field K] [IsAlgClosed K]
    {n d r : ℕ} (hd : 0 < d) {F : MvPolynomial (Fin n) K} :
    HasWaringDecomp d r F ↔ HasUnweightedWaringDecomp d r F := by
  refine ⟨?_, HasUnweightedWaringDecomp.toWeighted⟩
  rintro ⟨w, a, hF⟩
  have hroot : ∀ j : Fin r, ∃ u : K, u ^ d = w j := fun j =>
    IsAlgClosed.exists_pow_nat_eq (w j) hd
  choose u hu using hroot
  refine ⟨fun j i => u j * a j i, ?_⟩
  rw [hF]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlin :
      (∑ i : Fin n, C (u j * a j i) * X i) =
        C (u j) * (∑ i : Fin n, C (a j i) * X i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, mul_assoc]
  rw [hlin, mul_pow, ← map_pow, hu j]

/-- Exact weighted and unweighted Waring ranks coincide over an algebraically closed field
for every positive degree `d ≥ 1`. -/
lemma exactWaringRank_iff_exactUnweightedWaringRank {K : Type*} [Field K] [IsAlgClosed K]
    {n d r : ℕ} (hd : 0 < d) {F : MvPolynomial (Fin n) K} :
    ExactWaringRank d r F ↔ ExactUnweightedWaringRank d r F := by
  simp only [ExactWaringRank, ExactUnweightedWaringRank,
    hasWaringDecomp_iff_hasUnweightedWaringDecomp hd]

/-! ### Coefficient extraction for linear powers -/

/-- `coeff (X j * p) γ` vanishes when `γ j = 0`, and shifts `γ` by `single j 1` otherwise. -/
lemma coeff_X_mul_eq {K : Type*} [CommSemiring K] {n : ℕ} (j : Fin n)
    (p : MvPolynomial (Fin n) K) (γ : Fin n →₀ ℕ) :
    (X j * p).coeff γ =
      if 0 < γ j then p.coeff (γ - Finsupp.single j 1) else 0 := by
  classical
  rw [coeff_X_mul']
  by_cases h : 0 < γ j
  · have hmem : j ∈ γ.support := Finsupp.mem_support_iff.2 h.ne'
    simp [hmem, h]
  · have hmem : j ∉ γ.support := by
      rw [Finsupp.mem_support_iff]
      omega
    simp [hmem, h]

/-- If `γ` does not have total degree `d`, then `((linearForm a) ^ d).coeff γ = 0`. -/
lemma coeff_linearForm_pow_eq_zero_of_sum_ne {K : Type*} [CommSemiring K] {n : ℕ}
    (a : Fin n → K) :
    ∀ (d : ℕ) (γ : Fin n →₀ ℕ), (∑ i : Fin n, γ i) ≠ d →
      ((linearForm a) ^ d).coeff γ = 0 := by
  intro d
  induction d with
  | zero =>
    intro γ hne
    rw [pow_zero, coeff_one]
    have hγ : γ ≠ 0 := by
      intro h0
      subst h0
      exact hne (by simp)
    simp [hγ]
  | succ d ih =>
    intro γ hne
    rw [pow_succ']
    have hlhs : linearForm a * linearForm a ^ d =
        ∑ j : Fin n, C (a j) * X j * linearForm a ^ d := by
      rw [linearForm, Finset.sum_mul]
    rw [hlhs, coeff_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_mul_eq]
    split_ifs with hj
    · set γ' : Fin n →₀ ℕ := γ - Finsupp.single j 1
      have hγ'_apply : ∀ i : Fin n, γ' i = if i = j then γ j - 1 else γ i := by
        intro i
        by_cases hij : i = j
        · subst hij; simp [γ', Finsupp.tsub_apply]
        · simp [γ', Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij, hij]
      have hsum : (∑ i : Fin n, γ' i) ≠ d := by
        have hstep : (∑ i : Fin n, γ' i) + 1 = ∑ i : Fin n, γ i := by
          rw [← Finset.add_sum_erase Finset.univ (fun i => γ' i) (Finset.mem_univ j),
            ← Finset.add_sum_erase Finset.univ (fun i => γ i) (Finset.mem_univ j)]
          have hrest : ∑ i ∈ Finset.univ.erase j, γ' i = ∑ i ∈ Finset.univ.erase j, γ i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hij : i ≠ j := (Finset.mem_erase.1 hi).1
            simp [hγ'_apply, hij]
          rw [hrest, hγ'_apply]; simp only [↓reduceIte]; omega
        omega
      rw [ih γ' hsum, mul_zero]
    · simp

/-- Multinomial coefficient identity without division:
for any `γ : Fin n →₀ ℕ` with `∑ i, γ i = d`,
`(∏ i, (γ i)!) * ((linearForm a) ^ d).coeff γ = d! * ∏ i, a i ^ (γ i)`. -/
lemma factorial_mul_coeff_linearForm_pow {K : Type*} [CommSemiring K] {n : ℕ}
    (a : Fin n → K) :
    ∀ (d : ℕ) (γ : Fin n →₀ ℕ), (∑ i : Fin n, γ i) = d →
      (∏ i : Fin n, ((γ i).factorial : K)) * ((linearForm a) ^ d).coeff γ =
        (d.factorial : K) * ∏ i : Fin n, a i ^ γ i := by
  intro d
  induction d with
  | zero =>
    intro γ hsum
    have hγ : γ = 0 := by
      ext i
      have hi : γ i ≤ ∑ j : Fin n, γ j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [FunLike.coe_zero, Pi.zero_apply]
      omega
    subst hγ
    simp
  | succ d ih =>
    intro γ hsum
    rw [pow_succ']
    have hlhs : linearForm a * linearForm a ^ d =
        ∑ j : Fin n, C (a j) * X j * linearForm a ^ d := by
      rw [linearForm, Finset.sum_mul]
    rw [hlhs, coeff_sum, Finset.mul_sum]
    have hterm : ∀ j : Fin n,
        (∏ i : Fin n, ((γ i).factorial : K)) *
          (C (a j) * X j * (linearForm a) ^ d).coeff γ =
        (γ j : K) * (d.factorial : K) * ∏ i : Fin n, a i ^ γ i := by
      intro j
      rw [mul_assoc, coeff_C_mul, coeff_X_mul_eq]
      by_cases hj : 0 < γ j
      · simp only [hj, ↓reduceIte]
        set γ' : Fin n →₀ ℕ := γ - Finsupp.single j 1
        have hγ'_apply : ∀ i : Fin n, γ' i = if i = j then γ j - 1 else γ i := by
          intro i
          by_cases hij : i = j
          · subst hij; simp [γ', Finsupp.tsub_apply]
          · simp [γ', Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij, hij]
        have hsum' : (∑ i : Fin n, γ' i) = d := by
          have hstep : (∑ i : Fin n, γ' i) + 1 = ∑ i : Fin n, γ i := by
            rw [← Finset.add_sum_erase Finset.univ (fun i => γ' i) (Finset.mem_univ j),
              ← Finset.add_sum_erase Finset.univ (fun i => γ i) (Finset.mem_univ j)]
            have hrest : ∑ i ∈ Finset.univ.erase j, γ' i = ∑ i ∈ Finset.univ.erase j, γ i := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hij : i ≠ j := (Finset.mem_erase.1 hi).1
              simp [hγ'_apply, hij]
            rw [hrest, hγ'_apply]; simp only [↓reduceIte]; omega
          omega
        have hfac :
            (∏ i : Fin n, ((γ i).factorial : K)) =
              (γ j : K) * ∏ i : Fin n, ((γ' i).factorial : K) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun i => ((γ i).factorial : K)) (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ (fun i => ((γ' i).factorial : K)) (Finset.mem_univ j)]
          have hrest :
              ∏ i ∈ Finset.univ.erase j, ((γ i).factorial : K) =
                ∏ i ∈ Finset.univ.erase j, ((γ' i).factorial : K) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hij : i ≠ j := (Finset.mem_erase.1 hi).1
            simp [hγ'_apply, hij]
          rw [hrest, hγ'_apply]; simp only [↓reduceIte]; rw [← mul_assoc]
          congr 1
          have hgj : γ j = (γ j - 1) + 1 := (Nat.sub_add_cancel hj).symm
          conv_lhs => rw [hgj]
          rw [Nat.factorial_succ, Nat.cast_mul, ← hgj]
        have hpow :
            a j * ∏ i : Fin n, a i ^ γ' i = ∏ i : Fin n, a i ^ γ i := by
          rw [← Finset.mul_prod_erase Finset.univ (fun i => a i ^ γ' i) (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ (fun i => a i ^ γ i) (Finset.mem_univ j)]
          have hrest :
              ∏ i ∈ Finset.univ.erase j, a i ^ γ' i =
                ∏ i ∈ Finset.univ.erase j, a i ^ γ i := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hij : i ≠ j := (Finset.mem_erase.1 hi).1
            simp [hγ'_apply, hij]
          rw [hrest, hγ'_apply]; simp only [↓reduceIte]; rw [← mul_assoc]
          congr 1
          have hgj : γ j = (γ j - 1) + 1 := (Nat.sub_add_cancel hj).symm
          conv_rhs => rw [hgj, pow_succ']
        have hih := ih γ' hsum'
        calc
          (∏ i : Fin n, ((γ i).factorial : K)) *
              (a j * (linearForm a ^ d).coeff γ')
              = (γ j : K) * a j *
                  ((∏ i : Fin n, ((γ' i).factorial : K)) *
                    (linearForm a ^ d).coeff γ') := by
                rw [hfac]; ring
          _ = (γ j : K) * a j * ((d.factorial : K) * ∏ i : Fin n, a i ^ γ' i) := by
                rw [hih]
          _ = (γ j : K) * (d.factorial : K) * (a j * ∏ i : Fin n, a i ^ γ' i) := by ring
          _ = (γ j : K) * (d.factorial : K) * ∏ i : Fin n, a i ^ γ i := by rw [hpow]
      · have h0 : γ j = 0 := Nat.eq_zero_of_not_pos hj
        simp [h0]
    simp_rw [hterm, ← Finset.sum_mul]
    have hsumK : (∑ j : Fin n, (γ j : K)) = ((d + 1 : ℕ) : K) := by
      rw [← Nat.cast_sum, hsum]
    rw [hsumK, Nat.factorial_succ, Nat.cast_mul]

/-! ### Coefficient extraction for `MvPolynomial.esymm` -/

/-- The indicator Finsupp of a `Finset (Fin n)`. -/
noncomputable def indicatorFinsupp {n : ℕ} (t : Finset (Fin n)) : Fin n →₀ ℕ :=
  ∑ i ∈ t, Finsupp.single i 1

lemma indicatorFinsupp_apply {n : ℕ} (t : Finset (Fin n)) (i : Fin n) :
    indicatorFinsupp t i = if i ∈ t then 1 else 0 := by
  classical
  have hmap : (indicatorFinsupp t) i = ∑ j ∈ t, (Finsupp.single j (1 : ℕ)) i :=
    map_sum (FunLike.evalAddMonoidHom (Fin n →₀ ℕ) i) (fun j => Finsupp.single j (1 : ℕ)) t
  rw [hmap]
  simp [Finsupp.single_apply]

lemma indicatorFinsupp_eq_iff {n : ℕ} (t : Finset (Fin n)) (γ : Fin n →₀ ℕ) :
    indicatorFinsupp t = γ ↔ (∀ i : Fin n, γ i ≤ 1) ∧ t = γ.support := by
  classical
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · rw [← h, indicatorFinsupp_apply]
      split_ifs <;> omega
    · ext i
      rw [Finsupp.mem_support_iff, ← h, indicatorFinsupp_apply]
      split_ifs with hi <;> simp [hi]
  · rintro ⟨hle, rfl⟩
    ext i
    rw [indicatorFinsupp_apply]
    have hi := hle i
    by_cases h0 : γ i = 0
    · simp [Finsupp.mem_support_iff, h0]
    · have hmem : i ∈ γ.support := Finsupp.mem_support_iff.2 h0
      simp only [hmem, ↓reduceIte]
      omega

/-- Exact coefficient formula for `MvPolynomial.esymm (Fin n) K d`. -/
lemma coeff_esymm_eq {K : Type*} [CommSemiring K] {n d : ℕ} (γ : Fin n →₀ ℕ) :
    (esymm (Fin n) K d).coeff γ =
      if (∑ i : Fin n, γ i) = d ∧ (∀ i : Fin n, γ i ≤ 1) then 1 else 0 := by
  classical
  rw [esymm_eq_sum_monomial, coeff_sum]
  have hterm : ∀ t : Finset (Fin n),
      (monomial (∑ i ∈ t, Finsupp.single i 1) (1 : K)).coeff γ =
        if indicatorFinsupp t = γ then 1 else 0 := fun t => by
    rw [coeff_monomial]; simp only [indicatorFinsupp, eq_comm]
  simp_rw [hterm]
  by_cases h : (∑ i : Fin n, γ i) = d ∧ (∀ i : Fin n, γ i ≤ 1)
  · simp only [h]
    have hcard : γ.support.card = d := by
      have hsum_eq : (∑ i : Fin n, γ i) = γ.support.card := by
        rw [← Finset.sum_subset (Finset.subset_univ γ.support)]
        · rw [Finset.card_eq_sum_ones]
          refine Finset.sum_congr rfl fun i hi => ?_
          have h1 := h.2 i
          have h0 : γ i ≠ 0 := Finsupp.mem_support_iff.1 hi
          omega
        · intro i _ hi
          exact Finsupp.notMem_support_iff.1 hi
      omega
    have hmem : γ.support ∈ powersetCard d (Finset.univ : Finset (Fin n)) :=
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩
    rw [Finset.sum_eq_single γ.support]
    · simp [(indicatorFinsupp_eq_iff _ _).2 ⟨h.2, rfl⟩]
    · intro t _ ht
      have hne : indicatorFinsupp t ≠ γ := fun heq => ht ((indicatorFinsupp_eq_iff t γ).1 heq).2
      simp [hne]
    · intro habs
      exact False.elim (habs hmem)
  · simp only [h]
    refine Finset.sum_eq_zero fun t ht => ?_
    have hne : indicatorFinsupp t ≠ γ := by
      intro heq
      have ⟨hle, hsupp⟩ := (indicatorFinsupp_eq_iff t γ).1 heq
      have hcard : t.card = d := (Finset.mem_powersetCard.1 ht).2
      have hsum : (∑ i : Fin n, γ i) = d := by
        rw [← hcard, hsupp, Finset.card_eq_sum_ones]
        rw [← Finset.sum_subset (Finset.subset_univ γ.support)]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have h1 := hle i
          have h0 : γ i ≠ 0 := Finsupp.mem_support_iff.1 hi
          omega
        · intro i _ hi
          exact Finsupp.notMem_support_iff.1 hi
      exact h ⟨hsum, hle⟩
    simp [hne]

/-- For `d ≤ n`, `esymm (Fin n) K d` is nonzero over any nontrivial commutative semiring. -/
lemma esymm_ne_zero {K : Type*} [CommSemiring K] [Nontrivial K] {n d : ℕ} (hd : d ≤ n) :
    esymm (Fin n) K d ≠ 0 := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < d)
  have hs_card : s.card = d := by
    have hbij : s.card = (Finset.range d).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro m hm
        have hmd : m < d := Finset.mem_range.1 hm
        refine ⟨⟨m, lt_of_lt_of_le hmd hd⟩, ?_, rfl⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmd⟩
    simpa using hbij
  intro h0
  have hcoeff := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff (indicatorFinsupp s)) h0
  rw [show (0 : MvPolynomial (Fin n) K).coeff (indicatorFinsupp s) = 0 from rfl,
    coeff_esymm_eq] at hcoeff
  have hle : ∀ i : Fin n, indicatorFinsupp s i ≤ 1 := fun i => by
    rw [indicatorFinsupp_apply]; split_ifs <;> omega
  have hsum : (∑ i : Fin n, indicatorFinsupp s i) = d := by
    simp_rw [indicatorFinsupp_apply]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simpa using hs_card
  simp only [hsum, hle, implies_true, and_self, ↓reduceIte] at hcoeff
  exact one_ne_zero hcoeff

end TensorRankCore
