module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring

/-!
# Invertibility of the Kneser disjointness matrix

For `2 * k ≤ n`, let `D_{n, k}` be the `Nat.choose n k × Nat.choose n k` binary matrix indexed by
`k`-subsets of `Fin n`, with entry `1` if the two subsets are disjoint and `0` otherwise.

We prove (`kneserDisjointMatrix_mulVec_eq_zero`) that `D_{n, k}` has trivial kernel over every
field `K` of characteristic zero:
1. Summing the rows `s ⊇ R` for any subset `R` with `#R ≤ k` isolates the disjointness indicator
   `1[Disjoint R t]` with positive binomial multiplicity `Nat.choose (n - k - #R) (k - #R)`.
2. Inclusion-exclusion `∑ R ⊆ t₀, (-1)^#R · 1[Disjoint R t] = 1[t₀ = t]` then forces `v t₀ = 0`
   for every `k`-subset `t₀`.
-/

@[expose] public section

namespace TensorRankCore

open Finset

/-- The finite type of `k`-element subsets of `Fin n`. -/
abbrev KSub (n k : ℕ) := { s : Finset (Fin n) // s.card = k }

/-- The cardinality of `KSub n k` is `Nat.choose n k`. -/
lemma card_kSub (n k : ℕ) : Fintype.card (KSub n k) = Nat.choose n k := by
  have h1 : Fintype.card (KSub n k) =
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext s
    simp [Finset.mem_powersetCard]
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The Kneser disjointness matrix `D_{n, k}` indexed by `k`-subsets of `Fin n`. -/
def kneserDisjointMatrix (K : Type*) [CommSemiring K] (n k : ℕ) :
    Matrix (KSub n k) (KSub n k) K :=
  fun s t => if Disjoint s.1 t.1 then 1 else 0

/-- For fixed `R` (`#R ≤ k`) and `t` (`#t = k`) with `Disjoint R t`, the number of `k`-subsets
`s` containing `R` and disjoint from `t` equals `Nat.choose (n - k - #R) (k - #R)`. -/
private lemma card_kSub_superset_disjoint {n k : ℕ} (R t : Finset (Fin n))
    (hR : R.card ≤ k) (ht : t.card = k) (hdisj : Disjoint R t) :
    (Finset.univ.filter (fun s : KSub n k => R ⊆ s.1 ∧ Disjoint s.1 t)).card =
      Nat.choose (n - k - R.card) (k - R.card) := by
  classical
  let comp : Finset (Fin n) := Finset.univ \ (R ∪ t)
  have hcomp_card : comp.card = n - k - R.card := by
    have hsub : R ∪ t ⊆ Finset.univ := Finset.subset_univ _
    have hcard_union : (R ∪ t).card = R.card + k := by
      rw [Finset.card_union_of_disjoint hdisj, ht]
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, hcard_union]
    omega
  rw [← hcomp_card, ← Finset.card_powersetCard]
  refine Finset.card_bij
    (fun (s : KSub n k) _ => s.1 \ R)
    ?_ ?_ ?_
  · intro s hs
    rcases (Finset.mem_filter.1 hs).2 with ⟨hRs, hst⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_sdiff.1 hx with ⟨hxs, hxR⟩
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ x, ?_⟩
      intro hxu
      rcases Finset.mem_union.1 hxu with h1 | h2
      · exact hxR h1
      · exact Finset.disjoint_left.1 hst hxs h2
    · rw [Finset.card_sdiff_of_subset hRs, s.2]
  · intro s₁ hs₁ s₂ hs₂ hEq
    have hRs₁ : R ⊆ s₁.1 := (Finset.mem_filter.1 hs₁).2.1
    have hRs₂ : R ⊆ s₂.1 := (Finset.mem_filter.1 hs₂).2.1
    apply Subtype.ext
    rw [← Finset.sdiff_union_of_subset hRs₁, ← Finset.sdiff_union_of_subset hRs₂, hEq]
  · intro u hu
    rcases Finset.mem_powersetCard.1 hu with ⟨hucomp, hucard⟩
    have huR : Disjoint u R := by
      rw [Finset.disjoint_left]
      intro x hxu hxR
      exact (Finset.mem_sdiff.1 (hucomp hxu)).2 (Finset.mem_union_left _ hxR)
    have hut : Disjoint u t := by
      rw [Finset.disjoint_left]
      intro x hxu hxt
      exact (Finset.mem_sdiff.1 (hucomp hxu)).2 (Finset.mem_union_right _ hxt)
    have hcard : (R ∪ u).card = k := by
      rw [Finset.card_union_of_disjoint huR.symm, hucard]
      omega
    refine ⟨⟨R ∪ u, hcard⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Finset.subset_union_left, Finset.disjoint_union_left.2 ⟨hdisj, hut⟩⟩
    · simp [Finset.union_sdiff_cancel_left huR.symm]

/-- Inclusion-exclusion identity over subsets of a finite set `A`:
`∑ R ∈ A.powerset, (-1 : K) ^ R.card = if A = ∅ then 1 else 0`. -/
private lemma sum_powerset_neg_one_pow_card {K : Type*} [CommRing K] {α : Type*} [DecidableEq α]
    (A : Finset α) :
    (∑ R ∈ A.powerset, (-1 : K) ^ R.card) = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hmap :
          (∑ R ∈ s.powerset.image (insert a), (-1 : K) ^ R.card) =
            - (∑ R ∈ s.powerset, (-1 : K) ^ R.card) := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun R hR => ?_
          have haR : a ∉ R := fun h => ha (Finset.mem_powerset.1 hR h)
          rw [Finset.card_insert_of_notMem haR, pow_succ]
          ring
        · intro R₁ hR₁ R₂ hR₂ hEq
          have ha₁ : a ∉ R₁ := fun h => ha (Finset.mem_powerset.1 hR₁ h)
          have ha₂ : a ∉ R₂ := fun h => ha (Finset.mem_powerset.1 hR₂ h)
          have := congrArg (fun t => t.erase a) hEq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [hmap, add_neg_cancel]
      simp [Finset.insert_ne_empty]
    · rw [Finset.disjoint_left]
      intro R hR hRimg
      rcases Finset.mem_image.1 hRimg with ⟨R', _, rfl⟩
      exact ha (Finset.mem_powerset.1 hR (Finset.mem_insert_self a R'))

/-- Lemma 2.1: For `2 * k ≤ n` over any field `K` of characteristic zero, the Kneser disjointness
matrix `D_{n, k}` has trivial kernel. -/
theorem kneserDisjointMatrix_mulVec_eq_zero {K : Type*} [Field K] [CharZero K]
    {n k : ℕ} (hn : 2 * k ≤ n) (v : KSub n k → K)
    (hv : (kneserDisjointMatrix K n k).mulVec v = 0) :
    v = 0 := by
  classical
  have hrow : ∀ s : KSub n k,
      ∑ t : KSub n k, (if Disjoint s.1 t.1 then (1 : K) else 0) * v t = 0 := fun s => by
    have hs := congrFun hv s
    simpa [Matrix.mulVec, dotProduct, kneserDisjointMatrix] using hs
  -- Step 1: For every subset R with #R ≤ k, ∑_{t : Disjoint R t} v t = 0.
  have hRsum : ∀ R : Finset (Fin n), R.card ≤ k →
      ∑ t : KSub n k, (if Disjoint R t.1 then (1 : K) else 0) * v t = 0 := by
    intro R hR
    have hdouble :
        (∑ s ∈ Finset.univ.filter (fun s : KSub n k => R ⊆ s.1),
          ∑ t : KSub n k, (if Disjoint s.1 t.1 then (1 : K) else 0) * v t) = 0 :=
      Finset.sum_eq_zero fun s _ => hrow s
    rw [Finset.sum_comm] at hdouble
    have hinner : ∀ t : KSub n k,
        (∑ s ∈ Finset.univ.filter (fun s : KSub n k => R ⊆ s.1),
          (if Disjoint s.1 t.1 then (1 : K) else 0) * v t) =
        ((Nat.choose (n - k - R.card) (k - R.card) : ℕ) : K) *
          ((if Disjoint R t.1 then (1 : K) else 0) * v t) := by
      intro t
      rw [← Finset.sum_mul]
      by_cases hdt : Disjoint R t.1
      · simp only [hdt, ↓reduceIte, one_mul]
        have hcount :
            (∑ s ∈ Finset.univ.filter (fun s : KSub n k => R ⊆ s.1),
              if Disjoint s.1 t.1 then (1 : K) else 0) =
            ((Finset.univ.filter (fun s : KSub n k => R ⊆ s.1 ∧ Disjoint s.1 t.1)).card : K) := by
          rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hcount, card_kSub_superset_disjoint R t.1 hR t.2 hdt]
      · simp only [hdt, ↓reduceIte, zero_mul, mul_zero]
        have hzero :
            (∑ s ∈ Finset.univ.filter (fun s : KSub n k => R ⊆ s.1),
              if Disjoint s.1 t.1 then (1 : K) else 0) = 0 := by
          refine Finset.sum_eq_zero fun s hs => ?_
          have hRs : R ⊆ s.1 := (Finset.mem_filter.1 hs).2
          have hnot : ¬ Disjoint s.1 t.1 := fun hst => hdt (Finset.disjoint_of_subset_left hRs hst)
          simp [hnot]
        rw [hzero, zero_mul]
    simp_rw [hinner, ← Finset.mul_sum] at hdouble
    have hpos : 0 < Nat.choose (n - k - R.card) (k - R.card) :=
      Nat.choose_pos (by omega)
    have hne : ((Nat.choose (n - k - R.card) (k - R.card) : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.2 hpos.ne'
    exact (mul_eq_zero.1 hdouble).resolve_left hne
  -- Step 2: Inclusion-exclusion over R ⊆ t₀ extracts v t₀ = 0.
  funext t₀
  have hie :
      (∑ R ∈ t₀.1.powerset, (-1 : K) ^ R.card *
        ∑ t : KSub n k, (if Disjoint R t.1 then (1 : K) else 0) * v t) = 0 := by
    refine Finset.sum_eq_zero fun R hR => ?_
    have hRle : R.card ≤ k := by
      have := Finset.card_le_card (Finset.mem_powerset.1 hR)
      omega
    rw [hRsum R hRle, mul_zero]
  simp_rw [Finset.mul_sum] at hie
  rw [Finset.sum_comm] at hie
  have hcollapse : ∀ t : KSub n k,
      (∑ R ∈ t₀.1.powerset, (-1 : K) ^ R.card *
        ((if Disjoint R t.1 then (1 : K) else 0) * v t)) =
      if t = t₀ then v t₀ else 0 := by
    intro t
    have hfilt :
        (∑ R ∈ t₀.1.powerset, (-1 : K) ^ R.card *
          ((if Disjoint R t.1 then (1 : K) else 0) * v t)) =
        (∑ R ∈ (t₀.1 \ t.1).powerset, (-1 : K) ^ R.card) * v t := by
      have hsub :
          (t₀.1 \ t.1).powerset = t₀.1.powerset.filter (fun R => Disjoint R t.1) := by
        ext R
        simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_sdiff]
      rw [hsub, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun R _ => ?_
      split_ifs <;> ring
    rw [hfilt, sum_powerset_neg_one_pow_card]
    have hsdiff : t₀.1 \ t.1 = ∅ ↔ t = t₀ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      constructor
      · intro hsub
        apply Subtype.ext
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [t.2, t₀.2])).symm
      · rintro rfl
        exact Finset.Subset.refl _
    by_cases ht : t = t₀
    · simp [ht]
    · simp [mt hsdiff.1 ht, ht]
  simp_rw [hcollapse] at hie
  simpa using hie

end TensorRankCore
