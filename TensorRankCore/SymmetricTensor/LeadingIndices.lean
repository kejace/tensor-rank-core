module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Leading Coordinate Indices of Subspaces

Given a finite linearly ordered coordinate basis `ι`, `leadingIndices W` records the
greatest nonzero coordinates occurring in a subspace `W ≤ (ι → K)` (the pivot set of its
initial subspace), together with monotonicity and sub-compatibility with intersections.
-/

@[expose] public section

namespace TensorRankCore

section LeadingIndices

variable {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]

/-- Greatest nonzero coordinates occurring in a subspace, relative to the
given finite ordered coordinate basis. -/
noncomputable def leadingIndices (W : Submodule K (ι → K)) : Finset ι := by
  classical
  exact Finset.univ.filter fun i =>
    ∃ p ∈ W, p i ≠ 0 ∧ ∀ j, i < j → p j = 0

/-- Membership records a witness with all greater coordinates zero. -/
theorem mem_leadingIndices (W : Submodule K (ι → K)) (i : ι) :
    i ∈ leadingIndices W ↔
      ∃ p ∈ W, p i ≠ 0 ∧ ∀ j, i < j → p j = 0 := by
  classical
  simp [leadingIndices]

/-- Enlarging a subspace can only enlarge its set of leading indices. -/
theorem leadingIndices_mono {U W : Submodule K (ι → K)} (h : U ≤ W) :
    leadingIndices U ⊆ leadingIndices W := by
  intro i hi
  obtain ⟨p, hp, hpi, hmax⟩ := (mem_leadingIndices U i).mp hi
  exact (mem_leadingIndices W i).mpr ⟨p, h hp, hpi, hmax⟩

/-- The zero subspace has no leading indices. -/
@[simp] theorem leadingIndices_bot :
    leadingIndices (⊥ : Submodule K (ι → K)) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨p, hp, hpi, _⟩ := (mem_leadingIndices _ i).mp hi
  have hz : p = 0 := hp
  exact hpi (by simp [hz])

/-- Initial indices of an intersection are contained in the intersection
of the initial indices. Equality does not hold in general. -/
theorem leadingIndices_inf_subset (U W : Submodule K (ι → K)) :
    leadingIndices (U ⊓ W) ⊆ leadingIndices U ∩ leadingIndices W := by
  classical
  intro i hi
  exact Finset.mem_inter.mpr
    ⟨leadingIndices_mono inf_le_left hi, leadingIndices_mono inf_le_right hi⟩

end LeadingIndices

end TensorRankCore
