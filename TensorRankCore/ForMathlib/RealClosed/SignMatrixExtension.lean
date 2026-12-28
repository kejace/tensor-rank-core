module

public import TensorRankCore.ForMathlib.RealClosed.SignMatrix

/-!
# Sign tables with retained cell boundaries

Boundary sets may contain points which are not polynomial roots. A table chooses
exactly one sample in each comparison cell of the boundary set, and lists these
samples in increasing order. Thus column projection retains all the boundaries.
-/

@[expose] public section

noncomputable section

namespace TensorRankCore.RealClosed

open Polynomial SignType

variable {R : Type*} [Field R] [IsRealClosed R]

attribute [local instance] linearOrder isStrictOrderedRing

/-- A table contains exactly the realizable sign vectors, with repetitions allowed. -/
def IsSignTableOf (P : List R[X]) (M : List (List SignType)) : Prop :=
  ∀ σ, (∃ x : R, P.map (fun p => sign (p.eval x)) = σ) ↔ σ ∈ M

/-- Comparisons with a finite boundary set label its point and interval cells. -/
def boundarySignature (B : Finset R) (x : R) : ↥B → SignType :=
  fun b => sign (x - b.val)

/-- One sample per boundary cell, listed in increasing order. Extra boundaries
are permitted; every root of a nonzero polynomial must be a boundary. -/
def IsOrderedSignTable (P : List R[X]) (M : List (List SignType)) : Prop :=
  ∃ B S : Finset R, signRoots P ⊆ B ∧
    (∀ x : R, ∃ y ∈ S, boundarySignature B y = boundarySignature B x) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      boundarySignature B x = boundarySignature B y → x = y) ∧
    M = (S.sort (· ≤ ·)).map (fun x => P.map (fun p => sign (p.eval x)))

/-- Polynomial signs are constant on every cell of any root-containing boundary set. -/
theorem eval_signs_eq_of_boundarySignature_eq (P : List R[X]) (B : Finset R)
    (hB : signRoots P ⊆ B) {x y : R}
    (h : boundarySignature B x = boundarySignature B y) :
    P.map (fun p => sign (p.eval x)) = P.map (fun p => sign (p.eval y)) := by
  apply eval_signs_eq_of_rootSignature_eq
  funext r
  exact congrFun h ⟨r.val, hB r.property⟩

/-- Ordered tables are complete and sound as unordered sign tables. -/
theorem IsOrderedSignTable.isSignTableOf {P : List R[X]} {M : List (List SignType)}
    (h : IsOrderedSignTable P M) : IsSignTableOf P M := by
  classical
  obtain ⟨B, S, hB, hcover, _, rfl⟩ := h
  intro σ
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hcover x
    exact List.mem_map.mpr ⟨y, (Finset.mem_sort _).mpr hy,
      eval_signs_eq_of_boundarySignature_eq P B hB hxy⟩
  · intro hσ
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hσ
    exact ⟨x, hx⟩

/-- The existing semantic matrix is a sign table. -/
theorem realSignMatrix_isSignTableOf (P : List R[X]) :
    IsSignTableOf P (realSignMatrix P) := exists_eval_signs_iff P

/-- Equal root signatures identify two semantic samples. -/
theorem eq_of_mem_signSamples_of_rootSignature_eq (P : List R[X])
    {x y : R} (hx : x ∈ signSamples P) (hy : y ∈ signSamples P)
    (h : rootSignature P x = rootSignature P y) : x = y := by
  classical
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
  have hs' : ∃ x, rootSignature P x = s := (Finset.mem_filter.mp hs).2
  have ht' : ∃ x, rootSignature P x = t := (Finset.mem_filter.mp ht).2
  have heq : s = t := (rootSignature_cellRepresentative P s hs').symm.trans
    (h.trans (rootSignature_cellRepresentative P t ht'))
  exact congrArg (cellRepresentative P) heq

/-- Semantic matrices satisfy the ordered invariant. -/
theorem realSignMatrix_isOrderedSignTable (P : List R[X]) :
    IsOrderedSignTable P (realSignMatrix P) := by
  refine ⟨signRoots P, signSamples P, fun _ h => h, ?_, ?_, rfl⟩
  · intro x
    exact ⟨cellRepresentative P (rootSignature P x),
      cellRepresentative_mem_signSamples P _ ⟨x, rfl⟩,
      rootSignature_cellRepresentative P _ ⟨x, rfl⟩⟩
  · intro x hx y hy h
    exact eq_of_mem_signSamples_of_rootSignature_eq P hx hy h

/-- Projection of columns preserves sign-table semantics. -/
theorem IsSignTableOf.project {P Q : List R[X]} {M : List (List SignType)}
    (h : IsSignTableOf P M) (f : List SignType → List SignType)
    (hf : ∀ x : R, Q.map (fun p => sign (p.eval x)) =
      f (P.map (fun p => sign (p.eval x)))) :
    IsSignTableOf Q (M.map f) := by
  intro σ
  constructor
  · rintro ⟨x, rfl⟩
    rw [hf]
    exact List.mem_map.mpr ⟨_, (h _).mp ⟨x, rfl⟩, rfl⟩
  · intro hσ
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hσ
    obtain ⟨x, hx⟩ := (h τ).mpr hτ
    exact ⟨x, (hf x).trans (congrArg f hx)⟩

/-- Projection retains the original cell boundaries without deleting any rows. -/
theorem IsOrderedSignTable.project {P Q : List R[X]} {M : List (List SignType)}
    (h : IsOrderedSignTable P M) (hroots : signRoots Q ⊆ signRoots P)
    (f : List SignType → List SignType)
    (hf : ∀ x : R, Q.map (fun p => sign (p.eval x)) =
      f (P.map (fun p => sign (p.eval x)))) :
    IsOrderedSignTable Q (M.map f) := by
  obtain ⟨B, S, hB, hcover, hinj, rfl⟩ := h
  refine ⟨B, S, hroots.trans hB, hcover, hinj, ?_⟩
  simp only [List.map_map]
  congr 1
  funext x
  exact (hf x).symm

/-- Root sets are monotone with respect to inclusion of polynomial families. -/
theorem signRoots_mono {P Q : List R[X]} (h : ∀ p ∈ P, p ∈ Q) :
    signRoots P ⊆ signRoots Q := by
  classical
  intro x hx
  simp only [signRoots, Finset.mem_biUnion, List.mem_toFinset] at hx ⊢
  obtain ⟨p, hp, hx⟩ := hx
  exact ⟨p, h p hp, hx⟩

/-- Dropping the trailing columns preserves the ordered invariant. -/
theorem IsOrderedSignTable.take_left (P Q : List R[X]) {M : List (List SignType)}
    (h : IsOrderedSignTable (P ++ Q) M) :
    IsOrderedSignTable P (M.map (List.take P.length)) := by
  apply h.project (signRoots_mono (fun _ hp => List.mem_append_left Q hp))
  intro x
  simp

end TensorRankCore.RealClosed
