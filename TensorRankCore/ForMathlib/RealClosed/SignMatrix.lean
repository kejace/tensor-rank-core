module

public import TensorRankCore.ForMathlib.RealClosed.AlgebraicIVT
public import TensorRankCore.ForMathlib.RealClosed.PseudoRemainder
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi

/-!
# Semantic sign matrices

Root comparison cells distinguish each root of the family and each intervening
open interval, including the two infinite tails. A representative is chosen in
each nonempty cell; sorting representatives orders the cells along the line.
-/

@[expose] public section

noncomputable section

namespace TensorRankCore.RealClosed

open Polynomial SignType

variable {A R : Type*} [CommRing A] [Field R] [IsRealClosed R]

attribute [local instance] linearOrder isStrictOrderedRing

/-- A positive scalar identity preserves signs at every root of the divisor. -/
theorem sign_eval_map_eq_of_identity (f : A →+* R) (p q r u : A[X]) (c : A)
    (hc : 0 < f c) (hid : C c * p = u * q + r) (x : R)
    (hx : (q.map f).eval x = 0) :
    sign ((p.map f).eval x) = sign ((r.map f).eval x) := by
  have h := congrArg (fun t : A[X] => (t.map f).eval x) hid
  simp only [Polynomial.map_mul, Polynomial.map_add, map_C, eval_mul, eval_add,
    eval_C, hx, mul_zero, zero_add] at h
  calc
    _ = sign (f c) * sign ((p.map f).eval x) := by rw [sign_pos hc, one_mul]
    _ = _ := by rw [← sign_mul, h]

/-- Positive pseudo-remainders preserve signs under any specialization whose
mapped leading coefficient is nonzero. The remainder need not commute with map. -/
theorem sign_eval_posPseudoRem_map (f : A →+* R) (p q : A[X])
    (hq : f q.leadingCoeff ≠ 0) (x : R) (hx : (q.map f).eval x = 0) :
    sign ((p.map f).eval x) = sign (((posPseudoRem p q).map f).eval x) := by
  obtain ⟨s, u, hu⟩ := posPseudoRem_identity p q
  apply sign_eval_map_eq_of_identity f p q _ u _ _ hu x hx
  rw [map_pow, pow_mul]
  exact pow_pos (sq_pos_of_ne_zero hq) s

/-- Specialization gives exactly the positive scalar identity used by matrix
extension, without any compatibility claim about the remainder operation. -/
theorem posPseudoRem_map_identity (f : A →+* R) (p q : A[X])
    (hq : f q.leadingCoeff ≠ 0) :
    ∃ c : R, 0 < c ∧ ∃ u : R[X],
      C c * p.map f = u * q.map f + (posPseudoRem p q).map f := by
  obtain ⟨s, u, hu⟩ := posPseudoRem_identity p q
  refine ⟨f q.leadingCoeff ^ (2 * s), ?_, u.map f, ?_⟩
  · rw [pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hq) s
  · simpa only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_C, map_pow] using
      congrArg (Polynomial.map f) hu

/-- Comparing two points to every root determines their polynomial signs. -/
theorem sign_eval_eq_of_root_signs (p : R[X]) {x y : R}
    (h : ∀ r, p.eval r = 0 → sign (x - r) = sign (y - r)) :
    sign (p.eval x) = sign (p.eval y) := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this (fun r hr => (h r hr).symm) (le_of_not_ge hxy)).symm
  rcases hxy.eq_or_lt with rfl | hxy
  · rfl
  · by_cases hx : p.eval x = 0
    · have he := h x hx
      have hyx : y = x := sub_eq_zero.mp (sign_eq_zero_iff.mp (by simpa using he.symm))
      exact (hxy.ne hyx.symm).elim
    · by_cases hy : p.eval y = 0
      · have he := h y hy
        have hxy0 : x = y := sub_eq_zero.mp (sign_eq_zero_iff.mp (by simpa using he))
        exact (hxy.ne hxy0).elim
      · have hprod := mul_eval_pos_of_no_root_between p hxy hx hy (by
          intro c hxc hcy hc
          have he := h c hc
          rw [sign_neg (sub_neg.mpr hxc), sign_pos (sub_pos.mpr hcy)] at he
          exact (by decide : (-1 : SignType) ≠ 1) he)
        rcases mul_pos_iff.mp hprod with hp | hp
        · rw [sign_pos hp.1, sign_pos hp.2]
        · rw [sign_neg hp.1, sign_neg hp.2]

/-- The finite union of roots of nonzero members of a polynomial family.
`Polynomial.roots` is empty for the zero polynomial. -/
def signRoots (P : List R[X]) : Finset R := by
  classical
  exact P.toFinset.biUnion (fun p => p.roots.toFinset)

/-- Root comparison data label the point and interval cells. -/
abbrev RootSignature (P : List R[X]) := ↥(signRoots P) → SignType

/-- The cell containing a point, given by its comparisons to all roots. -/
def rootSignature (P : List R[X]) (x : R) : RootSignature P :=
  fun r => sign (x - r.val)

/-- Choose one point in a realized cell, with a harmless default elsewhere. -/
def cellRepresentative (P : List R[X]) (s : RootSignature P) : R := by
  classical
  exact if h : ∃ x, rootSignature P x = s then h.choose else 0

/-- The finite set of representatives of all nonempty cells. -/
def signSamples (P : List R[X]) : Finset R := by
  classical
  exact (Finset.univ.filter (fun s : RootSignature P =>
    ∃ x, rootSignature P x = s)).image (cellRepresentative P)

/-- The ordered semantic sign matrix, retaining one row per root or open cell. -/
def realSignMatrix (P : List R[X]) : List (List SignType) :=
  ((signSamples P).sort (· ≤ ·)).map (fun x => P.map (fun p => sign (p.eval x)))

/-- The chosen representative has the prescribed signature whenever realizable. -/
theorem rootSignature_cellRepresentative (P : List R[X]) (s : RootSignature P)
    (hs : ∃ x, rootSignature P x = s) :
    rootSignature P (cellRepresentative P s) = s := by
  classical
  simp only [cellRepresentative, dite_eq_left hs]
  exact hs.choose_spec

/-- Every root of a nonzero member is among the cell boundaries. -/
theorem mem_signRoots {P : List R[X]} {p : R[X]} (hp : p ∈ P) (hp0 : p ≠ 0)
    {x : R} (hx : p.eval x = 0) : x ∈ signRoots P := by
  classical
  simp only [signRoots, Finset.mem_biUnion, List.mem_toFinset, Multiset.mem_toFinset]
  exact ⟨p, hp, (mem_roots hp0).mpr hx⟩

/-- Signs of all members are constant on each root comparison cell. -/
theorem eval_signs_eq_of_rootSignature_eq (P : List R[X]) {x y : R}
    (h : rootSignature P x = rootSignature P y) :
    P.map (fun p => sign (p.eval x)) = P.map (fun p => sign (p.eval y)) := by
  apply List.map_congr_left
  intro p hp
  by_cases hp0 : p = 0
  · simp [hp0]
  · apply sign_eval_eq_of_root_signs p
    intro r hr
    exact congrFun h ⟨r, mem_signRoots hp hp0 hr⟩

/-- Every realizable cell contributes a sample. -/
theorem cellRepresentative_mem_signSamples (P : List R[X]) (s : RootSignature P)
    (hs : ∃ x, rootSignature P x = s) : cellRepresentative P s ∈ signSamples P := by
  classical
  exact Finset.mem_image.mpr ⟨s, by simp [hs], rfl⟩

/-- A sign vector is realizable precisely when it occurs in the semantic matrix. -/
theorem exists_eval_signs_iff (P : List R[X]) (s : List SignType) :
    (∃ x : R, P.map (fun p => sign (p.eval x)) = s) ↔ s ∈ realSignMatrix P := by
  classical
  constructor
  · rintro ⟨x, rfl⟩
    apply List.mem_map.mpr
    refine ⟨cellRepresentative P (rootSignature P x), ?_, ?_⟩
    · exact (Finset.mem_sort _).mpr
        (cellRepresentative_mem_signSamples P _ ⟨x, rfl⟩)
    · exact eval_signs_eq_of_rootSignature_eq P
        (rootSignature_cellRepresentative P _ ⟨x, rfl⟩)
  · intro hs
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hs
    exact ⟨x, hx⟩

/-- A root cell has its root as its unique representative. -/
theorem cellRepresentative_root (P : List R[X]) (r : ↥(signRoots P)) :
    cellRepresentative P (rootSignature P r.val) = r.val := by
  have h := congrFun (rootSignature_cellRepresentative P _ ⟨r.val, rfl⟩) r
  apply sub_eq_zero.mp
  apply sign_eq_zero_iff.mp
  simpa [rootSignature] using h

/-- Every boundary root occurs among the ordered samples. -/
theorem signRoots_subset_signSamples (P : List R[X]) : signRoots P ⊆ signSamples P := by
  intro r hr
  have h := cellRepresentative_mem_signSamples P (rootSignature P r) ⟨r, rfl⟩
  rwa [cellRepresentative_root P ⟨r, hr⟩] at h

end TensorRankCore.RealClosed
