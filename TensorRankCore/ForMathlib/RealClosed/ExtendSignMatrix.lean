module

public import TensorRankCore.ForMathlib.RealClosed.SignMatrixExtension


/-!
# Canonical cells and combinatorial sign-table extension

Open cells carry optional finite endpoints. `none` denotes the corresponding
infinite endpoint. Compression tests nonzero columns on the first open cell,
so zero polynomials do not retain superfluous boundaries.
-/

@[expose] public section

namespace TensorRankCore.RealClosed

open Polynomial SignType

variable {R : Type*} [Field R] [IsRealClosed R]

attribute [local instance] linearOrder isStrictOrderedRing

/-- An open interval with possibly infinite endpoints, or a singleton. -/
inductive SignCell (R : Type*) where
  | interval (lower upper : Option R)
  | point (value : R)

/-- The subset represented by a cell. -/
def SignCell.carrier : SignCell R → Set R
  | .interval lower upper =>
    {x | (∀ a ∈ lower, a < x) ∧ ∀ b ∈ upper, x < b}
  | .point a => {a}

/-- Alternating open and point cells, starting above an optional lower endpoint. -/
def canonicalCellsFrom (lower : Option R) : List R → List (SignCell R)
  | [] => [.interval lower none]
  | a :: b => .interval lower (some a) :: .point a :: canonicalCellsFrom (some a) b

/-- The canonical cells of an increasing boundary list. -/
def canonicalCells (b : List R) : List (SignCell R) := canonicalCellsFrom none b

omit [Field R] [IsRealClosed R] in
/-- Each boundary adds one point cell and one open cell. -/
theorem canonicalCellsFrom_length (lower : Option R) (b : List R) :
    (canonicalCellsFrom lower b).length = 2 * b.length + 1 := by
  induction b generalizing lower with
  | nil => rfl
  | cons a b ih => simp [canonicalCellsFrom, ih]; omega

omit [Field R] [IsRealClosed R] in
@[simp] theorem canonicalCells_length (b : List R) :
    (canonicalCells b).length = 2 * b.length + 1 :=
  canonicalCellsFrom_length none b

/-- All canonical cells are nonempty, including the two tails. -/
theorem canonicalCellsFrom_nonempty (lower : Option R) (b : List R)
    (hb : b.Pairwise (· < ·)) (hlower : ∀ a ∈ lower, ∀ x ∈ b, a < x) :
    ∀ c ∈ canonicalCellsFrom lower b, c.carrier.Nonempty := by
  induction b generalizing lower with
  | nil =>
    intro c hc
    simp only [canonicalCellsFrom, List.mem_singleton] at hc
    subst c
    cases lower with
    | none => exact ⟨0, by simp [SignCell.carrier]⟩
    | some a =>
      obtain ⟨x, hx⟩ := exists_gt a
      exact ⟨x, by simpa [SignCell.carrier] using hx⟩
  | cons a b ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · cases lower with
      | none =>
        obtain ⟨x, hx⟩ := exists_lt a
        exact ⟨x, by simpa [SignCell.carrier] using hx⟩
      | some l =>
        obtain ⟨x, hlx, hxa⟩ := exists_between (hlower l (by simp) a (by simp))
        exact ⟨x, by simpa [SignCell.carrier] using And.intro hlx hxa⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨a, rfl⟩
      · exact ih (some a) hb.tail (by
          intro l hl x hx
          simp only [Option.mem_def, Option.some.injEq] at hl
          subst l
          exact (List.pairwise_cons.mp hb).1 x hx) c hc

/-- Density and absence of endpoints realize every canonical cell. -/
theorem canonicalCells_nonempty (b : List R) (hb : b.Pairwise (· < ·)) :
    ∀ c ∈ canonicalCells b, c.carrier.Nonempty :=
  canonicalCellsFrom_nonempty none b hb (by simp)

/-- Every point of a canonical cell lies above the initial finite endpoint. -/
theorem canonicalCellsFrom_lower (lower : Option R) (b : List R)
    (hb : b.Pairwise (· < ·)) (hlower : ∀ a ∈ lower, ∀ x ∈ b, a < x)
    {c : SignCell R} (hc : c ∈ canonicalCellsFrom lower b)
    {x : R} (hx : x ∈ c.carrier) : ∀ a ∈ lower, a < x := by
  induction b generalizing lower with
  | nil =>
    simp only [canonicalCellsFrom, List.mem_singleton] at hc
    subst c
    exact hx.1
  | cons a b ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hx.1
    · rcases List.mem_cons.mp hc with rfl | hc
      · have hxa : x = a := hx
        subst x
        exact fun l hl => hlower l hl a (by simp)
      · have hax : a < x := ih (some a) hb.tail (by
          intro l hl y hy
          simp only [Option.mem_def, Option.some.injEq] at hl
          subst l
          exact (List.pairwise_cons.mp hb).1 y hy) hc a (by simp)
        exact fun l hl => (hlower l hl a (by simp)).trans hax

/-- The canonical cells cover the part of the line above the initial endpoint. -/
theorem canonicalCellsFrom_cover (lower : Option R) (b : List R) {x : R}
    (hx : ∀ a ∈ lower, a < x) :
    ∃ c ∈ canonicalCellsFrom lower b, x ∈ c.carrier := by
  induction b generalizing lower with
  | nil => exact ⟨.interval lower none, by simp [canonicalCellsFrom], hx, by simp⟩
  | cons a b ih =>
    rcases lt_trichotomy x a with h | rfl | h
    · exact ⟨.interval lower (some a), by simp [canonicalCellsFrom],
        hx, by simpa using h⟩
    · exact ⟨.point x, by simp [canonicalCellsFrom], rfl⟩
    · obtain ⟨c, hc, hxc⟩ := ih (some a) (by simpa using h)
      exact ⟨c, by simp [canonicalCellsFrom, hc], hxc⟩

/-- Every point of the line is in a canonical cell. -/
theorem canonicalCells_cover (b : List R) (x : R) :
    ∃ c ∈ canonicalCells b, x ∈ c.carrier :=
  canonicalCellsFrom_cover none b (by simp)

/-- Comparisons with every boundary are constant on a canonical cell. -/
theorem canonicalCellsFrom_comparisons (lower : Option R) (b : List R)
    (hb : b.Pairwise (· < ·)) (_hlower : ∀ a ∈ lower, ∀ x ∈ b, a < x)
    {c : SignCell R} (hc : c ∈ canonicalCellsFrom lower b)
    {x y : R} (hx : x ∈ c.carrier) (hy : y ∈ c.carrier) :
    ∀ r ∈ b, sign (x - r) = sign (y - r) := by
  induction b generalizing lower with
  | nil => simp
  | cons a b ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · intro r hr
      have har : a ≤ r := by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hb).1 r hr).le
      have hxa : x < a := hx.2 a (by simp)
      have hya : y < a := hy.2 a (by simp)
      rw [sign_neg (sub_neg.mpr (hxa.trans_le har)),
        sign_neg (sub_neg.mpr (hya.trans_le har))]
    · rcases List.mem_cons.mp hc with rfl | hc
      · have hxa : x = a := hx
        have hya : y = a := hy
        simp [hxa, hya]
      · have hl : ∀ l ∈ (some a : Option R), ∀ z ∈ b, l < z := by
          intro l hl z hz
          simp only [Option.mem_def, Option.some.injEq] at hl
          subst l
          exact (List.pairwise_cons.mp hb).1 z hz
        intro r hr
        rcases List.mem_cons.mp hr with hr | hr
        · subst r
          have hax := canonicalCellsFrom_lower (some a) b hb.tail hl hc hx a (by simp)
          have hay := canonicalCellsFrom_lower (some a) b hb.tail hl hc hy a (by simp)
          rw [sign_pos (sub_pos.mpr hax), sign_pos (sub_pos.mpr hay)]
        · exact ih (some a) hb.tail hl hc r hr

/-- A canonical cell is exactly a fiber of the boundary comparisons. -/
theorem canonicalCellsFrom_mem_of_comparisons (lower : Option R) (b : List R)
    (hb : b.Pairwise (· < ·)) (hlower : ∀ a ∈ lower, ∀ x ∈ b, a < x)
    {c : SignCell R} (hc : c ∈ canonicalCellsFrom lower b)
    {x y : R} (hx : x ∈ c.carrier) (hy : ∀ a ∈ lower, a < y)
    (h : ∀ r ∈ b, sign (x - r) = sign (y - r)) : y ∈ c.carrier := by
  induction b generalizing lower with
  | nil =>
    simp only [canonicalCellsFrom, List.mem_singleton] at hc
    subst c
    exact ⟨hy, by simp⟩
  | cons a b ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · have hxa : x < a := hx.2 a (by simp)
      have hya : y < a := sub_neg.mp (sign_eq_neg_one_iff.mp
        ((h a (by simp)).symm.trans (sign_neg (sub_neg.mpr hxa))))
      exact ⟨hy, by simpa using hya⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · have hxa : x = a := hx
        have hya : y = a := sub_eq_zero.mp (sign_eq_zero_iff.mp (by
          simpa [hxa] using (h a (by simp)).symm))
        exact hya
      · have hl : ∀ l ∈ (some a : Option R), ∀ z ∈ b, l < z := by
          intro l hl z hz
          simp only [Option.mem_def, Option.some.injEq] at hl
          subst l
          exact (List.pairwise_cons.mp hb).1 z hz
        have hax := canonicalCellsFrom_lower (some a) b hb.tail hl hc hx a (by simp)
        have hay : a < y := sub_pos.mp (sign_eq_one_iff.mp
          ((h a (by simp)).symm.trans (sign_pos (sub_pos.mpr hax))))
        exact ih (some a) hb.tail hl hc (by simpa using hay)
          (fun r hr => h r (List.mem_cons_of_mem a hr))

/-- The cells occur in strict left-to-right order. -/
theorem canonicalCellsFrom_pairwise (lower : Option R) (b : List R)
    (hb : b.Pairwise (· < ·)) (hlower : ∀ a ∈ lower, ∀ x ∈ b, a < x) :
    (canonicalCellsFrom lower b).Pairwise
      (fun c d => ∀ x ∈ c.carrier, ∀ y ∈ d.carrier, x < y) := by
  induction b generalizing lower with
  | nil => simp [canonicalCellsFrom]
  | cons a b ih =>
    have hl : ∀ l ∈ (some a : Option R), ∀ z ∈ b, l < z := by
      intro l hl z hz
      simp only [Option.mem_def, Option.some.injEq] at hl
      subst l
      exact (List.pairwise_cons.mp hb).1 z hz
    simp only [canonicalCellsFrom, List.pairwise_cons]
    refine ⟨?_, ?_, ih (some a) hb.tail hl⟩
    · intro d hd x hx y hy
      have hxa : x < a := hx.2 a (by simp)
      rcases List.mem_cons.mp hd with rfl | hd
      · have hya : y = a := hy
        simpa [hya] using hxa
      · exact hxa.trans (canonicalCellsFrom_lower (some a) b hb.tail hl hd hy a (by simp))
    · intro d hd x hx y hy
      have hxa : x = a := hx
      subst x
      exact canonicalCellsFrom_lower (some a) b hb.tail hl hd hy a (by simp)

/-- All polynomial signs are constant on every canonical cell of a boundary
list containing the roots of the nonzero members of the family. -/
theorem canonicalCells_eval_signs (P : List R[X]) (b : List R)
    (hb : b.Pairwise (· < ·))
    (hroots : ∀ p ∈ P, p ≠ 0 → ∀ x, p.eval x = 0 → x ∈ b)
    {c : SignCell R} (hc : c ∈ canonicalCells b)
    {x y : R} (hx : x ∈ c.carrier) (hy : y ∈ c.carrier) :
    P.map (fun p => sign (p.eval x)) = P.map (fun p => sign (p.eval y)) := by
  apply List.map_congr_left
  intro p hp
  by_cases hp0 : p = 0
  · simp [hp0]
  · apply sign_eval_eq_of_root_signs p
    intro r hr
    exact canonicalCellsFrom_comparisons none b hb (by simp) hc hx hy r
      (hroots p hp hp0 r hr)

/-- Any ordered system of boundary-cell samples is a list with exactly one
sample in each canonical cell, in the canonical order. -/
theorem boundary_samples_eq_canonical (B S : Finset R)
    (hcover : ∀ x : R, ∃ y ∈ S, boundarySignature B y = boundarySignature B x)
    (hinj : ∀ x ∈ S, ∀ y ∈ S,
      boundarySignature B x = boundarySignature B y → x = y) :
    ∃ f : SignCell R → R,
      (∀ c ∈ canonicalCells (B.sort (· ≤ ·)), f c ∈ S ∧ f c ∈ c.carrier) ∧
      S.sort (· ≤ ·) = (canonicalCells (B.sort (· ≤ ·))).map f := by
  classical
  let b := B.sort (· ≤ ·)
  have hb : b.Pairwise (· < ·) := B.sortedLT_sort.pairwise
  let C := canonicalCells b
  have hex : ∀ c ∈ C, ∃ y ∈ S, y ∈ c.carrier := by
    intro c hc
    obtain ⟨x, hx⟩ := canonicalCells_nonempty b hb c hc
    obtain ⟨y, hy, hsig⟩ := hcover x
    refine ⟨y, hy, canonicalCellsFrom_mem_of_comparisons none b hb (by simp) hc hx
      (by simp) ?_⟩
    intro r hr
    exact (congrFun hsig ⟨r, (Finset.mem_sort _).mp hr⟩).symm
  let f (c : SignCell R) : R := if h : c ∈ C then (hex c h).choose else 0
  have hf (c : SignCell R) (hc : c ∈ C) : f c ∈ S ∧ f c ∈ c.carrier := by
    simpa only [f, dite_eq_left hc] using (hex c hc).choose_spec
  have hpair : (C.map f).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    exact (canonicalCellsFrom_pairwise none b hb (by simp)).imp_of_mem
      (fun hc hd hcd => hcd _ (hf _ hc).2 _ (hf _ hd).2)
  have hset : (C.map f).toFinset = S := by
    ext y
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact (hf c hc).1
    · intro hy
      obtain ⟨c, hc, hyc⟩ := canonicalCells_cover b y
      refine ⟨c, hc, hinj _ (hf c hc).1 y hy ?_⟩
      funext r
      exact canonicalCellsFrom_comparisons none b hb (by simp) hc (hf c hc).2 hyc
        r.val ((Finset.mem_sort _).mpr r.property)
  refine ⟨f, hf, ?_⟩
  rw [← hset]
  exact (List.toFinset_sort (· ≤ ·) hpair.nodup).mpr (hpair.imp (fun h => h.le))

/-- The exact alternating row count of the existing ordered-table invariant.
The same boundary set witnesses both the table and this count. -/
theorem IsOrderedSignTable.exists_boundary_card {P : List R[X]} {M : List (List SignType)}
    (hM : IsOrderedSignTable P M) :
    ∃ B : Finset R, signRoots P ⊆ B ∧ M.length = 2 * B.card + 1 := by
  obtain ⟨B, S, hB, hcover, hinj, rfl⟩ := hM
  obtain ⟨f, _, hsort⟩ := boundary_samples_eq_canonical B S hcover hinj
  refine ⟨B, hB, ?_⟩
  rw [List.length_map, hsort, List.length_map, canonicalCells_length, Finset.length_sort]

/-- Positive degree guarantees a nonzero formal derivative in a real-closed field. -/
theorem derivative_ne_zero_of_pos_natDegree (p : R[X]) (hd : 1 ≤ p.natDegree) :
    p.derivative ≠ 0 := by
  exact Polynomial.derivative_ne_zero.mpr (by omega)

/-- Rolle excludes two distinct roots in an interval without derivative roots. -/
theorem eq_of_roots_of_derivative_ne_zero (p : R[X]) {a b x y : R}
    (hderiv : ∀ z, a < z → z < b → p.derivative.eval z ≠ 0)
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
    (hpx : p.eval x = 0) (hpy : p.eval y = 0) : x = y := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx hpy hpx (le_of_not_ge hxy)).symm
  rcases hxy.eq_or_lt with rfl | hxy
  · rfl
  · obtain ⟨z, hxz, hzy, hz⟩ := exists_deriv_isRoot_between p hxy hpx hpy
    exact (hderiv z (hx.1.trans hxz) (hzy.trans hy.2) hz).elim

/-- The decreasing form of the algebraic mean value inequality. -/
theorem eval_lt_eval_of_deriv_neg (p : R[X]) {a b : R} (hab : a < b)
    (h : ∀ c, a < c → c < b → p.derivative.eval c < 0) : p.eval b < p.eval a := by
  have hneg := eval_lt_eval_of_deriv_pos (-p) hab (by
    intro c hac hcb
    simpa using h c hac hcb)
  simpa using hneg

/-- An interior root on a derivative-controlled interval forces strictly
opposite endpoint signs, including when an endpoint was itself a root. -/
theorem mul_eval_lt_zero_of_root_of_derivative_ne_zero (p : R[X]) {a b c : R}
    (hderiv : ∀ z, a < z → z < b → p.derivative.eval z ≠ 0)
    (hac : a < c) (hcb : c < b) (hc : p.eval c = 0) :
    p.eval a * p.eval b < 0 := by
  have hsign (z : R) (haz : a < z) (hzb : z < b) :
      sign (p.derivative.eval z) = sign (p.derivative.eval c) :=
    sign_eval_eq_of_no_root_between p.derivative hderiv ⟨haz, hzb⟩ ⟨hac, hcb⟩
  rcases lt_or_gt_of_ne (hderiv c hac hcb) with hneg | hpos
  · have hd (z : R) (haz : a < z) (hzb : z < b) : p.derivative.eval z < 0 :=
      sign_eq_neg_one_iff.mp ((hsign z haz hzb).trans (sign_neg hneg))
    have ha := eval_lt_eval_of_deriv_neg p hac (fun z haz hzc => hd z haz (hzc.trans hcb))
    have hb := eval_lt_eval_of_deriv_neg p hcb (fun z hcz hzb => hd z (hac.trans hcz) hzb)
    rw [hc] at ha hb
    exact mul_neg_of_pos_of_neg ha hb
  · have hd (z : R) (haz : a < z) (hzb : z < b) : 0 < p.derivative.eval z :=
      sign_eq_one_iff.mp ((hsign z haz hzb).trans (sign_pos hpos))
    have ha := eval_lt_eval_of_deriv_pos p hac (fun z haz hzc => hd z haz (hzc.trans hcb))
    have hb := eval_lt_eval_of_deriv_pos p hcb (fun z hcz hzb => hd z (hac.trans hcz) hzb)
    rw [hc] at ha hb
    exact mul_neg_of_neg_of_pos ha hb

/-- The signs used to describe a compressed row. `none` marks an interval;
`some s` marks a retained boundary and records the new polynomial's sign there. -/
abbrev CompressedSignRow := List SignType × Option SignType

/-- Find a nonzero base column which vanishes on this boundary. A nonzero
polynomial cannot vanish on the first open cell, since all its roots are boundaries. -/
def compressionPivot (n : ℕ) (first boundary : List SignType) : Option ℕ :=
  (List.range n).find? fun j => first[j]?.getD 0 ≠ 0 ∧ boundary[j]?.getD 0 = 0

/-- A selected pivot is an in-range, nonzero base column vanishing at the boundary. -/
theorem compressionPivot_spec {n j : ℕ} {first boundary : List SignType}
    (h : compressionPivot n first boundary = some j) :
    j < n ∧ first[j]?.getD 0 ≠ 0 ∧ boundary[j]?.getD 0 = 0 := by
  have hj := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  exact ⟨List.mem_range.mp hj, by simpa using hp⟩

/-- A boundary is dropped precisely when no nonzero base column vanishes there. -/
theorem compressionPivot_eq_none_iff (n : ℕ) (first boundary : List SignType) :
    compressionPivot n first boundary = none ↔
      ∀ j < n, first[j]?.getD 0 ≠ 0 → boundary[j]?.getD 0 ≠ 0 := by
  simp [compressionPivot, List.find?_eq_none]

/-- When the first sample avoids the base roots, the combinatorial compression
test drops exactly the points which are not roots of nonzero base polynomials. -/
theorem compressionPivot_eval_eq_none_iff (base remainders : List R[X]) (t x : R)
    (ht : ∀ q ∈ base, q ≠ 0 → q.eval t ≠ 0) :
    compressionPivot base.length
      ((base ++ remainders).map (fun q => sign (q.eval t)))
      ((base ++ remainders).map (fun q => sign (q.eval x))) = none ↔
      ∀ q ∈ base, q ≠ 0 → q.eval x ≠ 0 := by
  rw [compressionPivot_eq_none_iff]
  have hget (j : ℕ) (hj : j < base.length) (y : R) :
      (((base ++ remainders).map (fun q => sign (q.eval y)))[j]?).getD 0 =
        sign ((base[j]'hj).eval y) := by
    simp [List.getElem?_append, hj]
  constructor
  · intro h q hq hq0
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    have hfirst : sign ((base[j]'hj).eval t) ≠ 0 :=
      fun hz => ht _ (List.getElem_mem hj) hq0 (sign_eq_zero_iff.mp hz)
    have hx := h j hj (by simpa only [hget j hj t] using hfirst)
    simpa only [hget j hj x, ne_eq, sign_eq_zero_iff] using hx
  · intro h j hj hfirst
    have hq0 : base[j]'hj ≠ 0 := by
      intro hz
      simp only [hget j hj t, hz, eval_zero, sign_zero] at hfirst
      exact hfirst rfl
    have hx := h _ (List.getElem_mem hj) hq0
    simpa only [hget j hj x, ne_eq, sign_eq_zero_iff] using hx

/-- The extracted remainder entry is the new polynomial's exact boundary sign. -/
theorem sign_eq_remainder_of_compressionPivot (p : R[X]) (base remainders : List R[X])
    (hlen : remainders.length = base.length)
    (hrem : ∀ (j : ℕ) (hj : j < base.length) (x : R),
      base[j]'hj ≠ 0 → (base[j]'hj).eval x = 0 →
        sign (p.eval x) = sign ((remainders[j]'(hlen ▸ hj)).eval x))
    (t x : R) {j : ℕ}
    (hpiv : compressionPivot base.length
      ((base ++ remainders).map (fun q => sign (q.eval t)))
      ((base ++ remainders).map (fun q => sign (q.eval x))) = some j) :
    sign (p.eval x) =
      (((base ++ remainders).map (fun q => sign (q.eval x)))[base.length + j]?).getD 0 := by
  obtain ⟨hj, hfirst, hz⟩ := compressionPivot_spec hpiv
  have hzero : sign ((base[j]'hj).eval x) = 0 := by
    simpa [List.getElem?_append, hj, List.getElem?_eq_getElem] using hz
  have hq0 : base[j]'hj ≠ 0 := by
    intro hq
    apply hfirst
    simp [List.getElem?_append, hj, hq]
  have heq := hrem j hj x hq0 (sign_eq_zero_iff.mp hzero)
  simpa [List.getElem?_append, hj, hlen, List.getElem?_eq_getElem] using heq

/-- Compress the remaining alternating rows, retaining the left interval row
when a boundary and its following interval are deleted. -/
def compressSignTableAux (n : ℕ) (first : List SignType) :
    List SignType → List (List SignType) → List CompressedSignRow
  | row, boundary :: next :: rest =>
    match compressionPivot n first boundary with
    | some j => (row.take n, none) ::
        (boundary.take n, some (boundary[n + j]?.getD 0)) ::
          compressSignTableAux n first next rest
    | none => compressSignTableAux n first row rest
  | row, _ => [(row.take n, none)]

/-- Remove boundaries which are not roots of nonzero base polynomials and
extract the new polynomial's sign from the corresponding remainder column. -/
def compressSignTable (n : ℕ) : List (List SignType) → List CompressedSignRow
  | [] => []
  | first :: rest => compressSignTableAux n first first rest

/-- Strictly opposite nonzero signs. -/
def oppositeSigns (left right : SignType) : Bool :=
  (left == -1 && right == 1) || (left == 1 && right == -1)

/-- The Boolean test is exactly the strict sign-change condition. -/
theorem oppositeSigns_sign_iff (a b : R) :
    oppositeSigns (sign a) (sign b) = true ↔ a * b < 0 := by
  simp [oppositeSigns, mul_neg_iff, sign_eq_neg_one_iff, sign_eq_one_iff,
    and_comm, or_comm]

/-- The insertion test detects precisely the intervals containing a root. -/
theorem exists_root_iff_oppositeSigns (p : R[X]) {a b : R} (hab : a < b)
    (hderiv : ∀ z, a < z → z < b → p.derivative.eval z ≠ 0) :
    (∃ c, a < c ∧ c < b ∧ p.eval c = 0) ↔
      oppositeSigns (sign (p.eval a)) (sign (p.eval b)) = true := by
  rw [oppositeSigns_sign_iff]
  constructor
  · rintro ⟨c, hac, hcb, hc⟩
    exact mul_eval_lt_zero_of_root_of_derivative_ne_zero p hderiv hac hcb hc
  · exact exists_isRoot_of_mul_eval_lt_zero p hab

/-- Rolle prevents both finite endpoint signs from being zero. -/
theorem endpoint_eval_ne_zero_or (p : R[X]) {a b : R} (hab : a < b)
    (hderiv : ∀ z, a < z → z < b → p.derivative.eval z ≠ 0) :
    p.eval a ≠ 0 ∨ p.eval b ≠ 0 := by
  by_contra! h
  obtain ⟨c, hac, hcb, hc⟩ := exists_deriv_isRoot_between p hab h.1 h.2
  exact hderiv c hac hcb hc

/-- Equal nonzero signs can be read from a positive product. -/
theorem sign_eq_of_mul_pos {a b : R} (h : 0 < a * b) : sign a = sign b := by
  rcases mul_pos_iff.mp h with h | h
  · rw [sign_pos h.1, sign_pos h.2]
  · rw [sign_neg h.1, sign_neg h.2]

/-- In the case without an inserted root, every interior sign is the first
nonzero endpoint sign, exactly as in the combinatorial algorithm. -/
theorem sign_eval_of_not_oppositeSigns (p : R[X]) {a b x : R}
    (hderiv : ∀ z, a < z → z < b → p.derivative.eval z ≠ 0)
    (hopp : oppositeSigns (sign (p.eval a)) (sign (p.eval b)) = false)
    (hx : x ∈ Set.Ioo a b) :
    sign (p.eval x) =
      if sign (p.eval a) ≠ 0 then sign (p.eval a) else sign (p.eval b) := by
  have hn (z : R) (haz : a < z) (hzb : z < b) : p.eval z ≠ 0 := by
    intro hz
    have ht := (exists_root_iff_oppositeSigns p (hx.1.trans hx.2) hderiv).mp
      ⟨z, haz, hzb, hz⟩
    simp [hopp] at ht
  by_cases ha : p.eval a = 0
  · have hb : p.eval b ≠ 0 := (endpoint_eval_ne_zero_or p (hx.1.trans hx.2) hderiv).resolve_left
      (by simpa using ha)
    have hprod := mul_eval_pos_of_no_root_between p hx.2 (hn x hx.1 hx.2) hb
      (fun z hxz hzb => hn z (hx.1.trans hxz) hzb)
    simpa [ha] using sign_eq_of_mul_pos hprod
  · have hprod := mul_eval_pos_of_no_root_between p hx.1 ha (hn x hx.1 hx.2)
      (fun z haz hzx => hn z haz (hzx.trans hx.2))
    simpa [sign_eq_zero_iff, ha] using (sign_eq_of_mul_pos hprod).symm

/-- The sign at a finite left endpoint, or the eventual sign at negative infinity. -/
def IsLeftEndpointSign (p : R[X]) (lower : Option R) (s : SignType) : Prop :=
  match lower with
  | some a => sign (p.eval a) = s
  | none => ∀ᶠ x in Filter.atBot, sign (p.eval x) = s

/-- The sign at a finite right endpoint, or the eventual sign at positive infinity. -/
def IsRightEndpointSign (p : R[X]) (upper : Option R) (s : SignType) : Prop :=
  match upper with
  | some b => sign (p.eval b) = s
  | none => ∀ᶠ x in Filter.atTop, sign (p.eval x) = s

/-- The degree and leading-coefficient sign determine the left tail sign. -/
theorem isLeftEndpointSign_atBot (p : R[X]) :
    IsLeftEndpointSign p none (sign p.leadingCoeff * (-1) ^ p.natDegree) :=
  eventually_sign_eval_atBot p

/-- The leading-coefficient sign determines the right tail sign. -/
theorem isRightEndpointSign_atTop (p : R[X]) :
    IsRightEndpointSign p none (sign p.leadingCoeff) := eventually_sign_eval_atTop p

/-- A left endpoint sign can be witnessed at a finite point to the left of any
interior point, without enlarging the interval. -/
theorem IsLeftEndpointSign.exists_witness {p : R[X]} {lower : Option R} {s : SignType}
    (hs : IsLeftEndpointSign p lower s) {x : R} (hx : ∀ a ∈ lower, a < x) :
    ∃ a, a < x ∧ sign (p.eval a) = s ∧
      ∀ z, a < z → ∀ l ∈ lower, l < z := by
  cases lower with
  | some l => exact ⟨l, hx l (by simp), hs, by simp⟩
  | none =>
    obtain ⟨t, ht⟩ := Filter.eventually_atBot.mp hs
    exact ⟨min t (x - 1), (min_le_right _ _).trans_lt (sub_lt_self x zero_lt_one),
      ht _ (min_le_left _ _), by simp⟩

/-- A right endpoint sign has an analogous finite witness. -/
theorem IsRightEndpointSign.exists_witness {p : R[X]} {upper : Option R} {s : SignType}
    (hs : IsRightEndpointSign p upper s) {x : R} (hx : ∀ b ∈ upper, x < b) :
    ∃ b, x < b ∧ sign (p.eval b) = s ∧
      ∀ z, z < b → ∀ u ∈ upper, z < u := by
  cases upper with
  | some u => exact ⟨u, hx u (by simp), hs, by simp⟩
  | none =>
    obtain ⟨t, ht⟩ := Filter.eventually_atTop.mp hs
    exact ⟨max t (x + 1), (lt_add_one x).trans_le (le_max_right _ _),
      ht _ (le_max_left _ _), by simp⟩

/-- Finite witnesses reduce an interval with arbitrary endpoints to a bounded
interval with the same endpoint signs and containing a prescribed interior point. -/
theorem exists_finite_sign_window (p : R[X]) {lower upper : Option R} {sL sR : SignType}
    (hL : IsLeftEndpointSign p lower sL) (hR : IsRightEndpointSign p upper sR)
    {x : R} (hx : x ∈ (SignCell.interval lower upper).carrier) :
    ∃ a b, a < x ∧ x < b ∧ sign (p.eval a) = sL ∧ sign (p.eval b) = sR ∧
      Set.Ioo a b ⊆ (SignCell.interval lower upper).carrier := by
  obtain ⟨a, hax, ha, hleft⟩ := hL.exists_witness hx.1
  obtain ⟨b, hxb, hb, hright⟩ := hR.exists_witness hx.2
  exact ⟨a, b, hax, hxb, ha, hb, fun z hz => ⟨hleft z hz.1, hright z hz.2⟩⟩

/-- The strict sign-change test works uniformly on bounded intervals and tails. -/
theorem exists_root_iff_oppositeSigns_interval (p : R[X]) {lower upper : Option R}
    {sL sR : SignType} (hL : IsLeftEndpointSign p lower sL)
    (hR : IsRightEndpointSign p upper sR)
    (hne : (SignCell.interval lower upper).carrier.Nonempty)
    (hderiv : ∀ x ∈ (SignCell.interval lower upper).carrier, p.derivative.eval x ≠ 0) :
    (∃ c ∈ (SignCell.interval lower upper).carrier, p.eval c = 0) ↔
      oppositeSigns sL sR = true := by
  constructor
  · rintro ⟨c, hc, hpc⟩
    obtain ⟨a, b, hac, hcb, ha, hb, hsub⟩ := exists_finite_sign_window p hL hR hc
    rw [← ha, ← hb, oppositeSigns_sign_iff]
    exact mul_eval_lt_zero_of_root_of_derivative_ne_zero p
      (fun z haz hzb => hderiv z (hsub ⟨haz, hzb⟩)) hac hcb hpc
  · intro hopp
    obtain ⟨x, hx⟩ := hne
    obtain ⟨a, b, hax, hxb, ha, hb, hsub⟩ := exists_finite_sign_window p hL hR hx
    have ht : oppositeSigns (sign (p.eval a)) (sign (p.eval b)) = true := by
      simpa [ha, hb] using hopp
    obtain ⟨c, hac, hcb, hc⟩ := (exists_root_iff_oppositeSigns p (hax.trans hxb)
      (fun z haz hzb => hderiv z (hsub ⟨haz, hzb⟩))).mpr ht
    exact ⟨c, hsub ⟨hac, hcb⟩, hc⟩

/-- There is at most one root in any open cell without derivative roots. -/
theorem eq_of_roots_of_derivative_ne_zero_interval (p : R[X]) {lower upper : Option R}
    (hderiv : ∀ z ∈ (SignCell.interval lower upper).carrier, p.derivative.eval z ≠ 0)
    {x y : R} (hx : x ∈ (SignCell.interval lower upper).carrier)
    (hy : y ∈ (SignCell.interval lower upper).carrier)
    (hpx : p.eval x = 0) (hpy : p.eval y = 0) : x = y := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx hpy hpx (le_of_not_ge hxy)).symm
  rcases hxy.eq_or_lt with rfl | hxy
  · rfl
  · obtain ⟨z, hxz, hzy, hz⟩ := exists_deriv_isRoot_between p hxy hpx hpy
    exact (hderiv z ⟨fun l hl => (hx.1 l hl).trans hxz,
      fun u hu => hzy.trans (hy.2 u hu)⟩ hz).elim

/-- On every interval without a sign change, the algorithm's selected endpoint
sign is the sign throughout the interval, also on either infinite tail. -/
theorem sign_eval_of_not_oppositeSigns_interval (p : R[X]) {lower upper : Option R}
    {sL sR : SignType} (hL : IsLeftEndpointSign p lower sL)
    (hR : IsRightEndpointSign p upper sR)
    (hderiv : ∀ z ∈ (SignCell.interval lower upper).carrier, p.derivative.eval z ≠ 0)
    (hopp : oppositeSigns sL sR = false) {x : R}
    (hx : x ∈ (SignCell.interval lower upper).carrier) :
    sign (p.eval x) = if sL ≠ 0 then sL else sR := by
  obtain ⟨a, b, hax, hxb, ha, hb, hsub⟩ := exists_finite_sign_window p hL hR hx
  have ht : oppositeSigns (sign (p.eval a)) (sign (p.eval b)) = false := by
    simpa [ha, hb] using hopp
  simpa [ha, hb] using sign_eval_of_not_oppositeSigns p
    (fun z haz hzb => hderiv z (hsub ⟨haz, hzb⟩)) ht ⟨hax, hxb⟩

/-- The left side of an inserted root has the left endpoint sign. -/
theorem sign_eval_left_of_root_interval (p : R[X]) {lower upper : Option R}
    {sL : SignType} (hL : IsLeftEndpointSign p lower sL) (hsL : sL ≠ 0)
    (hderiv : ∀ z ∈ (SignCell.interval lower upper).carrier, p.derivative.eval z ≠ 0)
    {c x : R} (hc : c ∈ (SignCell.interval lower upper).carrier)
    (hpc : p.eval c = 0) (hx : x ∈ (SignCell.interval lower upper).carrier)
    (hxc : x < c) : sign (p.eval x) = sL := by
  have hsub : (SignCell.interval lower (some c)).carrier ⊆
      (SignCell.interval lower upper).carrier := by
    intro z hz
    exact ⟨hz.1, fun u hu => (hz.2 c (by simp)).trans (hc.2 u hu)⟩
  have ht := sign_eval_of_not_oppositeSigns_interval p hL
    (show IsRightEndpointSign p (some c) 0 by simp [IsRightEndpointSign, hpc])
    (fun z hz => hderiv z (hsub hz))
    (show oppositeSigns sL 0 = false by cases sL <;> decide)
    (show x ∈ (SignCell.interval lower (some c)).carrier from ⟨hx.1, by simpa using hxc⟩)
  simpa [hsL] using ht

/-- The right side of an inserted root has the right endpoint sign. -/
theorem sign_eval_right_of_root_interval (p : R[X]) {lower upper : Option R}
    {sR : SignType} (hR : IsRightEndpointSign p upper sR)
    (hderiv : ∀ z ∈ (SignCell.interval lower upper).carrier, p.derivative.eval z ≠ 0)
    {c x : R} (hc : c ∈ (SignCell.interval lower upper).carrier)
    (hpc : p.eval c = 0) (hx : x ∈ (SignCell.interval lower upper).carrier)
    (hcx : c < x) : sign (p.eval x) = sR := by
  have hsub : (SignCell.interval (some c) upper).carrier ⊆
      (SignCell.interval lower upper).carrier := by
    intro z hz
    exact ⟨fun l hl => (hc.1 l hl).trans (hz.1 c (by simp)), hz.2⟩
  exact sign_eval_of_not_oppositeSigns_interval p
    (show IsLeftEndpointSign p (some c) 0 by simp [IsLeftEndpointSign, hpc]) hR
    (fun z hz => hderiv z (hsub hz))
    (show oppositeSigns 0 sR = false by cases sR <;> decide)
    (show x ∈ (SignCell.interval (some c) upper).carrier from ⟨by simpa using hcx, hx.2⟩)

/-- Insert one root row precisely when the two endpoint signs are opposite. -/
def extendIntervalSigns (left right : SignType) (row : List SignType) :
    List (List SignType) :=
  if oppositeSigns left right then [left :: row, 0 :: row, right :: row]
  else [(if left ≠ 0 then left else right) :: row]

/-- The interval insertion algorithm has exactly the sign rows realized on the
open cell. This includes infinite endpoints and endpoint signs equal to zero. -/
theorem extendIntervalSigns_correct (p : R[X]) {lower upper : Option R}
    {sL sR : SignType} (hL : IsLeftEndpointSign p lower sL)
    (hR : IsRightEndpointSign p upper sR)
    (hne : (SignCell.interval lower upper).carrier.Nonempty)
    (hderiv : ∀ z ∈ (SignCell.interval lower upper).carrier, p.derivative.eval z ≠ 0)
    (row σ : List SignType) :
    (∃ x ∈ (SignCell.interval lower upper).carrier, sign (p.eval x) :: row = σ) ↔
      σ ∈ extendIntervalSigns sL sR row := by
  by_cases hopp : oppositeSigns sL sR = true
  · obtain ⟨c, hc, hpc⟩ := (exists_root_iff_oppositeSigns_interval p hL hR hne hderiv).mpr hopp
    have hsL : sL ≠ 0 := by
      intro h
      simp [h, oppositeSigns] at hopp
    have hleft (x : R) (hx : x ∈ (SignCell.interval lower upper).carrier) (hxc : x < c) :=
      sign_eval_left_of_root_interval p hL hsL hderiv hc hpc hx hxc
    have hright (x : R) (hx : x ∈ (SignCell.interval lower upper).carrier) (hcx : c < x) :=
      sign_eval_right_of_root_interval p hR hderiv hc hpc hx hcx
    obtain ⟨a, b, hac, hcb, _, _, hsub⟩ := exists_finite_sign_window p hL hR hc
    obtain ⟨u, hau, huc⟩ := exists_between hac
    obtain ⟨v, hcv, hvb⟩ := exists_between hcb
    have hu := hsub (show u ∈ Set.Ioo a b from ⟨hau, huc.trans hcb⟩)
    have hv := hsub (show v ∈ Set.Ioo a b from ⟨hac.trans hcv, hvb⟩)
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases lt_trichotomy x c with hxc | rfl | hcx
      · simp [extendIntervalSigns, hopp, hleft x hx hxc]
      · simp [extendIntervalSigns, hopp, hpc]
      · simp [extendIntervalSigns, hopp, hright x hx hcx]
    · intro hσ
      simp only [extendIntervalSigns, hopp, ↓reduceIte,
        List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with hσ | hσ | hσ
      · exact ⟨u, hu, by rw [hleft u hu huc]; exact hσ.symm⟩
      · exact ⟨c, hc, by simpa [hpc] using hσ.symm⟩
      · exact ⟨v, hv, by rw [hright v hv hcv]; exact hσ.symm⟩
  · have hfalse : oppositeSigns sL sR = false := Bool.eq_false_iff.mpr hopp
    have hconst (x : R) (hx : x ∈ (SignCell.interval lower upper).carrier) :=
      sign_eval_of_not_oppositeSigns_interval p hL hR hderiv hfalse hx
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp [extendIntervalSigns, hfalse, hconst x hx]
    · intro hσ
      obtain ⟨x, hx⟩ := hne
      have hσ' : σ = (if sL ≠ 0 then sL else sR) :: row := by
        simpa [extendIntervalSigns, hfalse] using hσ
      exact ⟨x, hx, by rw [hconst x hx, hσ']⟩

/-- Extend a compressed alternating table before deleting the derivative column. -/
def extendCompressedSigns (rightTail : SignType) :
    SignType → List CompressedSignRow → List (List SignType)
  | left, (row, none) :: (boundary, some right) :: rest =>
    extendIntervalSigns left right row ++ (right :: boundary) ::
      extendCompressedSigns rightTail right rest
  | left, [(row, none)] => extendIntervalSigns left rightTail row
  | _, _ => []

/-- Purely combinatorial extension: compress, insert the new roots, prepend the
new sign column, and delete the derivative column. -/
def extendSignMatrix (degree : ℕ) (lcSign : SignType) (baseLength : ℕ)
    (table : List (List SignType)) : List (List SignType) :=
  (extendCompressedSigns lcSign (lcSign * (-1) ^ degree)
    (compressSignTable (baseLength + 1) table)).map
      (fun row => row.take 1 ++ row.drop 2)

/-- The sign vector of a polynomial family at a point. -/
noncomputable def evalSignRow (P : List R[X]) (x : R) : List SignType :=
  P.map (fun q => sign (q.eval x))

/-- A row is valid throughout the indicated open interval. -/
def RowOn (P : List R[X]) (lo hi : Option R) (row : List SignType) : Prop :=
  ∀ x ∈ (SignCell.interval lo hi).carrier, evalSignRow P x = row

/-- All roots above the initial endpoint occur in the remaining boundaries. -/
def RootsAbove (P : List R[X]) (lo : Option R) (b : List R) : Prop :=
  ∀ q ∈ P, q ≠ 0 → ∀ x, (∀ l ∈ lo, l < x) → q.eval x = 0 → x ∈ b

/-- Remaining boundaries are strictly above the initial endpoint. -/
def Above (lo : Option R) (b : List R) : Prop :=
  ∀ l ∈ lo, ∀ x ∈ b, l < x

/-- Root coverage excludes roots from the first open cell. -/
theorem RootsAbove.first {P : List R[X]} {lo : Option R} {b : List R}
    (h : RootsAbove P lo b) (hb : b.Pairwise (· < ·)) :
    ∀ q ∈ P, q ≠ 0 → ∀ x ∈ (SignCell.interval lo b.head?).carrier, q.eval x ≠ 0 := by
  intro q hq hq0 x hx hz
  have hxb := h q hq hq0 x hx.1 hz
  cases b with
  | nil => simp at hxb
  | cons a b =>
    have hxa : x < a := hx.2 a (by simp)
    exact (List.mem_cons.mp hxb).elim
      (fun h => hxa.ne h)
      (fun h => (hxa.trans (List.rel_of_pairwise_cons hb h)).false)

/-- Signs are constant on an open interval with no nonzero family roots. -/
theorem evalSignRow_eq_on_interval (P : List R[X]) {lo hi : Option R}
    (h : ∀ q ∈ P, q ≠ 0 → ∀ x ∈ (SignCell.interval lo hi).carrier, q.eval x ≠ 0)
    {x y : R} (hx : x ∈ (SignCell.interval lo hi).carrier)
    (hy : y ∈ (SignCell.interval lo hi).carrier) :
    evalSignRow P x = evalSignRow P y := by
  apply List.map_congr_left
  intro q hq
  by_cases hq0 : q = 0
  · simp [hq0]
  · have aux (u v : R) (hu : u ∈ (SignCell.interval lo hi).carrier)
        (hv : v ∈ (SignCell.interval lo hi).carrier) (huv : u ≤ v) :
        sign (q.eval u) = sign (q.eval v) := by
      rcases huv.eq_or_lt with rfl | huv
      · rfl
      · exact sign_eq_of_mul_pos (mul_eval_pos_of_no_root_between q huv
          (h q hq hq0 u hu) (h q hq hq0 v hv)
          (fun z huz hzv => h q hq hq0 z
            ⟨fun l hl => (hu.1 l hl).trans huz,
             fun r hr => hzv.trans (hv.2 r hr)⟩))
    exact (le_total x y).elim (aux x y hx hy) (fun hyx => (aux y x hy hx hyx).symm)

/-- The raw alternating rows, with only base columns constrained on open cells. -/
def CompressionRows (base rem : List R[X]) (lo : Option R) :
    List R → List SignType → List (List SignType) → Prop
  | [], row, rest => rest = [] ∧ RowOn base lo none (row.take base.length)
  | a :: b, row, rest => ∃ next tail,
      rest = evalSignRow (base ++ rem) a :: next :: tail ∧
      RowOn base lo (some a) (row.take base.length) ∧
      CompressionRows base rem (some a) b next tail

/-- Exact boundary signs and exact interval rows in a compressed table. -/
def CompressedRows (p : R[X]) (base : List R[X]) (lo : Option R) :
    List R → List CompressedSignRow → Prop
  | [], C => ∃ row, C = [(row, none)] ∧ RowOn base lo none row
  | a :: b, C => ∃ row tail,
      C = (row, none) :: (evalSignRow base a, some (sign (p.eval a))) :: tail ∧
      RowOn base lo (some a) row ∧ CompressedRows p base (some a) b tail

/-- Compression preserves all base roots and extracts exact new boundary signs. -/
theorem compressSignTableAux_correct (p : R[X]) (base rem : List R[X])
    (hlen : rem.length = base.length)
    (hrem : ∀ (j : ℕ) (hj : j < base.length) (x : R),
      base[j]'hj ≠ 0 → (base[j]'hj).eval x = 0 →
        sign (p.eval x) = sign ((rem[j]'(hlen ▸ hj)).eval x))
    (t : R) (ht : ∀ q ∈ base, q ≠ 0 → q.eval t ≠ 0)
    (lo : Option R) (b : List R) (row : List SignType) (rest : List (List SignType))
    (hb : b.Pairwise (· < ·)) (hl : Above lo b) (hr : RootsAbove base lo b)
    (hrows : CompressionRows base rem lo b row rest) :
    ∃ b', b'.Sublist b ∧ RootsAbove base lo b' ∧
      CompressedRows p base lo b'
        (compressSignTableAux base.length (evalSignRow (base ++ rem) t) row rest) := by
  induction b generalizing lo row rest with
  | nil =>
    obtain ⟨rfl, hrow⟩ := hrows
    exact ⟨[], List.Sublist.refl [], hr, row.take base.length, rfl, hrow⟩
  | cons a b ih =>
    obtain ⟨next, tail, rfl, hrow, htail⟩ := hrows
    cases hpiv : compressionPivot base.length (evalSignRow (base ++ rem) t)
        (evalSignRow (base ++ rem) a) with
    | none =>
      have ha : ∀ q ∈ base, q ≠ 0 → q.eval a ≠ 0 :=
        (compressionPivot_eval_eq_none_iff base rem t a ht).mp hpiv
      have hr' : RootsAbove base lo b := fun q hq hq0 x hx hz =>
        (List.mem_cons.mp (hr q hq hq0 x hx hz)).resolve_left
          (fun hxa => ha q hq hq0 (hxa ▸ hz))
      obtain ⟨x, hx⟩ := canonicalCellsFrom_nonempty lo (a :: b) hb hl
        (.interval lo (some a)) (by simp [canonicalCellsFrom])
      have hx' : x ∈ (SignCell.interval lo b.head?).carrier := by
        refine ⟨hx.1, ?_⟩
        cases b with
        | nil => simp
        | cons c b =>
          intro u hu
          have hu' : c = u := Option.some.inj hu
          exact hu' ▸ (hx.2 a (by simp)).trans (List.rel_of_pairwise_cons hb (by simp))
      have hrow' : RowOn base lo b.head? (row.take base.length) :=
        fun y hy => (evalSignRow_eq_on_interval base (hr'.first hb.tail) hy hx').trans
          (hrow x hx)
      have hinput : CompressionRows base rem lo b row tail := by
        cases b with
        | nil => exact ⟨htail.1, hrow'⟩
        | cons c b =>
          obtain ⟨n, r, heq, _, hrest⟩ := htail
          exact ⟨n, r, heq, hrow', hrest⟩
      obtain ⟨b', hsub, hroots, hC⟩ := ih lo row tail hb.tail
        (fun l hl' y hy => hl l hl' y (List.mem_cons_of_mem a hy)) hr' hinput
      exact ⟨b', hsub.cons a, hroots, by simpa only [compressSignTableAux, hpiv] using hC⟩
    | some j =>
      have hs := sign_eq_remainder_of_compressionPivot p base rem hlen hrem t a hpiv
      have hr' : RootsAbove base (some a) b := fun q hq hq0 x hx hz =>
        (List.mem_cons.mp (hr q hq hq0 x
          (fun l hl' => (hl l hl' a (by simp)).trans (hx a (by simp))) hz)).resolve_left
          (ne_of_gt (hx a (by simp)))
      obtain ⟨b', hsub, hroots, hC⟩ := ih (some a) next tail hb.tail
        (fun l hl' x hx => by cases Option.some.inj hl'; exact List.rel_of_pairwise_cons hb hx) hr' htail
      refine ⟨a :: b', hsub.cons_cons a, ?_, ?_⟩
      · intro q hq hq0 x hx hz
        rcases List.mem_cons.mp (hr q hq hq0 x hx hz) with hxa | hxb
        · exact List.mem_cons.mpr (Or.inl hxa)
        · exact List.mem_cons_of_mem a (hroots q hq hq0 x
            (by simpa using List.rel_of_pairwise_cons hb hxb) hz)
      · rw [compressSignTableAux, hpiv]
        refine ⟨row.take base.length, _, ?_, hrow, hC⟩
        simpa [evalSignRow] using hs.symm

/-- Exact rows for a finite subdivision of an interval. -/
def RowsBefore (P : List R[X]) (hi : Option R) (lo : Option R) :
    List R → List (List SignType) → Prop
  | [], M => ∃ row, M = [row] ∧ RowOn P lo hi row
  | a :: b, M => ∃ row tail,
      M = row :: evalSignRow P a :: tail ∧ RowOn P lo (some a) row ∧
      RowsBefore P hi (some a) b tail

/-- Insertion realizes the emitted rows in their exact canonical order. -/
theorem extendIntervalSigns_ordered (p : R[X]) (base : List R[X])
    {lo hi : Option R} {sL sR : SignType}
    (hL : IsLeftEndpointSign p lo sL) (hR : IsRightEndpointSign p hi sR)
    (hne : (SignCell.interval lo hi).carrier.Nonempty)
    (hd : ∀ x ∈ (SignCell.interval lo hi).carrier, p.derivative.eval x ≠ 0)
    (row : List SignType) (hrow : RowOn base lo hi row) :
    ∃ c : List R, c.Pairwise (· < ·) ∧ Above lo c ∧
      (∀ x ∈ c, ∀ u ∈ hi, x < u) ∧
      (∀ x ∈ (SignCell.interval lo hi).carrier, p.eval x = 0 → x ∈ c) ∧
      RowsBefore (p :: base) hi lo c (extendIntervalSigns sL sR row) := by
  by_cases hopp : oppositeSigns sL sR = true
  · obtain ⟨c, hc, hpc⟩ := (exists_root_iff_oppositeSigns_interval p hL hR hne hd).mpr hopp
    refine ⟨[c], by simp, ?_, ?_, ?_, ?_⟩
    · intro l hl x hx
      simpa only [List.mem_singleton.mp hx] using hc.1 l hl
    · intro x hx u hu
      simpa only [List.mem_singleton.mp hx] using hc.2 u hu
    · intro x hx hpx
      exact List.mem_singleton.mpr
        (eq_of_roots_of_derivative_ne_zero_interval p hd hx hc hpx hpc)
    · have hsL : sL ≠ 0 := by
        intro hs
        simp [hs, oppositeSigns] at hopp
      refine ⟨sL :: row, [sR :: row], ?_, ?_, sR :: row, rfl, ?_⟩
      · simpa [extendIntervalSigns, hopp, evalSignRow, hpc] using (hrow c hc).symm
      · intro x hx
        have hx' : x ∈ (SignCell.interval lo hi).carrier :=
          ⟨hx.1, fun u hu => (hx.2 c (by simp)).trans (hc.2 u hu)⟩
        exact congrArg₂ List.cons
          (sign_eval_left_of_root_interval p hL hsL hd hc hpc hx' (hx.2 c (by simp)))
          (hrow x hx')
      · intro x hx
        have hx' : x ∈ (SignCell.interval lo hi).carrier :=
          ⟨fun l hl => (hc.1 l hl).trans (hx.1 c (by simp)), hx.2⟩
        exact congrArg₂ List.cons
          (sign_eval_right_of_root_interval p hR hd hc hpc hx' (hx.1 c (by simp)))
          (hrow x hx')
  · have hf : oppositeSigns sL sR = false := Bool.eq_false_iff.mpr hopp
    refine ⟨[], by simp, by simp [Above], by simp, ?_, ?_⟩
    · intro x hx hpx
      exact (hopp ((exists_root_iff_oppositeSigns_interval p hL hR hne hd).mp
        ⟨x, hx, hpx⟩)).elim
    · refine ⟨(if sL ≠ 0 then sL else sR) :: row,
        by simp [extendIntervalSigns, hf], ?_⟩
      intro x hx
      exact congrArg₂ List.cons
        (sign_eval_of_not_oppositeSigns_interval p hL hR hd hf hx) (hrow x hx)

/-- Concatenating subdivisions keeps their shared finite endpoint exactly once. -/
theorem RowsBefore.append_point {P : List R[X]} {lo : Option R} {a : R}
    {c d : List R} {N M : List (List SignType)}
    (hN : RowsBefore P (some a) lo c N) (hM : RowsBefore P none (some a) d M) :
    RowsBefore P none lo (c ++ a :: d) (N ++ evalSignRow P a :: M) := by
  induction c generalizing lo N with
  | nil =>
    obtain ⟨row, rfl, hrow⟩ := hN
    exact ⟨row, M, rfl, hrow, hM⟩
  | cons x c ih =>
    obtain ⟨row, tail, rfl, hrow, ht⟩ := hN
    exact ⟨row, tail ++ evalSignRow P a :: M, rfl, hrow, ih ht⟩

/-- The global insertion pass preserves the exact ordered cell rows. -/
theorem extendCompressedSigns_correct (p : R[X]) (base : List R[X])
    (hdp : p.derivative ∈ base) (hd : p.derivative ≠ 0)
    (lo : Option R) (b : List R) (C : List CompressedSignRow) (sL : SignType)
    (hL : IsLeftEndpointSign p lo sL)
    (hb : b.Pairwise (· < ·)) (hl : Above lo b) (hr : RootsAbove base lo b)
    (hC : CompressedRows p base lo b C) :
    ∃ d, d.Pairwise (· < ·) ∧ Above lo d ∧ RootsAbove (p :: base) lo d ∧
      RowsBefore (p :: base) none lo d
        (extendCompressedSigns (sign p.leadingCoeff) sL C) := by
  induction b generalizing lo C sL with
  | nil =>
    obtain ⟨row, rfl, hrow⟩ := hC
    obtain ⟨d, hd', hl', _, hroots, hrows⟩ := extendIntervalSigns_ordered p base hL
      (isRightEndpointSign_atTop p)
      (canonicalCellsFrom_nonempty lo [] hb hl _ (by simp [canonicalCellsFrom]))
      (hr.first hb _ hdp hd) row hrow
    refine ⟨d, hd', hl', ?_, hrows⟩
    intro q hq hq0 x hx hz
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hroots x ⟨hx, by simp⟩ hz
    · exact (List.not_mem_nil (hr q hq hq0 x hx hz)).elim
  | cons a b ih =>
    obtain ⟨row, tail, rfl, hrow, htail⟩ := hC
    have hr' : RootsAbove base (some a) b := fun q hq hq0 x hx hz =>
      (List.mem_cons.mp (hr q hq hq0 x
        (fun l hl' => (hl l hl' a (by simp)).trans (hx a (by simp))) hz)).resolve_left
        (ne_of_gt (hx a (by simp)))
    obtain ⟨d, hd', hld, hrd, hMd⟩ := ih (some a) tail (sign (p.eval a)) rfl hb.tail
      (fun l hl' x hx => by cases Option.some.inj hl'; exact List.rel_of_pairwise_cons hb hx)
      hr' htail
    obtain ⟨c, hc, hlc, hca, hrc, hMc⟩ := extendIntervalSigns_ordered p base hL
      (show IsRightEndpointSign p (some a) (sign (p.eval a)) from rfl)
      (canonicalCellsFrom_nonempty lo (a :: b) hb hl _ (by simp [canonicalCellsFrom]))
      (hr.first hb _ hdp hd) row hrow
    refine ⟨c ++ a :: d, ?_, ?_, ?_, hMc.append_point hMd⟩
    · simp only [List.pairwise_append, List.pairwise_cons]
      exact ⟨hc, ⟨fun x hx => hld a (by simp) x hx, hd'⟩,
        fun x hx y hy => (List.mem_cons.mp hy).elim
          (fun hya => hya ▸ hca x hx a (by simp))
          (fun hyd => (hca x hx a (by simp)).trans (hld a (by simp) y hyd))⟩
    · intro l hl' x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hlc l hl' x hx
      · rcases List.mem_cons.mp hx with hxa | hx
        · exact hxa ▸ hl l hl' a (by simp)
        · exact (hl l hl' a (by simp)).trans (hld a (by simp) x hx)
    · intro q hq hq0 x hx hz
      rcases lt_trichotomy x a with hxa | rfl | hax
      · apply List.mem_append_left
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hrc x ⟨hx, by simpa using hxa⟩ hz
        · exact (hr.first hb q hq hq0 x ⟨hx, by simpa using hxa⟩ hz).elim
      · exact List.mem_append_right c (by simp)
      · exact List.mem_append_right c (List.mem_cons_of_mem a
          (hrd q hq hq0 x (by simpa using hax) hz))

/-- Convert exact canonical rows into the input certificate for compression. -/
theorem compressionRows_of_canonical (base rem : List R[X]) (lo : Option R)
    (b : List R) (M : List (List SignType))
    (hM : List.Forall₂ (fun c row => ∀ x ∈ c.carrier,
      evalSignRow (base ++ rem) x = row) (canonicalCellsFrom lo b) M) :
    ∃ row rest, M = row :: rest ∧ CompressionRows base rem lo b row rest := by
  induction b generalizing lo M with
  | nil =>
    cases hM with
    | cons hrow ht =>
      cases ht
      refine ⟨_, [], rfl, rfl, ?_⟩
      intro x hx
      simpa [evalSignRow] using congrArg (List.take base.length) (hrow x hx)
  | cons a b ih =>
    cases hM with
    | cons hrow ht =>
      cases ht with
      | cons hpoint ht =>
        obtain ⟨next, tail, rfl, htail⟩ := ih (some a) _ ht
        refine ⟨_, _, rfl, next, tail, ?_, ?_, htail⟩
        · exact congrArg (fun row => row :: next :: tail) (hpoint a rfl).symm
        · intro x hx
          simpa [evalSignRow] using congrArg (List.take base.length) (hrow x hx)

/-- Recursive row certificates are exact canonical-cell row certificates. -/
theorem RowsBefore.canonical {P : List R[X]} {lo : Option R}
    {b : List R} {M : List (List SignType)} (h : RowsBefore P none lo b M) :
    List.Forall₂ (fun c row => ∀ x ∈ c.carrier, evalSignRow P x = row)
      (canonicalCellsFrom lo b) M := by
  induction b generalizing lo M with
  | nil =>
    obtain ⟨row, rfl, hrow⟩ := h
    exact .cons hrow .nil
  | cons a b ih =>
    obtain ⟨row, tail, rfl, hrow, ht⟩ := h
    exact .cons hrow (.cons (fun x hx => hx ▸ rfl) (ih ht))

/-- Reading exact cell rows at any canonical samples recovers the whole table. -/
theorem canonical_rows_eq_map {P : List R[X]} {C : List (SignCell R)}
    {M : List (List SignType)}
    (h : List.Forall₂ (fun c row => ∀ x ∈ c.carrier, evalSignRow P x = row) C M)
    (f : SignCell R → R) (hf : ∀ c ∈ C, f c ∈ c.carrier) :
    M = C.map (fun c => evalSignRow P (f c)) := by
  induction h with
  | nil => rfl
  | @cons c row C M hrow ht ih =>
    exact congrArg₂ List.cons (hrow (f c) (hf c (by simp))).symm
      (ih (fun d hd => hf d (by simp [hd])))

/-- Exact canonical rows and root coverage imply the ordered-table invariant. -/
theorem isOrderedSignTable_of_canonical {P : List R[X]} {b : List R}
    {M : List (List SignType)} (hb : b.Pairwise (· < ·))
    (hr : RootsAbove P none b)
    (hM : List.Forall₂ (fun c row => ∀ x ∈ c.carrier, evalSignRow P x = row)
      (canonicalCells b) M) : IsOrderedSignTable P M := by
  classical
  let Q : List R[X] := b.map (fun a => X - C a)
  have hQ : signRoots Q = b.toFinset := by
    ext x
    simp [Q, signRoots, sub_eq_zero, X_ne_C]
  have hcover : ∀ x : R, ∃ y ∈ signSamples Q,
      boundarySignature (signRoots Q) y = boundarySignature (signRoots Q) x :=
    fun x => ⟨cellRepresentative Q (rootSignature Q x),
      cellRepresentative_mem_signSamples Q _ ⟨x, rfl⟩,
      rootSignature_cellRepresentative Q _ ⟨x, rfl⟩⟩
  have hinj : ∀ x ∈ signSamples Q, ∀ y ∈ signSamples Q,
      boundarySignature (signRoots Q) x = boundarySignature (signRoots Q) y → x = y :=
    fun _ hx _ hy h => eq_of_mem_signSamples_of_rootSignature_eq Q hx hy h
  have hsort : (signRoots Q).sort (· ≤ ·) = b := by
    rw [hQ]
    exact (List.toFinset_sort (· ≤ ·) hb.nodup).mpr (hb.imp (fun h => h.le))
  obtain ⟨f, hf, hS⟩ := boundary_samples_eq_canonical _ _ hcover hinj
  rw [hsort] at hf hS
  refine ⟨signRoots Q, signSamples Q, ?_, hcover, hinj, ?_⟩
  · intro x hx
    rw [hQ, List.mem_toFinset]
    simp only [signRoots, Finset.mem_biUnion, List.mem_toFinset,
      Multiset.mem_toFinset] at hx
    obtain ⟨q, hq, hx⟩ := hx
    exact hr q hq (by intro he; subst q; simp at hx) x (by simp)
      (Polynomial.isRoot_of_mem_roots hx)
  · rw [hS, List.map_map]
    exact canonical_rows_eq_map hM f (fun c hc => (hf c hc).2)

/-- Global compression: exact extracted signs, strictly ordered boundaries,
and coverage of every nonzero base polynomial's roots. -/
theorem compressSignTable_correct (p : R[X]) (base rem : List R[X])
    (hlen : rem.length = base.length)
    (hrem : ∀ (j : ℕ) (hj : j < base.length) (x : R),
      base[j]'hj ≠ 0 → (base[j]'hj).eval x = 0 →
        sign (p.eval x) = sign ((rem[j]'(hlen ▸ hj)).eval x))
    (M : List (List SignType)) (hM : IsOrderedSignTable (base ++ rem) M) :
    ∃ b, b.Pairwise (· < ·) ∧ RootsAbove base none b ∧
      CompressedRows p base none b (compressSignTable base.length M) := by
  classical
  obtain ⟨B, S, hB, hcover, hinj, rfl⟩ := hM
  obtain ⟨f, hf, hsort⟩ := boundary_samples_eq_canonical B S hcover hinj
  let b := B.sort (· ≤ ·)
  have hb : b.Pairwise (· < ·) := B.sortedLT_sort.pairwise
  change ∀ c ∈ canonicalCells b, f c ∈ S ∧ f c ∈ c.carrier at hf
  change S.sort (· ≤ ·) = (canonicalCells b).map f at hsort
  have hrfull : RootsAbove (base ++ rem) none b := fun q hq hq0 x _ hz =>
    (Finset.mem_sort _).mpr (hB (mem_signRoots hq hq0 hz))
  have hr : RootsAbove base none b := fun q hq =>
    hrfull q (List.mem_append_left rem hq)
  have hrows : List.Forall₂ (fun c row => ∀ x ∈ c.carrier,
      evalSignRow (base ++ rem) x = row) (canonicalCells b)
      ((S.sort (· ≤ ·)).map (evalSignRow (base ++ rem))) := by
    rw [hsort, List.map_map]
    apply List.forall₂_map_right_iff.mpr
    apply List.forall₂_same.mpr
    intro c hc x hx
    exact canonicalCells_eval_signs (base ++ rem) b hb
      (fun q hq hq0 x hz => hrfull q hq hq0 x (by simp) hz) hc hx (hf c hc).2
  obtain ⟨row, rest, heq, hinput⟩ := compressionRows_of_canonical base rem none b _ hrows
  let t := f (.interval none b.head?)
  have htcell : t ∈ (SignCell.interval none b.head?).carrier :=
    (hf _ (by cases b <;> simp [canonicalCells, canonicalCellsFrom])).2
  have hfirst : row = evalSignRow (base ++ rem) t := by
    rw [hsort, List.map_map] at heq
    cases hb' : b with
    | nil => simpa [t, hb', canonicalCells, canonicalCellsFrom] using
        (congrArg List.head? heq).symm
    | cons a b => simpa [t, hb', canonicalCells, canonicalCellsFrom] using
        (congrArg List.head? heq).symm
  obtain ⟨b', hsub, hroots, hC⟩ := compressSignTableAux_correct p base rem hlen hrem t
    (fun q hq hq0 => hr.first hb q hq hq0 t htcell) none b row rest hb
    (by simp [Above]) hr hinput
  refine ⟨b', hb.sublist hsub, hroots, ?_⟩
  change CompressedRows p base none b'
    (compressSignTable base.length ((S.sort (· ≤ ·)).map (evalSignRow (base ++ rem))))
  rw [heq, compressSignTable]
  simpa only [hfirst] using hC

/-- Extend an ordered sign table by a positive-degree polynomial, using signs
of its remainders at the retained base roots. The derivative column is removed
after insertion; all rows and their canonical order are retained. -/
theorem isOrderedSignTable_extendSignMatrix_of_nonzero
    {R : Type*} [Field R] [IsRealClosed R]
    (p : R[X]) (Q₀ R_list : List (R[X])) (M_Q : List (List SignType))
    (hd : 1 ≤ p.natDegree)
    (hlc : SignType.sign p.leadingCoeff ≠ 0)
    (hlen : R_list.length = (p.derivative :: Q₀).length)
    (hrem : ∀ (j : ℕ) (hj : j < (p.derivative :: Q₀).length) (x : R),
      (p.derivative :: Q₀)[j]'hj ≠ 0 →
      ((p.derivative :: Q₀)[j]'hj).eval x = 0 →
        SignType.sign (p.eval x) = SignType.sign ((R_list[j]'(hlen ▸ hj)).eval x))
    (hMQ : IsOrderedSignTable ((p.derivative :: Q₀) ++ R_list) M_Q) :
    IsOrderedSignTable (p :: Q₀)
      (extendSignMatrix p.natDegree (SignType.sign p.leadingCoeff) Q₀.length M_Q) := by
  -- Retained for the uniform Stage 5B interface; positive degree already implies it.
  have _ := hlc
  obtain ⟨b, hb, hr, hC⟩ := compressSignTable_correct p (p.derivative :: Q₀)
    R_list hlen hrem M_Q hMQ
  obtain ⟨d, hd', _, hroots, hrows⟩ := extendCompressedSigns_correct p (p.derivative :: Q₀)
    (by simp) (derivative_ne_zero_of_pos_natDegree p hd) none b _ _
    (isLeftEndpointSign_atBot p) hb (by simp [Above]) hr hC
  have hpre := isOrderedSignTable_of_canonical hd' hroots hrows.canonical
  apply hpre.project (signRoots_mono (by intro q hq; simp only [List.mem_cons] at hq ⊢; tauto))
    (fun row => row.take 1 ++ row.drop 2)
  intro x
  simp

/-- Compatibility form requiring remainder signs even for zero columns. -/
theorem isOrderedSignTable_extendSignMatrix
    {R : Type*} [Field R] [IsRealClosed R]
    (p : R[X]) (Q₀ R_list : List (R[X])) (M_Q : List (List SignType))
    (hd : 1 ≤ p.natDegree)
    (hlc : SignType.sign p.leadingCoeff ≠ 0)
    (hlen : R_list.length = (p.derivative :: Q₀).length)
    (hrem : ∀ (j : ℕ) (hj : j < (p.derivative :: Q₀).length) (x : R),
      ((p.derivative :: Q₀)[j]'hj).eval x = 0 →
        SignType.sign (p.eval x) = SignType.sign ((R_list[j]'(hlen ▸ hj)).eval x))
    (hMQ : IsOrderedSignTable ((p.derivative :: Q₀) ++ R_list) M_Q) :
    IsOrderedSignTable (p :: Q₀)
      (extendSignMatrix p.natDegree (SignType.sign p.leadingCoeff) Q₀.length M_Q) :=
  isOrderedSignTable_extendSignMatrix_of_nonzero p Q₀ R_list M_Q hd hlc hlen
    (fun j hj x _ => hrem j hj x) hMQ

end TensorRankCore.RealClosed
