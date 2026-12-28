module

public import TensorRankCore.ForMathlib.RealClosed.CohenHormander
public import TensorRankCore.ForMathlib.RealClosed.ExtendSignMatrix
public import Mathlib.Algebra.Polynomial.EraseLead

/-!
# Specialization-aware Cohen–Hörmander enumeration

Leading-coefficient case splits preserve specialization while a lexicographic
degree measure drives sign-matrix extension. The resulting enumerator proves
unconditional quantifier elimination over real-closed fields in every universe.
-/

@[expose] public section

noncomputable section

namespace TensorRankCore.RealClosed

open Polynomial SignType

attribute [local instance 100] Classical.propDecidable
attribute [local instance] linearOrder isStrictOrderedRing

/-- Degree weight that distinguishes zero from a nonzero constant. -/
def caseDegreeWeight {A : Type*} [Semiring A] (p : A[X]) : ℕ :=
  if p = 0 then 0 else p.natDegree + 1

@[simp] theorem caseDegreeWeight_zero {A : Type*} [Semiring A] :
    caseDegreeWeight (0 : A[X]) = 0 := by
  simp [caseDegreeWeight]

/-- Erasing a leading term decreases weight, including for constant polynomials. -/
theorem caseDegreeWeight_eraseLead_lt {A : Type*} [Semiring A]
    (p : A[X]) (hp : p ≠ 0) :
    caseDegreeWeight p.eraseLead < caseDegreeWeight p := by
  by_cases he : p.eraseLead = 0
  · simp [he, caseDegreeWeight, hp]
  · have hd := natDegree_lt_natDegree he (degree_eraseLead_lt hp)
    simp only [caseDegreeWeight, ite_eq_right hp, ite_eq_right he]
    omega

/-- Leading-term erasure commutes with a specialization that kills that term. -/
theorem map_eraseLead_of_leadingCoeff_eq_zero
    {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B) (p : A[X])
    (hc : f p.leadingCoeff = 0) : p.eraseLead.map f = p.map f := by
  have h := congrArg (Polynomial.map f) (eraseLead_add_C_mul_X_pow p)
  simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, hc, C_0, zero_mul, add_zero] using h

/-- A constant divisor contributes a dummy zero remainder. -/
def caseRemainder {A : Type*} [CommRing A] (p q : A[X]) : A[X] :=
  if 1 ≤ q.natDegree then posPseudoRem p q else 0

@[simp] theorem caseRemainder_of_natDegree_eq_zero
    {A : Type*} [CommRing A] (p q : A[X]) (hq : q.natDegree = 0) :
    caseRemainder p q = 0 := by
  simp [caseRemainder, hq]

/-- Every guarded remainder has degree below a positive common degree bound. -/
theorem natDegree_caseRemainder_lt {A : Type*} [CommRing A] [IsDomain A]
    (p q : A[X]) {d : ℕ} (hd : 1 ≤ d) (hq : q.natDegree ≤ d) :
    (caseRemainder p q).natDegree < d := by
  unfold caseRemainder
  split
  · rename_i hpos
    rcases natDegree_posPseudoRem_lt p q hpos with hz | hlt
    · simp [hz]; omega
    · exact hlt.trans_le hq
  · simpa using (show 0 < d by omega)

/-- A nonzero specialized leading coefficient makes dummy remainders harmless:
a nonzero constant has no roots. -/
theorem sign_eval_caseRemainder_map
    {A R : Type*} [CommRing A] [Field R] [IsRealClosed R]
    (f : A →+* R) (p q : A[X]) (hq : f q.leadingCoeff ≠ 0)
    (x : R) (hx : (q.map f).eval x = 0) :
    sign ((p.map f).eval x) = sign (((caseRemainder p q).map f).eval x) := by
  unfold caseRemainder
  split
  · exact sign_eval_posPseudoRem_map f p q hq x hx
  · rename_i hdeg
    have hd : q.natDegree = 0 := by omega
    have he : q = C q.leadingCoeff := by
      simpa only [leadingCoeff, hd] using eq_C_of_natDegree_eq_zero hd
    have hx' : (q.map f).eval x = f q.leadingCoeff := by
      conv_lhs => rw [he]
      simp only [map_C, eval_C]
    have hz : f q.leadingCoeff = 0 := hx'.symm.trans hx
    exact (hq hz).elim

/-- Leading coefficients of derivatives remain nonzero under a degree-preserving
specialization in characteristic zero. -/
theorem map_leadingCoeff_derivative_ne_zero
    {A R : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Field R] [CharZero R] (f : A →+* R) (p : A[X])
    (hd : 1 ≤ p.natDegree) (hc : f p.leadingCoeff ≠ 0) :
    f p.derivative.leadingCoeff ≠ 0 := by
  rw [leadingCoeff_derivative, map_mul, map_natCast]
  exact mul_ne_zero hc (Nat.cast_ne_zero.mpr (by omega))

/-- All remainders in the recursive family are strictly below the chosen pivot. -/
theorem caseRemainderList_degree
    {A : Type*} [CommRing A] [IsDomain A] (p : A[X]) (Q : List A[X])
    {d : ℕ} (hd : 1 ≤ d) (hQ : ∀ q ∈ Q, q.natDegree ≤ d) :
    ∀ r ∈ Q.map (caseRemainder p), r.natDegree < d := by
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  exact natDegree_caseRemainder_lt p q hd (hQ q hq)

/-- Branch on the first leading coefficient that survives specialization.
Each result stores its guard, the reduced polynomial, and its leading sign. -/
def leadingCases {n : ℕ} (q : Polynomial (PolyTerm n)) :
    List (Formula n × Polynomial (PolyTerm n) × SignType) :=
  if _hq : q = 0 then [(Formula.top, 0, 0)] else
    (Formula.lt0 q.leadingCoeff, q, -1) ::
    (Formula.lt0 (-q.leadingCoeff), q, 1) ::
    ((leadingCases q.eraseLead).map (fun c =>
      (Formula.and (Formula.eq0 q.leadingCoeff) c.1, c.2)))
termination_by caseDegreeWeight q
decreasing_by exact caseDegreeWeight_eraseLead_lt q _hq

/-- The leading-coefficient branches have quantifier-free guards. -/
theorem leadingCases_qf {n : ℕ} (q : Polynomial (PolyTerm n))
    (c) (hc : c ∈ leadingCases q) : Formula.IsQuantifierFree c.1 := by
  rw [leadingCases] at hc
  split at hc
  · simpa using (List.mem_singleton.mp hc ▸ Formula.isQuantifierFree_top)
  · simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · trivial
    · trivial
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      exact ⟨trivial, leadingCases_qf q.eraseLead b hb⟩
termination_by caseDegreeWeight q
decreasing_by exact caseDegreeWeight_eraseLead_lt q (by assumption)

/-- Every valuation satisfies one of the leading-coefficient guards. -/
theorem leadingCases_cover {R : Type*} [Field R] [IsRealClosed R]
    {n : ℕ} (q : Polynomial (PolyTerm n)) (v : Fin n → R) :
    ∃ c ∈ leadingCases q, Formula.Holds R v c.1 := by
  rw [leadingCases]
  split
  · exact ⟨(Formula.top, 0, 0), by simp, Formula.holds_top v⟩
  · rcases lt_trichotomy (Formula.eval v q.leadingCoeff) 0 with hn | hz | hp
    · refine ⟨(Formula.lt0 q.leadingCoeff, q, -1), by simp, ?_⟩
      change Formula.eval v q.leadingCoeff < 0
      exact hn
    · obtain ⟨c, hc, hv⟩ := leadingCases_cover q.eraseLead v
      exact ⟨(Formula.and (Formula.eq0 q.leadingCoeff) c.1, c.2),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨c, hc, rfl⟩)), hz, hv⟩
    · refine ⟨(Formula.lt0 (-q.leadingCoeff), q, 1),
        List.mem_cons_of_mem _ (List.mem_cons_self), ?_⟩
      change Formula.eval v (-q.leadingCoeff) < 0
      simpa only [Formula.eval, MvPolynomial.eval₂_neg, neg_lt_zero] using hp
termination_by caseDegreeWeight q
decreasing_by exact caseDegreeWeight_eraseLead_lt q (by assumption)

/-- A satisfied guard preserves the specialized polynomial and fixes the sign of
its first surviving leading coefficient. This holds in every field universe. -/
theorem leadingCases_sound {R : Type*} [Field R] [IsRealClosed R]
    {n : ℕ} (q : Polynomial (PolyTerm n))
    (c : Formula n × Polynomial (PolyTerm n) × SignType)
    (hc : c ∈ leadingCases q) (v : Fin n → R)
    (hv : Formula.Holds R v c.1) :
    c.2.1.map (coefficientEval v) = q.map (coefficientEval v) ∧
      (c.2.1 = 0 ∨ coefficientEval v c.2.1.leadingCoeff ≠ 0) ∧
      sign (coefficientEval v c.2.1.leadingCoeff) = c.2.2 := by
  rw [leadingCases] at hc
  split at hc
  · rename_i hq
    obtain rfl := List.mem_singleton.mp hc
    simp [hq]
  · simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · have hn : coefficientEval v q.leadingCoeff < 0 := hv
      exact ⟨rfl, Or.inr (ne_of_lt hn), sign_neg hn⟩
    · have hp : 0 < coefficientEval v q.leadingCoeff := by
        change Formula.eval v (-q.leadingCoeff) < 0 at hv
        change 0 < Formula.eval v q.leadingCoeff
        simpa only [Formula.eval, MvPolynomial.eval₂_neg, neg_lt_zero] using hv
      exact ⟨rfl, Or.inr (ne_of_gt hp), sign_pos hp⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hz, hv⟩ := hv
      obtain ⟨he, hs⟩ := leadingCases_sound q.eraseLead b hb v hv
      exact ⟨he.trans (map_eraseLead_of_leadingCoeff_eq_zero _ q hz), hs⟩
termination_by caseDegreeWeight q
decreasing_by exact caseDegreeWeight_eraseLead_lt q (by assumption)

/-- The degree-zero leaf has one interval row and no boundary points. -/
theorem isOrderedSignTable_constants {R : Type*} [Field R] [IsRealClosed R]
    (P : List R[X]) (hP : ∀ q ∈ P, q.natDegree = 0) :
    IsOrderedSignTable P [P.map (fun q => sign q.leadingCoeff)] := by
  have heval (q : R[X]) (hq : q ∈ P) (x : R) : q.eval x = q.leadingCoeff := by
    have he : q = C q.leadingCoeff := by
      simpa only [leadingCoeff, hP q hq] using eq_C_of_natDegree_eq_zero (hP q hq)
    conv_lhs => rw [he]
    simp only [eval_C]
  apply isOrderedSignTable_of_canonical (b := []) (by simp)
  · intro q hq hq0 x _ hx
    exact (leadingCoeff_ne_zero.mpr hq0 ((heval q hq x).symm.trans hx)).elim
  · apply List.Forall₂.cons ?_ List.Forall₂.nil
    intro x _
    exact List.map_congr_left (fun q hq => congrArg sign (heval q hq x))

/-- Specialization-aware extension with guarded constant remainders. The
nonvanishing condition is required only for nonzero specialized base columns. -/
theorem isOrderedSignTable_extendSignMatrix_map
    {A R : Type*} [CommRing A] [Field R] [IsRealClosed R]
    (f : A →+* R) (p : A[X]) (Q₀ : List A[X]) (M : List (List SignType))
    (hd : 1 ≤ p.natDegree) (hc : f p.leadingCoeff ≠ 0)
    (hfixed : ∀ q ∈ p.derivative :: Q₀,
      q.map f ≠ 0 → f q.leadingCoeff ≠ 0)
    (hM : IsOrderedSignTable
      (((p.derivative :: Q₀) ++ (p.derivative :: Q₀).map (caseRemainder p)).map
        (Polynomial.map f)) M) :
    IsOrderedSignTable ((p :: Q₀).map (Polynomial.map f))
      (extendSignMatrix p.natDegree (sign (f p.leadingCoeff)) Q₀.length M) := by
  let B := p.derivative :: Q₀
  let rem := B.map (caseRemainder p)
  have hbase : B.map (Polynomial.map f) = (p.map f).derivative :: Q₀.map
      (Polynomial.map f) := by simp [B, Polynomial.derivative_map]
  have hlen : (rem.map (Polynomial.map f)).length =
      (B.map (Polynomial.map f)).length := by simp [rem]
  have hrem : ∀ (j : ℕ) (hj : j < (B.map (Polynomial.map f)).length) (x : R),
      ((B.map (Polynomial.map f))[j]'hj) ≠ 0 →
      ((B.map (Polynomial.map f))[j]'hj).eval x = 0 →
      sign ((p.map f).eval x) =
        sign (((rem.map (Polynomial.map f))[j]'(hlen ▸ hj)).eval x) := by
    intro j hj x hq hx
    simp only [List.getElem_map, rem] at hq hx ⊢
    have hjB : j < B.length := by simpa using hj
    have hmem : B[j] ∈ p.derivative :: Q₀ := List.getElem_mem hjB
    exact sign_eval_caseRemainder_map f p _ (hfixed _ hmem hq) x hx
  have hdmap := natDegree_map_of_leadingCoeff_ne_zero f hc
  have hlcmap := leadingCoeff_map_of_leadingCoeff_ne_zero f hc
  have hout := isOrderedSignTable_extendSignMatrix_of_nonzero (p.map f)
    (Q₀.map (Polynomial.map f)) (rem.map (Polynomial.map f)) M
    (by rwa [hdmap]) (by simpa only [hlcmap, ne_eq, sign_eq_zero_iff] using hc)
    (by simpa only [hbase] using hlen)
    (by simpa only [hbase] using hrem)
    (by simpa only [List.map_append, List.map_cons, ← Polynomial.derivative_map,
      rem, B] using hM)
  simpa only [List.map_cons, List.length_map, hdmap, hlcmap] using hout

/-- Leading branches never increase the syntactic degree. -/
theorem leadingCases_degree_le {n : ℕ} (q : Polynomial (PolyTerm n))
    (c) (hc : c ∈ leadingCases q) : c.2.1.natDegree ≤ q.natDegree := by
  rw [leadingCases] at hc
  split at hc
  · obtain rfl := List.mem_singleton.mp hc
    simp
  · simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · exact le_rfl
    · exact le_rfl
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      exact (leadingCases_degree_le q.eraseLead b hb).trans eraseLead_natDegree_le_aux
termination_by caseDegreeWeight q
decreasing_by exact caseDegreeWeight_eraseLead_lt q (by assumption)

/-- Simultaneous leading-coefficient specialization, in the original column order. -/
def leadingCasesList {n : ℕ} : List (Polynomial (PolyTerm n)) →
    List (Formula n × List (Polynomial (PolyTerm n) × SignType))
  | [] => [(Formula.top, [])]
  | q :: qs => (leadingCases q).flatMap fun c =>
      (leadingCasesList qs).map fun b => (.and c.1 b.1, c.2 :: b.2)

theorem leadingCasesList_qf {n : ℕ} (P : List (Polynomial (PolyTerm n)))
    (c) (hc : c ∈ leadingCasesList P) : Formula.IsQuantifierFree c.1 := by
  induction P generalizing c with
  | nil =>
    obtain rfl := List.mem_singleton.mp hc
    exact Formula.isQuantifierFree_top
  | cons q qs ih =>
    obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    exact ⟨leadingCases_qf q a ha, ih b hb⟩

theorem leadingCasesList_cover {R : Type*} [Field R] [IsRealClosed R]
    {n : ℕ} (P : List (Polynomial (PolyTerm n))) (v : Fin n → R) :
    ∃ c ∈ leadingCasesList P, Formula.Holds R v c.1 := by
  induction P with
  | nil => exact ⟨_, List.mem_cons_self, Formula.holds_top v⟩
  | cons q qs ih =>
    obtain ⟨a, ha, hva⟩ := leadingCases_cover q v
    obtain ⟨b, hb, hvb⟩ := ih
    exact ⟨_, List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩,
      hva, hvb⟩

theorem leadingCasesList_degree_le {n : ℕ} (P : List (Polynomial (PolyTerm n)))
    (c) (hc : c ∈ leadingCasesList P) :
    List.Forall₂ (fun a (q : Polynomial (PolyTerm n)) => a.1.natDegree ≤ q.natDegree)
      c.2 P := by
  induction P generalizing c with
  | nil =>
    obtain rfl := List.mem_singleton.mp hc
    exact .nil
  | cons q qs ih =>
    obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    exact .cons (leadingCases_degree_le q a ha) (ih b hb)

theorem leadingCasesList_sound {R : Type*} [Field R] [IsRealClosed R]
    {n : ℕ} (P : List (Polynomial (PolyTerm n)))
    (c) (hc : c ∈ leadingCasesList P) (v : Fin n → R)
    (hv : Formula.Holds R v c.1) :
    List.Forall₂ (fun a q => a.1.map (coefficientEval v) = q.map (coefficientEval v) ∧
      (a.1 = 0 ∨ coefficientEval v a.1.leadingCoeff ≠ 0) ∧
      sign (coefficientEval v a.1.leadingCoeff) = a.2) c.2 P := by
  induction P generalizing c with
  | nil =>
    obtain rfl := List.mem_singleton.mp hc
    exact .nil
  | cons q qs ih =>
    obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    exact .cons (leadingCases_sound q a ha v hv.1) (ih b hb hv.2)

/-- Maximum syntactic degree of a polynomial family. -/
def maxDeg {A : Type*} [Semiring A] (P : List A[X]) : ℕ :=
  P.foldr (fun q m => max q.natDegree m) 0

/-- Number of columns attaining the maximum syntactic degree. -/
def countMaxDeg {A : Type*} [Semiring A] (P : List A[X]) : ℕ :=
  P.countP (fun q => q.natDegree == maxDeg P)

private theorem maxDeg_le {A : Type*} [Semiring A] (P : List A[X]) (d : ℕ) :
    maxDeg P ≤ d ↔ ∀ q ∈ P, q.natDegree ≤ d := by
  induction P with
  | nil => simp [maxDeg]
  | cons q P ih => simp [maxDeg, max_le_iff, ← ih]

private theorem degree_le_maxDeg {A : Type*} [Semiring A]
    {P : List A[X]} {q : A[X]} (hq : q ∈ P) : q.natDegree ≤ maxDeg P :=
  (maxDeg_le P _).mp le_rfl q hq

theorem maxDeg_mem {A : Type*} [Semiring A]
    (P : List A[X]) (h : 0 < maxDeg P) : ∃ q ∈ P, q.natDegree = maxDeg P := by
  induction P with
  | nil => simp [maxDeg] at h
  | cons q P ih =>
    by_cases hq : maxDeg P ≤ q.natDegree
    · exact ⟨q, List.mem_cons_self, (max_eq_left hq).symm⟩
    · have hp : 0 < maxDeg P := by omega
      obtain ⟨p, hm, hd⟩ := ih hp
      exact ⟨p, List.mem_cons_of_mem _ hm, hd.trans (max_eq_right (by omega)).symm⟩

private theorem degree_count_mono {A : Type*} [Semiring A]
    {P Q : List A[X]} (h : List.Forall₂ (fun p q => p.natDegree ≤ q.natDegree) P Q)
    (d : ℕ) (hQ : ∀ q ∈ Q, q.natDegree ≤ d) :
    P.countP (fun p => p.natDegree == d) ≤ Q.countP (fun q => q.natDegree == d) := by
  induction h with
  | nil => simp
  | @cons p q P Q hp h ih =>
    have ht := ih (fun q hq => hQ q (List.mem_cons_of_mem _ hq))
    have hq := hQ q List.mem_cons_self
    simp only [List.countP_cons]
    split <;> split <;> simp_all only [beq_iff_eq] <;> omega

/-- Componentwise degree reduction weakly decreases the lexicographic measure. -/
theorem degreeMeasure_mono {A : Type*} [Semiring A]
    {P Q : List A[X]} (h : List.Forall₂ (fun p q => p.natDegree ≤ q.natDegree) P Q) :
    Prod.Lex (· < ·) (· < ·) (maxDeg P, countMaxDeg P) (maxDeg Q, countMaxDeg Q) ∨
      (maxDeg P, countMaxDeg P) = (maxDeg Q, countMaxDeg Q) := by
  have hm : maxDeg P ≤ maxDeg Q := by
    induction h with
    | nil => exact le_rfl
    | cons hp h ih => exact max_le_max hp ih
  by_cases he : maxDeg P = maxDeg Q
  · have hc := degree_count_mono h (maxDeg Q) ((maxDeg_le Q _).mp le_rfl)
    simp only [countMaxDeg, he] at hc ⊢
    rcases lt_or_eq_of_le hc with hc | hc
    · exact Or.inl (Prod.Lex.right _ hc)
    · exact Or.inr (Prod.ext rfl hc)
  · exact Or.inl (Prod.Lex.left _ _ (lt_of_le_of_ne hm he))

/-- Simultaneous leading specialization weakly decreases the recursion measure. -/
theorem leadingCasesList_measure_le {n : ℕ} (P : List (Polynomial (PolyTerm n)))
    (c) (hc : c ∈ leadingCasesList P) :
    Prod.Lex (· < ·) (· < ·) (maxDeg (c.2.map Prod.fst), countMaxDeg (c.2.map Prod.fst))
      (maxDeg P, countMaxDeg P) ∨
    (maxDeg (c.2.map Prod.fst), countMaxDeg (c.2.map Prod.fst)) =
      (maxDeg P, countMaxDeg P) := by
  apply degreeMeasure_mono
  exact List.forall₂_map_left_iff.mpr (leadingCasesList_degree_le P c hc)

private theorem pivot_measure_lt {A : Type*} [CommRing A] [IsDomain A]
    (L R : List A[X]) (p : A[X]) (hp : 0 < p.natDegree)
    (hm : maxDeg (L ++ p :: R) = p.natDegree) :
    let B := p.derivative :: (L ++ R)
    Prod.Lex (· < ·) (· < ·)
      (maxDeg (B ++ B.map (caseRemainder p)), countMaxDeg (B ++ B.map (caseRemainder p)))
      (maxDeg (L ++ p :: R), countMaxDeg (L ++ p :: R)) := by
  dsimp only
  let B := p.derivative :: (L ++ R)
  change Prod.Lex (· < ·) (· < ·)
    (maxDeg (B ++ B.map (caseRemainder p)), countMaxDeg (B ++ B.map (caseRemainder p)))
    (maxDeg (L ++ p :: R), countMaxDeg (L ++ p :: R))
  have hd : p.derivative.natDegree < p.natDegree := natDegree_derivative_lt hp.ne'
  have hLR : ∀ q ∈ L ++ R, q.natDegree ≤ p.natDegree := by
    intro q hq
    rw [← hm]
    apply degree_le_maxDeg
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_left _ hq
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
  have hB : ∀ q ∈ B, q.natDegree ≤ p.natDegree := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hd.le
    · exact hLR q hq
  have hrem := caseRemainderList_degree p B hp hB
  have hmax : maxDeg (B ++ B.map (caseRemainder p)) ≤ p.natDegree := by
    apply (maxDeg_le _ _).mpr
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hB q hq
    · exact (hrem q hq).le
  by_cases he : maxDeg (B ++ B.map (caseRemainder p)) = p.natDegree
  · have hzero : (B.map (caseRemainder p)).countP
        (fun q => q.natDegree == p.natDegree) = 0 := by
      apply List.countP_eq_zero.mpr
      intro q hq
      simpa only [beq_iff_eq] using (hrem q hq).ne
    have hc : countMaxDeg (B ++ B.map (caseRemainder p)) < countMaxDeg (L ++ p :: R) := by
      simp only [countMaxDeg, he, hm, List.countP_append, hzero, add_zero]
      simp only [B, List.countP_cons, List.countP_append, beq_self_eq_true, ↓reduceIte,
        show (p.derivative.natDegree == p.natDegree) = false from by simp [hd.ne],
        Bool.false_eq_true, ↓reduceIte]
      omega
    simpa only [hm, he] using (Prod.Lex.right p.natDegree hc)
  · exact Prod.Lex.left _ _ (by rw [hm]; omega)

structure LeadingPivot {n : ℕ} (F : List (Polynomial (PolyTerm n) × SignType)) where
  left : List (Polynomial (PolyTerm n) × SignType)
  column : Polynomial (PolyTerm n) × SignType
  right : List (Polynomial (PolyTerm n) × SignType)
  split : F = left ++ column :: right
  degree : column.1.natDegree = maxDeg (F.map Prod.fst)

/-- Split at the first column whose degree attains the positive maximum. -/
def choosePivot {n : ℕ} (F : List (Polynomial (PolyTerm n) × SignType))
    (h : maxDeg (F.map Prod.fst) ≠ 0) : LeadingPivot F := by
  let pred := fun a : Polynomial (PolyTerm n) × SignType =>
    a.1.natDegree == maxDeg (F.map Prod.fst)
  have hex : ∃ a ∈ F, pred a = true := by
    obtain ⟨p, hp, hd⟩ := maxDeg_mem (F.map Prod.fst) (Nat.pos_of_ne_zero h)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact ⟨a, ha, by simpa only [pred, beq_iff_eq] using hd⟩
  have hi : F.findIdx pred < F.length := List.findIdx_lt_length.mpr hex
  refine ⟨F.take (F.findIdx pred), F[F.findIdx pred], F.drop (F.findIdx pred + 1), ?_, ?_⟩
  · exact (List.take_append_drop (F.findIdx pred) F).symm.trans
      (congrArg (F.take (F.findIdx pred) ++ ·) (List.drop_eq_getElem_cons hi))
  · exact beq_iff_eq.mp (List.findIdx_getElem (w := hi))

def LeadingPivot.family {n : ℕ} {F} (t : LeadingPivot (n := n) F) :
    List (Polynomial (PolyTerm n)) :=
  let B := t.column.1.derivative :: ((t.left ++ t.right).map Prod.fst)
  B ++ B.map (caseRemainder t.column.1)

private theorem LeadingPivot.measure_lt {n : ℕ} {F} (t : LeadingPivot (n := n) F)
    (h : maxDeg (F.map Prod.fst) ≠ 0) :
    Prod.Lex (· < ·) (· < ·) (maxDeg t.family, countMaxDeg t.family)
      (maxDeg (F.map Prod.fst), countMaxDeg (F.map Prod.fst)) := by
  have hd := t.degree
  have hs := congrArg (List.map Prod.fst) t.split
  simp only [List.map_append, List.map_cons] at hs
  simpa only [LeadingPivot.family, List.map_append, hs] using
    (pivot_measure_lt (t.left.map Prod.fst) (t.right.map Prod.fst) t.column.1
      (by rw [hd]; exact Nat.pos_of_ne_zero h) (hs ▸ hd.symm))

private theorem LeadingPivot.measure_lt_original {n : ℕ} (P : List (Polynomial (PolyTerm n)))
    (c) (hc : c ∈ leadingCasesList P) (t : LeadingPivot c.2)
    (h : maxDeg (c.2.map Prod.fst) ≠ 0) :
    Prod.Lex (· < ·) (· < ·) (maxDeg t.family, countMaxDeg t.family)
      (maxDeg P, countMaxDeg P) := by
  rcases leadingCasesList_measure_le P c hc with hm | hm
  · exact Prod.Lex.trans (t.measure_lt h) hm
  · exact hm ▸ t.measure_lt h

/-- Restore a pivot column from the front to its original position. -/
def restorePivot (k : ℕ) (row : List SignType) : List SignType :=
  (row.drop 1).take k ++ row.take 1 ++ (row.drop 1).drop k

/-- Finite syntactic sign-matrix enumeration by lexicographic degree descent. -/
def signMatrixCases {n : ℕ} (P : List (Polynomial (PolyTerm n))) :
    List (Formula n × List (List SignType)) :=
  (leadingCasesList P).attach.flatMap fun ⟨c, _hc⟩ =>
    if h : maxDeg (c.2.map Prod.fst) = 0 then [(c.1, [c.2.map Prod.snd])]
    else
      let t := choosePivot c.2 h
      (signMatrixCases t.family).map fun b =>
        (.and c.1 b.1, (extendSignMatrix t.column.1.natDegree t.column.2
          (t.left ++ t.right).length b.2).map (restorePivot t.left.length))
termination_by (maxDeg P, countMaxDeg P)
decreasing_by exact LeadingPivot.measure_lt_original P c _hc _ h

theorem signMatrixCases_qf {n : ℕ} (P : List (Polynomial (PolyTerm n)))
    (b) (hb : b ∈ signMatrixCases P) : Formula.IsQuantifierFree b.1 := by
  rw [signMatrixCases] at hb
  obtain ⟨⟨c, hc⟩, _, hb⟩ := List.mem_flatMap.mp hb
  dsimp only at hb
  split at hb
  · obtain rfl := List.mem_singleton.mp hb
    exact leadingCasesList_qf P c hc
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact ⟨leadingCasesList_qf P c hc, signMatrixCases_qf _ a ha⟩
termination_by (maxDeg P, countMaxDeg P)
decreasing_by exact LeadingPivot.measure_lt_original P c hc _ (by assumption)

theorem signMatrixCases_cover {R : Type*} [Field R] [IsRealClosed R]
    {n : ℕ} (P : List (Polynomial (PolyTerm n))) (v : Fin n → R) :
    ∃ c ∈ signMatrixCases P, Formula.Holds R v c.1 := by
  obtain ⟨c, hc, hv⟩ := leadingCasesList_cover P v
  rw [signMatrixCases]
  by_cases h : maxDeg (c.2.map Prod.fst) = 0
  · refine ⟨(c.1, [c.2.map Prod.snd]), List.mem_flatMap.mpr
      ⟨⟨c, hc⟩, List.mem_attach _ _, ?_⟩, hv⟩
    simp only [dite_eq_left h, List.mem_singleton]
  · obtain ⟨a, ha, hva⟩ := signMatrixCases_cover (choosePivot c.2 h).family v
    let t := choosePivot c.2 h
    refine ⟨(.and c.1 a.1, (extendSignMatrix t.column.1.natDegree t.column.2
      (t.left ++ t.right).length a.2).map (restorePivot t.left.length)),
      List.mem_flatMap.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, ?_⟩, hv, hva⟩
    simp only [dite_eq_right h]
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
termination_by (maxDeg P, countMaxDeg P)
decreasing_by exact LeadingPivot.measure_lt_original P c hc _ h

private theorem leadingCasesList_sound_data {R : Type*} [Field R] [IsRealClosed R]
    {n : ℕ} (P : List (Polynomial (PolyTerm n)))
    (c) (hc : c ∈ leadingCasesList P) (v : Fin n → R)
    (hv : Formula.Holds R v c.1) :
    c.2.map (fun a => a.1.map (coefficientEval v)) = P.map (Polynomial.map (coefficientEval v)) ∧
    ∀ a ∈ c.2, (a.1 = 0 ∨ coefficientEval v a.1.leadingCoeff ≠ 0) ∧
      sign (coefficientEval v a.1.leadingCoeff) = a.2 := by
  have hs := leadingCasesList_sound P c hc v hv
  clear hc hv
  generalize c.2 = F at hs ⊢
  induction hs with
  | nil => simp
  | @cons a q F P ha hs ih =>
    refine ⟨congrArg₂ List.cons ha.1 ih.1, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha.2
    · exact ih.2 b hb

private theorem isOrderedSignTable_restore {R : Type*} [Field R] [IsRealClosed R]
    (L K : List R[X]) (p : R[X]) (M)
    (h : IsOrderedSignTable (p :: (L ++ K)) M) :
    IsOrderedSignTable (L ++ p :: K) (M.map (restorePivot L.length)) := by
  apply h.project
  · apply signRoots_mono
    intro q hq
    simpa only [List.mem_cons, List.mem_append, or_left_comm, or_assoc] using hq
  · intro x
    simp [restorePivot, List.map_append, List.take_append, List.drop_append]

theorem signMatrixCases_sound {R : Type*} [Field R] [IsRealClosed R]
    {n : ℕ} (P : List (Polynomial (PolyTerm n)))
    (b) (hb : b ∈ signMatrixCases P) (v : Fin n → R)
    (hv : Formula.Holds R v b.1) :
    IsOrderedSignTable (P.map (Polynomial.map (coefficientEval v))) b.2 := by
  rw [signMatrixCases] at hb
  obtain ⟨⟨c, hc⟩, _, hb⟩ := List.mem_flatMap.mp hb
  dsimp only at hb
  split at hb
  · rename_i hd
    obtain rfl := List.mem_singleton.mp hb
    obtain ⟨he, hs⟩ := leadingCasesList_sound_data P c hc v hv
    have hdeg (a : Polynomial (PolyTerm n) × SignType) (ha : a ∈ c.2) : a.1.natDegree = 0 := by
      have hh := degree_le_maxDeg (P := c.2.map Prod.fst) (q := a.1)
        (List.mem_map.mpr ⟨a, ha, rfl⟩)
      rw [hd] at hh
      exact Nat.eq_zero_of_le_zero hh
    have hmdeg : ∀ q ∈ c.2.map (fun a => a.1.map (coefficientEval v)), q.natDegree = 0 := by
      intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
      exact Nat.eq_zero_of_le_zero ((natDegree_map_le).trans (hdeg a ha).le)
    have hrows : (c.2.map (fun a => a.1.map (coefficientEval v))).map
        (fun q => sign q.leadingCoeff) = c.2.map Prod.snd := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro a ha
      change sign (a.1.map (coefficientEval v)).leadingCoeff = a.2
      rcases (hs a ha).1 with hz | hn
      · simpa only [hz, Polynomial.map_zero, leadingCoeff_zero, map_zero] using (hs a ha).2
      · rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hn]
        exact (hs a ha).2
    have ht := isOrderedSignTable_constants _ hmdeg
    rw [hrows, he] at ht
    exact ht
  · rename_i hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    let t := choosePivot c.2 hd
    obtain ⟨he, hs⟩ := leadingCasesList_sound_data P c hc v hv.1
    have htmem : t.column ∈ c.2 := by simp only [t.split, List.mem_append, List.mem_cons, true_or, or_true]
    have hp : 1 ≤ t.column.1.natDegree := by
      rw [t.degree]
      exact Nat.pos_of_ne_zero hd
    have hp0 : t.column.1 ≠ 0 := by
      intro hz
      simp only [hz, natDegree_zero] at hp
      omega
    have hlc := (hs t.column htmem).1.resolve_left hp0
    have hfixed : ∀ q ∈ t.column.1.derivative :: (t.left ++ t.right).map Prod.fst,
        q.map (coefficientEval v) ≠ 0 → coefficientEval v q.leadingCoeff ≠ 0 := by
      intro q hq hq0
      rcases List.mem_cons.mp hq with rfl | hq
      · exact map_leadingCoeff_derivative_ne_zero _ _ hp hlc
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
        have hamem : a ∈ c.2 := by
          rw [t.split]
          rcases List.mem_append.mp ha with ha | ha
          · exact List.mem_append_left _ ha
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ ha)
        rcases (hs a hamem).1 with hz | hn
        · exact (hq0 (by rw [hz, Polynomial.map_zero])).elim
        · exact hn
    have hrec := signMatrixCases_sound t.family a ha v hv.2
    have hext := isOrderedSignTable_extendSignMatrix_map (coefficientEval v)
      t.column.1 ((t.left ++ t.right).map Prod.fst) a.2 hp hlc hfixed hrec
    rw [(hs t.column htmem).2] at hext
    have hrestore := isOrderedSignTable_restore
      (t.left.map (fun a => a.1.map (coefficientEval v)))
      (t.right.map (fun a => a.1.map (coefficientEval v)))
      (t.column.1.map (coefficientEval v)) _
      (by simpa only [List.map_cons, List.map_append, List.map_map, Function.comp_def] using hext)
    have heF := congrArg (List.map (fun a => a.1.map (coefficientEval v))) t.split
    simp only [List.map_append, List.map_cons] at heF
    rw [← he, heF]
    simpa only [List.length_append, List.length_map] using hrestore
termination_by (maxDeg P, countMaxDeg P)
decreasing_by exact LeadingPivot.measure_lt_original P c hc _ (by assumption)

/-- The unconditional, specialization-aware Cohen–Hörmander case enumerator. -/
def signMatrixCaseEnumerator : SignMatrixCaseEnumerator where
  cases := signMatrixCases
  qf := signMatrixCases_qf
  cover P R _ _ v := signMatrixCases_cover (R := R) P v
  sound P c hc R _ _ v hv := signMatrixCases_sound (R := R) P c hc v hv

/-- Eliminate all quantifiers using the syntactic sign-matrix recursion. -/
def qe {n : ℕ} (φ : Formula n) : Formula n :=
  signMatrixCaseEnumerator.{0}.qeWith φ

theorem isQuantifierFree_qe {n : ℕ} (φ : Formula n) : Formula.IsQuantifierFree (qe φ) :=
  signMatrixCaseEnumerator.isQuantifierFree_qeWith φ

theorem holds_qe (R : Type*) [Field R] [IsRealClosed R] {n : ℕ}
    (v : Fin n → R) (φ : Formula n) :
    Formula.Holds R v (qe φ) ↔ Formula.Holds R v φ :=
  signMatrixCaseEnumerator.holds_qeWith φ R v

end TensorRankCore.RealClosed
