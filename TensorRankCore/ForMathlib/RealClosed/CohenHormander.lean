module

public import TensorRankCore.ForMathlib.RealClosed.Formula
public import TensorRankCore.ForMathlib.RealClosed.SignMatrixExtension
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The logical interface to sign-matrix quantifier elimination

`SignMatrixCaseEnumerator` specifies specialization-aware Cohen–Hörmander
enumeration. The syntax-only construction below eliminates existential
quantifiers and then all quantifiers. `CaseEnumerator` supplies an unconditional
implementation of this interface.
-/

@[expose] public section

noncomputable section

namespace TensorRankCore.RealClosed

open Polynomial SignType

attribute [local instance] linearOrder isStrictOrderedRing

/-- Regard variable zero as the univariate indeterminate. -/
def univariate {n : ℕ} (p : PolyTerm (n + 1)) : Polynomial (PolyTerm n) :=
  MvPolynomial.finSuccEquiv ℤ n p

/-- Evaluation of the remaining variables as a ring homomorphism. -/
def coefficientEval {R : Type*} [Field R] {n : ℕ} (v : Fin n → R) :
    PolyTerm n →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) v

/-- The univariate conversion respects substitution of the bound variable. -/
theorem eval_univariate {R : Type*} [Field R] {n : ℕ}
    (v : Fin n → R) (x : R) (p : PolyTerm (n + 1)) :
    Formula.eval (Fin.cons x v) p =
      ((univariate p).map (coefficientEval v)).eval x := by
  have h : MvPolynomial.eval₂Hom (Int.castRingHom R) (Fin.cons x v) =
      (Polynomial.evalRingHom x).comp ((Polynomial.mapRingHom (coefficientEval v)).comp
        (MvPolynomial.finSuccEquiv ℤ n).toRingHom) := by
    ext i
    · simp [coefficientEval]
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp [MvPolynomial.finSuccEquiv_X_zero]
      · simp [MvPolynomial.finSuccEquiv_X_succ, coefficientEval]
  exact RingHom.congr_fun h p

namespace Formula

/-- Polynomial atoms occurring in a formula; only quantifier-free use is intended. -/
def atoms : {n : ℕ} → Formula n → List (PolyTerm n)
  | _, .eq0 p => [p]
  | _, .lt0 p => [p]
  | _, .not φ => atoms φ
  | _, .and φ ψ => atoms φ ++ atoms ψ
  | _, .or φ ψ => atoms φ ++ atoms ψ
  | _, .ex _ => []

/-- Interpret a quantifier-free formula in a row of a sign table. -/
def rowHolds {n : ℕ} : Formula n → List (PolyTerm n) → List SignType → Prop
  | .eq0 p, P, σ => (p, 0) ∈ P.zip σ
  | .lt0 p, P, σ => (p, -1) ∈ P.zip σ
  | .not φ, P, σ => ¬ rowHolds φ P σ
  | .and φ ψ, P, σ => rowHolds φ P σ ∧ rowHolds ψ P σ
  | .or φ ψ, P, σ => rowHolds φ P σ ∨ rowHolds ψ P σ
  | .ex _, _, _ => False

private theorem mem_zip_signs {α : Type*} (P : List α) (f : α → SignType)
    (p : α) (s : SignType) :
    (p, s) ∈ P.zip (P.map f) ↔ p ∈ P ∧ f p = s := by
  induction P with
  | nil => simp
  | cons q P ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨hp, hf⟩)
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr hp, hf⟩
    · rintro ⟨rfl | hp, hf⟩
      · exact Or.inl ⟨rfl, hf.symm⟩
      · exact Or.inr ⟨hp, hf⟩

/-- Row semantics agree with field semantics whenever all atoms are present. -/
theorem rowHolds_eval {R : Type*} [Field R] [IsRealClosed R] {n : ℕ}
    (φ : Formula n) (hφ : IsQuantifierFree φ) (v : Fin n → R)
    (P : List (PolyTerm n)) (hP : ∀ p ∈ atoms φ, p ∈ P) :
    rowHolds φ P (P.map (fun p => sign (eval v p))) ↔ Holds R v φ := by
  induction φ with
  | eq0 p =>
    simp [rowHolds, Holds, mem_zip_signs, hP p (by simp [atoms])]
  | lt0 p =>
    simpa [rowHolds, Holds, mem_zip_signs, hP p (by simp [atoms])] using
      (sign_eq_neg_one_iff (a := eval v p))
  | not φ ih => exact not_congr (ih hφ v P hP)
  | and φ ψ ihφ ihψ =>
    exact and_congr (ihφ hφ.1 v P (fun p hp => hP p (List.mem_append_left _ hp)))
      (ihψ hφ.2 v P (fun p hp => hP p (List.mem_append_right _ hp)))
  | or φ ψ ihφ ihψ =>
    exact or_congr (ihφ hφ.1 v P (fun p hp => hP p (List.mem_append_left _ hp)))
      (ihψ hφ.2 v P (fun p hp => hP p (List.mem_append_right _ hp)))
  | ex _ _ => exact hφ.elim

/-- Finite disjunction, including the empty disjunction. -/
def any {n : ℕ} (L : List (Formula n)) : Formula n := L.foldr .or bot

@[simp] theorem holds_any {R : Type*} [Field R] [IsRealClosed R] {n : ℕ}
    (v : Fin n → R) (L : List (Formula n)) :
    Holds R v (any L) ↔ ∃ φ ∈ L, Holds R v φ := by
  induction L with
  | nil => simp [any]
  | cons φ L ih =>
    change Holds R v φ ∨ Holds R v (any L) ↔ _
    simp [ih]

theorem isQuantifierFree_any {n : ℕ} (L : List (Formula n))
    (h : ∀ φ ∈ L, IsQuantifierFree φ) : IsQuantifierFree (any L) := by
  induction L with
  | nil => exact isQuantifierFree_bot
  | cons φ L ih => exact ⟨h φ (by simp), ih (fun ψ hψ => h ψ (by simp [hψ]))⟩

end Formula

universe u

/-- Specification of specialization-aware sign-case enumeration. -/
structure SignMatrixCaseEnumerator where
  cases : {n : ℕ} → List (Polynomial (PolyTerm n)) →
    List (Formula n × List (List SignType))
  qf : ∀ {n} (P : List (Polynomial (PolyTerm n))) c, c ∈ cases P →
    Formula.IsQuantifierFree c.1
  cover : ∀ {n} (P : List (Polynomial (PolyTerm n)))
    (R : Type u) [Field R] [IsRealClosed R] (v : Fin n → R),
    ∃ c ∈ cases P, Formula.Holds R v c.1
  sound : ∀ {n} (P : List (Polynomial (PolyTerm n))) c, c ∈ cases P →
    ∀ (R : Type u) [Field R] [IsRealClosed R] (v : Fin n → R),
    Formula.Holds R v c.1 →
      IsOrderedSignTable (P.map (Polynomial.map (coefficientEval v))) c.2

namespace SignMatrixCaseEnumerator

/-- Eliminate one existential quantifier using a supplied case enumerator. -/
def qeExistsWith (E : SignMatrixCaseEnumerator.{u}) {n : ℕ}
    (φ : Formula (n + 1)) : Formula n := by
  classical
  exact Formula.any ((E.cases (φ.atoms.map univariate)).map (fun c =>
    if ∃ σ ∈ c.2, Formula.rowHolds φ φ.atoms σ then c.1 else Formula.bot))

theorem qeExistsWith_qf (E : SignMatrixCaseEnumerator.{u}) {n : ℕ}
    (φ : Formula (n + 1)) : Formula.IsQuantifierFree (E.qeExistsWith φ) := by
  classical
  apply Formula.isQuantifierFree_any
  intro ψ hψ
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hψ
  split
  · exact E.qf _ c hc
  · exact Formula.isQuantifierFree_bot

/-- Membership in a valid case is exactly realizability of its atom signs. -/
theorem case_row_iff (E : SignMatrixCaseEnumerator.{u}) {n : ℕ}
    (φ : Formula (n + 1)) (c) (hc : c ∈ E.cases (φ.atoms.map univariate))
    (R : Type u) [Field R] [IsRealClosed R] (v : Fin n → R)
    (hv : Formula.Holds R v c.1) (σ : List SignType) :
    σ ∈ c.2 ↔ ∃ x : R, φ.atoms.map
      (fun p => sign (Formula.eval (Fin.cons x v) p)) = σ := by
  have h := (E.sound _ c hc R v hv).isSignTableOf σ
  simpa only [List.map_map, Function.comp_def, ← eval_univariate] using h.symm

/-- Correctness of one existential step, conditional on a valid enumerator. -/
theorem holds_qeExistsWith (E : SignMatrixCaseEnumerator.{u}) {n : ℕ}
    (φ : Formula (n + 1)) (hφ : Formula.IsQuantifierFree φ)
    (R : Type u) [Field R] [IsRealClosed R] (v : Fin n → R) :
    Formula.Holds R v (E.qeExistsWith φ) ↔ Formula.Holds R v (.ex φ) := by
  classical
  rw [qeExistsWith, Formula.holds_any]
  constructor
  · rintro ⟨ψ, hψ, hv⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hψ
    by_cases hrow : ∃ σ ∈ c.2, Formula.rowHolds φ φ.atoms σ
    · simp only [ite_eq_left hrow] at hv
      obtain ⟨σ, hσ, hσφ⟩ := hrow
      obtain ⟨x, hx⟩ := (E.case_row_iff φ c hc R v hv σ).mp hσ
      refine ⟨x, (Formula.rowHolds_eval φ hφ (Fin.cons x v) φ.atoms
        (fun _ h => h)).mp ?_⟩
      rwa [hx]
    · simp [hrow] at hv
  · rintro ⟨x, hx⟩
    obtain ⟨c, hc, hv⟩ := E.cover (φ.atoms.map univariate) R v
    have hrow : ∃ σ ∈ c.2, Formula.rowHolds φ φ.atoms σ := by
      refine ⟨_, (E.case_row_iff φ c hc R v hv _).mpr ⟨x, rfl⟩, ?_⟩
      exact (Formula.rowHolds_eval φ hφ (Fin.cons x v) φ.atoms (fun _ h => h)).mpr hx
    refine ⟨c.1, ?_, hv⟩
    exact List.mem_map.mpr ⟨c, hc, ite_eq_left hrow⟩

/-- Syntax-only recursive elimination, independent of the semantic field universe. -/
def qeWithCases (C : {n : ℕ} → List (Polynomial (PolyTerm n)) →
    List (Formula n × List (List SignType))) : {n : ℕ} → Formula n → Formula n
  | _, .eq0 p => .eq0 p
  | _, .lt0 p => .lt0 p
  | _, .not φ => .not (qeWithCases C φ)
  | _, .and φ ψ => .and (qeWithCases C φ) (qeWithCases C ψ)
  | _, .or φ ψ => .or (qeWithCases C φ) (qeWithCases C ψ)
  | _, .ex φ => by
    classical
    let ψ := qeWithCases C φ
    exact Formula.any ((C (ψ.atoms.map univariate)).map (fun c =>
      if ∃ σ ∈ c.2, Formula.rowHolds ψ ψ.atoms σ then c.1 else Formula.bot))

/-- Recursive elimination from a supplied case enumerator. -/
def qeWith (E : SignMatrixCaseEnumerator.{u}) {n : ℕ} (φ : Formula n) : Formula n :=
  qeWithCases E.cases φ

theorem isQuantifierFree_qeWith (E : SignMatrixCaseEnumerator.{u}) {n : ℕ}
    (φ : Formula n) : Formula.IsQuantifierFree (E.qeWith φ) := by
  induction φ with
  | eq0 _ => trivial
  | lt0 _ => trivial
  | not _ ih => exact ih
  | and _ _ ihφ ihψ => exact ⟨ihφ, ihψ⟩
  | or _ _ ihφ ihψ => exact ⟨ihφ, ihψ⟩
  | ex φ _ => exact E.qeExistsWith_qf (E.qeWith φ)

/-- Correctness of recursive elimination from a supplied enumerator. -/
theorem holds_qeWith (E : SignMatrixCaseEnumerator.{u}) {n : ℕ}
    (φ : Formula n) (R : Type u) [Field R] [IsRealClosed R] (v : Fin n → R) :
    Formula.Holds R v (E.qeWith φ) ↔ Formula.Holds R v φ := by
  induction φ with
  | eq0 _ => rfl
  | lt0 _ => rfl
  | not _ ih => exact not_congr (ih v)
  | and _ _ ihφ ihψ => exact and_congr (ihφ v) (ihψ v)
  | or _ _ ihφ ihψ => exact or_congr (ihφ v) (ihψ v)
  | ex φ ih =>
    exact (E.holds_qeExistsWith (E.qeWith φ) (E.isQuantifierFree_qeWith φ) R v).trans
      (exists_congr (fun x => ih (Fin.cons x v)))

end SignMatrixCaseEnumerator
end TensorRankCore.RealClosed
