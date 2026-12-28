module

public import TensorRankCore.ForMathlib.RealClosed.OrderAndIVT
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Polynomial formulas over real-closed fields

Variables are indexed by `Fin n`, with a newly bound variable at index zero.
Atomic formulas use integer coefficients and the canonical ordering of the field.
In particular the semantics require no independently chosen order instance.

Quantifier-free sentences have the same truth value in every real-closed field.
This result uses only characteristic zero and compatibility of the canonical order
with integer casts; it does not assert elimination of quantifiers.
-/

@[expose] public section

noncomputable section

namespace TensorRankCore.RealClosed

/-- Polynomial terms with `n` free variables and integer coefficients. -/
abbrev PolyTerm (n : ℕ) := MvPolynomial (Fin n) ℤ

/-- Formulas of ordered rings, with the number of free variables in the type. -/
inductive Formula : ℕ → Type
  | eq0 {n : ℕ} (p : PolyTerm n) : Formula n
  | lt0 {n : ℕ} (p : PolyTerm n) : Formula n
  | not {n : ℕ} (φ : Formula n) : Formula n
  | and {n : ℕ} (φ ψ : Formula n) : Formula n
  | or {n : ℕ} (φ ψ : Formula n) : Formula n
  | ex {n : ℕ} (φ : Formula (n + 1)) : Formula n

namespace Formula

variable {n : ℕ}

/-- Syntactic absence of quantifiers. -/
def IsQuantifierFree : {n : ℕ} → Formula n → Prop
  | _, .eq0 _ => True
  | _, .lt0 _ => True
  | _, .not φ => IsQuantifierFree φ
  | _, .and φ ψ => IsQuantifierFree φ ∧ IsQuantifierFree ψ
  | _, .or φ ψ => IsQuantifierFree φ ∧ IsQuantifierFree ψ
  | _, .ex _ => False

/-- Universal quantification, binding the variable at index zero. -/
def all (φ : Formula (n + 1)) : Formula n := .not (.ex (.not φ))

/-- Material implication. -/
def imp (φ ψ : Formula n) : Formula n := .or (.not φ) ψ

/-- Logical equivalence. -/
def iff (φ ψ : Formula n) : Formula n := .and (imp φ ψ) (imp ψ φ)

/-- The polynomial is nonpositive. -/
def le0 (p : PolyTerm n) : Formula n := .not (.lt0 (-p))

/-- The polynomial is nonzero. -/
def ne0 (p : PolyTerm n) : Formula n := .not (.eq0 p)

/-- Polynomial equality. -/
def eq (p q : PolyTerm n) : Formula n := .eq0 (p - q)

/-- Strict polynomial comparison. -/
def lt (p q : PolyTerm n) : Formula n := .lt0 (p - q)

/-- Nonstrict polynomial comparison. -/
def le (p q : PolyTerm n) : Formula n := le0 (p - q)

/-- Truth as a polynomial formula. -/
def top : Formula n := .eq0 0

/-- Falsity as a polynomial formula. -/
def bot : Formula n := .not top

/-- Evaluate a polynomial term in a field. -/
def eval {R : Type*} [Field R] (v : Fin n → R) (p : PolyTerm n) : R :=
  MvPolynomial.eval₂ (Int.castRingHom R) v p

/-- Semantics using the canonical order of a real-closed field. -/
def Holds (R : Type*) [Field R] [IsRealClosed R] :
    {n : ℕ} → (Fin n → R) → Formula n → Prop
  | _, v, .eq0 p => eval v p = 0
  | _, v, .lt0 p => letI := linearOrder R; eval v p < 0
  | _, v, .not φ => ¬ Holds R v φ
  | _, v, .and φ ψ => Holds R v φ ∧ Holds R v ψ
  | _, v, .or φ ψ => Holds R v φ ∨ Holds R v ψ
  | _, v, .ex φ => ∃ x, Holds R (Fin.cons x v) φ

variable {R : Type*} [Field R] [IsRealClosed R]

@[simp] theorem holds_not (v : Fin n → R) (φ : Formula n) :
    Holds R v (.not φ) ↔ ¬ Holds R v φ := Iff.rfl

@[simp] theorem holds_and (v : Fin n → R) (φ ψ : Formula n) :
    Holds R v (.and φ ψ) ↔ Holds R v φ ∧ Holds R v ψ := Iff.rfl

@[simp] theorem holds_or (v : Fin n → R) (φ ψ : Formula n) :
    Holds R v (.or φ ψ) ↔ Holds R v φ ∨ Holds R v ψ := Iff.rfl

@[simp] theorem holds_ex (v : Fin n → R) (φ : Formula (n + 1)) :
    Holds R v (.ex φ) ↔ ∃ x, Holds R (Fin.cons x v) φ := Iff.rfl

@[simp] theorem holds_all (v : Fin n → R) (φ : Formula (n + 1)) :
    Holds R v (all φ) ↔ ∀ x, Holds R (Fin.cons x v) φ := by
  simp [all, Holds]

@[simp] theorem holds_imp (v : Fin n → R) (φ ψ : Formula n) :
    Holds R v (imp φ ψ) ↔ (Holds R v φ → Holds R v ψ) := by
  simp [imp, Holds, or_iff_not_imp_left]

@[simp] theorem holds_iff (v : Fin n → R) (φ ψ : Formula n) :
    Holds R v (iff φ ψ) ↔ (Holds R v φ ↔ Holds R v ψ) := by
  simp [iff, iff_def]

@[simp] theorem holds_top (v : Fin n → R) : Holds R v top := by
  simp [top, Holds, eval]

@[simp] theorem holds_bot (v : Fin n → R) : ¬ Holds R v bot := by
  simp [bot]

@[simp] theorem holds_eq (v : Fin n → R) (p q : PolyTerm n) :
    Holds R v (eq p q) ↔ eval v p = eval v q := by
  simp [eq, Holds, eval, sub_eq_zero]

@[simp] theorem holds_ne0 (v : Fin n → R) (p : PolyTerm n) :
    Holds R v (ne0 p) ↔ eval v p ≠ 0 := Iff.rfl

attribute [local instance] linearOrder isStrictOrderedRing

@[simp] theorem holds_lt (v : Fin n → R) (p q : PolyTerm n) :
    Holds R v (lt p q) ↔ eval v p < eval v q := by
  simp [lt, Holds, eval]

@[simp] theorem holds_le0 (v : Fin n → R) (p : PolyTerm n) :
    Holds R v (le0 p) ↔ eval v p ≤ 0 := by
  simp [le0, Holds, eval]

@[simp] theorem holds_le (v : Fin n → R) (p q : PolyTerm n) :
    Holds R v (le p q) ↔ eval v p ≤ eval v q := by
  simp [le, eval]

@[simp] theorem isQuantifierFree_eq (p q : PolyTerm n) :
    IsQuantifierFree (eq p q) := trivial

@[simp] theorem isQuantifierFree_lt (p q : PolyTerm n) :
    IsQuantifierFree (lt p q) := trivial

@[simp] theorem isQuantifierFree_le (p q : PolyTerm n) :
    IsQuantifierFree (le p q) := trivial

@[simp] theorem isQuantifierFree_top : IsQuantifierFree (top : Formula n) := trivial

@[simp] theorem isQuantifierFree_bot : IsQuantifierFree (bot : Formula n) := trivial

theorem isQuantifierFree_imp {φ ψ : Formula n}
    (hφ : IsQuantifierFree φ) (hψ : IsQuantifierFree ψ) :
    IsQuantifierFree (imp φ ψ) := ⟨hφ, hψ⟩

theorem isQuantifierFree_iff {φ ψ : Formula n}
    (hφ : IsQuantifierFree φ) (hψ : IsQuantifierFree ψ) :
    IsQuantifierFree (iff φ ψ) := ⟨⟨hφ, hψ⟩, ⟨hψ, hφ⟩⟩

/-- Quantifier-free semantics depend only on the truth values of atomic formulas. -/
theorem holds_qf_congr (R₁ R₂ : Type*) [Field R₁] [IsRealClosed R₁]
    [Field R₂] [IsRealClosed R₂] {n : ℕ} (φ : Formula n) (hφ : IsQuantifierFree φ)
    (v : Fin n → R₁) (w : Fin n → R₂)
    (heq : ∀ p, Holds R₁ v (.eq0 p) ↔ Holds R₂ w (.eq0 p))
    (hlt : ∀ p, Holds R₁ v (.lt0 p) ↔ Holds R₂ w (.lt0 p)) :
    Holds R₁ v φ ↔ Holds R₂ w φ := by
  induction φ with
  | eq0 p => exact heq p
  | lt0 p => exact hlt p
  | not φ ih => exact not_congr (ih hφ v w heq hlt)
  | and φ ψ ihφ ihψ =>
    exact and_congr (ihφ hφ.1 v w heq hlt) (ihψ hφ.2 v w heq hlt)
  | or φ ψ ihφ ihψ =>
    exact or_congr (ihφ hφ.1 v w heq hlt) (ihψ hφ.2 v w heq hlt)
  | ex φ _ => exact hφ.elim

omit [IsRealClosed R] in
/-- A polynomial with no variables evaluates to its integer constant coefficient. -/
theorem eval_sentence (p : PolyTerm 0) : eval (Fin.elim0 : Fin 0 → R) p =
    (p.coeff 0 : R) := by
  conv_lhs => rw [MvPolynomial.eq_C_of_isEmpty p]
  exact MvPolynomial.eval₂_C _ _ _

/-- Quantifier-free closed formulas are invariant between real-closed fields. -/
theorem holds_qf_sentence_iff (φ : Formula 0) (hφ : IsQuantifierFree φ)
    (R₁ R₂ : Type*) [Field R₁] [IsRealClosed R₁] [Field R₂] [IsRealClosed R₂] :
    Holds R₁ Fin.elim0 φ ↔ Holds R₂ Fin.elim0 φ := by
  apply holds_qf_congr R₁ R₂ φ hφ Fin.elim0 Fin.elim0
  · intro p
    simp [Holds, eval_sentence]
  · intro p
    let := linearOrder R₁
    let := isStrictOrderedRing R₁
    let := linearOrder R₂
    let := isStrictOrderedRing R₂
    simp [Holds, eval_sentence]

end Formula

end TensorRankCore.RealClosed
