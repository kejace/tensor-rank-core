module

public import TensorRankCore.Tensor3.Basic
public import TensorRankCore.ForMathlib.RealClosed.Transfer

/-!
# First-order sentences for tensor rank

Finite blocks of existential and universal quantifiers encode tensor coordinates
and the coordinates of rank-one decompositions over the integer polynomial language.
-/

@[expose] public section

noncomputable section

universe u v

namespace TensorRankCore.RealClosed.Formula

/-- Rename free variables, lifting the renaming underneath each binder. -/
def rename {n m : ℕ} (f : Fin n → Fin m) : Formula n → Formula m
  | .eq0 p => .eq0 (MvPolynomial.rename f p)
  | .lt0 p => .lt0 (MvPolynomial.rename f p)
  | .not φ => .not (rename f φ)
  | .and φ ψ => .and (rename f φ) (rename f ψ)
  | .or φ ψ => .or (rename f φ) (rename f ψ)
  | .ex φ => .ex (rename (Fin.cases 0 (fun i => (f i).succ)) φ)

theorem holds_rename {R : Type*} [Field R] [IsRealClosed R]
    {n m : ℕ} (f : Fin n → Fin m) (φ : Formula n) (v : Fin m → R) :
    Holds R v (rename f φ) ↔ Holds R (v ∘ f) φ := by
  induction φ generalizing m with
  | eq0 p => simp [rename, Holds, eval, MvPolynomial.eval₂_rename]
  | lt0 p => simp [rename, Holds, eval, MvPolynomial.eval₂_rename]
  | not φ ih => exact not_congr (ih f v)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ f v) (ihψ f v)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ f v) (ihψ f v)
  | ex φ ih =>
    apply exists_congr
    intro x
    have h : Fin.cons x v ∘ Fin.cases 0 (fun i => (f i).succ) =
        Fin.cons x (v ∘ f) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    exact (ih _ _).trans (by rw [h])

/-- Bind a block of variables at the front of the variable vector. -/
def exBlock : (k n : ℕ) → Formula (k + n) → Formula n
  | 0, n, φ => rename (Fin.cast (Nat.zero_add n)) φ
  | k + 1, n, φ => exBlock k n (.ex (rename (Fin.cast (by omega)) φ))

/-- A block of quantifiers ranges over all assignments to that block. -/
theorem holds_exBlock {R : Type*} [Field R] [IsRealClosed R]
    (k n : ℕ) (φ : Formula (k + n)) (v : Fin n → R) :
    Holds R v (exBlock k n φ) ↔ ∃ u : Fin k → R, Holds R (Fin.append u v) φ := by
  induction k with
  | zero =>
    simp only [exBlock, holds_rename]
    constructor
    · intro h
      exact ⟨Fin.elim0, by simpa [Fin.elim0_append, Function.comp_def] using h⟩
    · rintro ⟨u, h⟩
      simpa [Fin.append_left_nil u v rfl, Function.comp_def] using h
  | succ k ih =>
    simp only [exBlock, ih, holds_ex, holds_rename]
    have happ (x : R) (u : Fin k → R) :
        Fin.cons x (Fin.append u v) ∘ Fin.cast (by omega) =
          Fin.append (Fin.cons x u) v := (Fin.append_cons x u v).symm
    constructor
    · rintro ⟨u, x, h⟩
      exact ⟨Fin.cons x u, by rwa [happ] at h⟩
    · rintro ⟨u, h⟩
      refine ⟨Fin.tail u, u 0, ?_⟩
      simpa only [happ, Fin.cons_self_tail] using h

/-- Universal quantification over a finite block. -/
def allBlock (k n : ℕ) (φ : Formula (k + n)) : Formula n :=
  .not (exBlock k n (.not φ))

@[simp] theorem holds_allBlock {R : Type*} [Field R] [IsRealClosed R]
    (k n : ℕ) (φ : Formula (k + n)) (v : Fin n → R) :
    Holds R v (allBlock k n φ) ↔ ∀ u : Fin k → R, Holds R (Fin.append u v) φ := by
  simp [allBlock, holds_exBlock]

/-- Finite conjunction. -/
def every {n : ℕ} (L : List (Formula n)) : Formula n := L.foldr .and top

@[simp] theorem holds_every {R : Type*} [Field R] [IsRealClosed R] {n : ℕ}
    (L : List (Formula n)) (v : Fin n → R) :
    Holds R v (every L) ↔ ∀ φ ∈ L, Holds R v φ := by
  induction L with
  | nil => simp [every]
  | cons φ L ih =>
    change Holds R v φ ∧ Holds R v (every L) ↔ _
    simp [ih]

end TensorRankCore.RealClosed.Formula

namespace TensorRankCore

open RealClosed RealClosed.Formula

/-- Indices of tensor entries. -/
abbrev TensorEntry (m n p : ℕ) := Fin p × Fin m × Fin n

/-- Indices of decomposition coordinates in all three modes. -/
abbrev FactorEntry (m n p r : ℕ) :=
  (Fin r × Fin m) ⊕ (Fin r × Fin n) ⊕ (Fin r × Fin p)

abbrev tensorVarCount (m n p : ℕ) := Fintype.card (TensorEntry m n p)
abbrev factorVarCount (m n p r : ℕ) := Fintype.card (FactorEntry m n p r)

/-- Decode a vector of tensor coordinates. -/
def tensorOfAssignment {R : Type*} {m n p : ℕ}
    (t : Fin (tensorVarCount m n p) → R) : Tensor3 R m n p :=
  fun k i j => t (Fintype.equivFin (TensorEntry m n p) (k, i, j))

/-- The quantifier-free decomposition equations, with factors before tensor entries. -/
def rankEquations (m n p r : ℕ) :
    Formula (factorVarCount m n p r + tensorVarCount m n p) := by
  classical
  let t (a : TensorEntry m n p) : PolyTerm (factorVarCount m n p r + tensorVarCount m n p) :=
    MvPolynomial.X (Fin.natAdd _ (Fintype.equivFin _ a))
  let f (a : FactorEntry m n p r) : PolyTerm (factorVarCount m n p r + tensorVarCount m n p) :=
    MvPolynomial.X (Fin.castAdd _ (Fintype.equivFin _ a))
  exact Formula.every (Finset.univ.toList.map (fun a : TensorEntry m n p =>
    Formula.eq (t a) (∑ l : Fin r,
      f (.inl (l, a.2.1)) * f (.inr (.inl (l, a.2.2))) * f (.inr (.inr (l, a.1))))))

/-- The first-order definition of rank at most `r`, with tensor entries free. -/
def hasRankLeFormula (m n p r : ℕ) : Formula (tensorVarCount m n p) :=
  Formula.exBlock (factorVarCount m n p r) _ (rankEquations m n p r)

/-- The sentence asserting that all tensors have rank at most `r`. -/
def maxRankLeSentence (m n p r : ℕ) : Formula 0 :=
  Formula.allBlock (tensorVarCount m n p) 0 (hasRankLeFormula m n p r)

/-- The sentence asserting exact maximal rank, including the original convention at zero. -/
def exactMaxRankSentence (m n p r : ℕ) : Formula 0 :=
  .and (maxRankLeSentence m n p r) (.not (maxRankLeSentence m n p (r - 1)))

/-- Field interpretation of the decomposition equations. -/
theorem holds_rankEquations {R : Type*} [Field R] [IsRealClosed R]
    (m n p r : ℕ) (f : Fin (factorVarCount m n p r) → R)
    (t : Fin (tensorVarCount m n p) → R) :
    Formula.Holds R (Fin.append f t) (rankEquations m n p r) ↔
      ∀ (k : Fin p) (i : Fin m) (j : Fin n),
        tensorOfAssignment t k i j = ∑ l : Fin r,
          f (Fintype.equivFin (FactorEntry m n p r) (.inl (l, i))) *
          f (Fintype.equivFin (FactorEntry m n p r) (.inr (.inl (l, j)))) *
          f (Fintype.equivFin (FactorEntry m n p r) (.inr (.inr (l, k)))) := by
  classical
  simp only [rankEquations, Formula.holds_every, List.forall_mem_map,
    Finset.mem_toList, Finset.mem_univ, forall_const, Formula.holds_eq,
    Formula.eval, MvPolynomial.eval₂_X, MvPolynomial.eval₂_sum,
    MvPolynomial.eval₂_mul, Fin.append_right, Fin.append_left]
  exact ⟨fun h k i j => h (k, i, j), fun h a => h a.1 a.2.1 a.2.2⟩

/-- Combine the three families of decomposition coordinates into one assignment. -/
def factorAssignment {R : Type*} {m n p r : ℕ}
    (u : Fin r → Fin m → R) (v : Fin r → Fin n → R) (w : Fin r → Fin p → R) :
    Fin (factorVarCount m n p r) → R :=
  fun j => Sum.elim (fun a => u a.1 a.2)
    (Sum.elim (fun a => v a.1 a.2) (fun a => w a.1 a.2))
      ((Fintype.equivFin (FactorEntry m n p r)).symm j)

/-- The rank formula expresses the original tensor-rank predicate. -/
theorem holds_hasRankLeFormula {R : Type*} [Field R] [IsRealClosed R]
    (m n p r : ℕ) (t : Fin (tensorVarCount m n p) → R) :
    Formula.Holds R t (hasRankLeFormula m n p r) ↔ HasRankLe (tensorOfAssignment t) r := by
  rw [hasRankLeFormula, Formula.holds_exBlock]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨(fun l i => f (Fintype.equivFin _ (.inl (l, i)))),
      (fun l j => f (Fintype.equivFin _ (.inr (.inl (l, j))))),
      (fun l k => f (Fintype.equivFin _ (.inr (.inr (l, k))))),
      (holds_rankEquations m n p r f t).mp hf⟩
  · rintro ⟨u, v, w, h⟩
    refine ⟨factorAssignment u v w, (holds_rankEquations m n p r _ t).mpr ?_⟩
    simpa [factorAssignment] using h

/-- Every tensor is represented by an assignment of its entries. -/
theorem exists_tensorOfAssignment {R : Type*} {m n p : ℕ} (T : Tensor3 R m n p) :
    ∃ t : Fin (tensorVarCount m n p) → R, tensorOfAssignment t = T := by
  refine ⟨fun j => let a := (Fintype.equivFin (TensorEntry m n p)).symm j
                  T a.1 a.2.1 a.2.2, ?_⟩
  funext k i j
  simp [tensorOfAssignment]

/-- The closed upper-bound sentence expresses `MaxRankLe`. -/
theorem holds_maxRankLeSentence {R : Type*} [Field R] [IsRealClosed R]
    (m n p r : ℕ) :
    Formula.Holds R Fin.elim0 (maxRankLeSentence m n p r) ↔ MaxRankLe R m n p r := by
  rw [maxRankLeSentence, Formula.holds_allBlock]
  constructor
  · intro h T
    obtain ⟨t, rfl⟩ := exists_tensorOfAssignment T
    apply (holds_hasRankLeFormula m n p r t).mp
    simpa [Function.comp_def] using h t
  · intro h t
    have ht := (holds_hasRankLeFormula m n p r t).mpr (h (tensorOfAssignment t))
    simpa [Function.comp_def] using ht

/-- The exact-rank sentence uses the same predecessor convention as `ExactMaxRank`. -/
theorem holds_exactMaxRankSentence {R : Type*} [Field R] [IsRealClosed R]
    (m n p r : ℕ) :
    Formula.Holds R Fin.elim0 (exactMaxRankSentence m n p r) ↔
      ExactMaxRank R m n p r := by
  simp only [exactMaxRankSentence, Formula.holds_and, Formula.holds_not,
    holds_maxRankLeSentence, ExactMaxRank, MaxRankLe, not_forall]

/-- Tensor upper-bound transfer, from a supplied sign-case enumerator. -/
theorem maxRankLe_realClosed_iff_of_caseEnumerator (E : SignMatrixCaseEnumerator.{u})
    {m n p r : ℕ} (R₁ R₂ : Type u) [Field R₁] [IsRealClosed R₁]
    [Field R₂] [IsRealClosed R₂] : MaxRankLe R₁ m n p r ↔ MaxRankLe R₂ m n p r :=
  (holds_maxRankLeSentence m n p r).symm.trans
    ((rcf_transfer_of_caseEnumerator E (maxRankLeSentence m n p r) R₁ R₂).trans
      (holds_maxRankLeSentence m n p r))

/-- Exact maximal rank transfer, conditional on sign-case enumeration. -/
theorem exactMaxRank_realClosed_iff_of_caseEnumerator (E : SignMatrixCaseEnumerator.{u})
    {m n p r : ℕ} (R₁ R₂ : Type u) [Field R₁] [IsRealClosed R₁]
    [Field R₂] [IsRealClosed R₂] : ExactMaxRank R₁ m n p r ↔ ExactMaxRank R₂ m n p r :=
  (holds_exactMaxRankSentence m n p r).symm.trans
    ((rcf_transfer_of_caseEnumerator E (exactMaxRankSentence m n p r) R₁ R₂).trans
      (holds_exactMaxRankSentence m n p r))

/-- Tensor rank upper bounds transfer between arbitrary real-closed fields. -/
theorem maxRankLe_realClosed_iff {m n p r : ℕ}
    (R₁ : Type u) [Field R₁] [IsRealClosed R₁]
    (R₂ : Type v) [Field R₂] [IsRealClosed R₂] :
    MaxRankLe R₁ m n p r ↔ MaxRankLe R₂ m n p r :=
  (holds_maxRankLeSentence m n p r).symm.trans
    ((rcf_transfer (maxRankLeSentence m n p r) R₁ R₂).trans
      (holds_maxRankLeSentence m n p r))

/-- Exact maximal tensor rank transfers between arbitrary real-closed fields. -/
theorem exactMaxRank_realClosed_iff {m n p r : ℕ}
    (R₁ : Type u) [Field R₁] [IsRealClosed R₁]
    (R₂ : Type v) [Field R₂] [IsRealClosed R₂] :
    ExactMaxRank R₁ m n p r ↔ ExactMaxRank R₂ m n p r :=
  (holds_exactMaxRankSentence m n p r).symm.trans
    ((rcf_transfer (exactMaxRankSentence m n p r) R₁ R₂).trans
      (holds_exactMaxRankSentence m n p r))

end TensorRankCore
