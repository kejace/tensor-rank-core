module

public import TensorRankCore.ForMathlib.RealClosed.CaseEnumerator
public import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# Reduction of real-closed transfer to sign-case enumeration

Closed sentences transfer between real-closed fields in independent universes.
The conditional interface remains available for alternative case enumerators.
-/

@[expose] public section

universe u v

namespace TensorRankCore.RealClosed

/-- Transfer of closed sentences, conditional on sign-case enumeration. -/
theorem rcf_transfer_of_caseEnumerator (E : SignMatrixCaseEnumerator.{u}) (φ : Formula 0)
    (R₁ R₂ : Type u) [Field R₁] [IsRealClosed R₁] [Field R₂] [IsRealClosed R₂] :
    Formula.Holds R₁ Fin.elim0 φ ↔ Formula.Holds R₂ Fin.elim0 φ :=
  (E.holds_qeWith φ R₁ Fin.elim0).symm.trans
    ((Formula.holds_qf_sentence_iff (E.qeWith φ) (E.isQuantifierFree_qeWith φ) R₁ R₂).trans
      (E.holds_qeWith φ R₂ Fin.elim0))

/-- Conditional transfer to the real numbers. -/
theorem rcf_transfer_real_of_caseEnumerator (E : SignMatrixCaseEnumerator.{0}) (φ : Formula 0)
    (R : Type) [Field R] [IsRealClosed R] :
    Formula.Holds R Fin.elim0 φ ↔ Formula.Holds ℝ Fin.elim0 φ :=
  rcf_transfer_of_caseEnumerator E φ R ℝ

/-- Closed sentences have the same truth value in any two real-closed fields. -/
theorem rcf_transfer (φ : Formula 0)
    (R₁ : Type u) [Field R₁] [IsRealClosed R₁]
    (R₂ : Type v) [Field R₂] [IsRealClosed R₂] :
    Formula.Holds R₁ Fin.elim0 φ ↔ Formula.Holds R₂ Fin.elim0 φ := by
  rw [← holds_qe R₁, ← holds_qe R₂]
  exact Formula.holds_qf_sentence_iff (qe φ) (isQuantifierFree_qe φ) R₁ R₂

/-- Transfer of a closed sentence from any real-closed field to the reals. -/
theorem rcf_transfer_real (φ : Formula 0) (R : Type*) [Field R] [IsRealClosed R] :
    Formula.Holds R Fin.elim0 φ ↔ Formula.Holds ℝ Fin.elim0 φ :=
  rcf_transfer φ R ℝ

end TensorRankCore.RealClosed
