module

public import TensorRankCore.Tensor3.RegularDecompositionOfZero

/-!
# Dimension bounds for regular decompositions of zero

All dimension arguments in this file are algebraic and apply over every field.
-/

@[expose] public section

noncomputable section

namespace TensorRankCore

open Module

variable {K : Type*} [Field K]

private def swapFirst {a b c : ℕ} :
    (Fin b → Fin a → Fin c → K) ≃ₗ[K] (Fin a → Fin b → Fin c → K) where
  toFun f i j k := f j i k
  invFun f j i k := f i j k
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def rotateLast {a b c : ℕ} :
    (Fin c → Fin a → Fin b → K) ≃ₗ[K] (Fin a → Fin b → Fin c → K) where
  toFun f i j k := f k i j
  invFun f k i j := f i j k
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def slices {V : Type*} [AddCommGroup V] [Module K V]
    (a : ℕ) (S : Submodule K V) : Submodule K (Fin a → V) :=
  Submodule.pi Set.univ (fun _ => S)

private theorem mem_slices {V : Type*} [AddCommGroup V] [Module K V]
    {a : ℕ} {S : Submodule K V} {f : Fin a → V} :
    f ∈ slices a S ↔ ∀ i, f i ∈ S := by
  simp [slices, Submodule.mem_pi]

private theorem finrank_slices {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] (a : ℕ) (S : Submodule K V) :
    finrank K (slices a S) = a * finrank K S := by
  let e : (slices a S) ≃ₗ[K] (Fin a → S) :=
    { toFun := fun f i => ⟨f.val i, mem_slices.mp f.property i⟩
      invFun := fun f => ⟨fun i => (f i).val, mem_slices.mpr (fun i => (f i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  simpa [Module.finrank_pi_fintype] using e.finrank_eq

private theorem finrank_three_subspaces {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] (S T U Z : Submodule K V)
    (hS : Z ≤ S) (hT : Z ≤ T) (hU : Z ≤ U) :
    finrank K ↥(S ⊔ T ⊔ U) + 2 * finrank K Z ≤
      finrank K S + finrank K T + finrank K U := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq S T
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (S ⊔ T) U
  have h₃ := Submodule.finrank_mono (le_inf hS hT)
  have h₄ := Submodule.finrank_mono (show Z ≤ (S ⊔ T) ⊓ U from
    le_inf (hS.trans le_sup_left) hU)
  omega

private theorem tangent_dimension_bound {a b c r : ℕ}
    (x : FactorSpace K a b c r) (hfull : rdzTangentSubmodule x = ⊤) :
    a * b * c + 2 * finrank K (rdzZeroSpan x) ≤
      a * finrank K (rdzPairSpan x.2.1 x.2.2) +
      b * finrank K (rdzPairSpan x.1 x.2.2) +
      c * finrank K (rdzPairSpan x.1 x.2.1) := by
  classical
  let S := slices a (rdzPairSpan x.2.1 x.2.2)
  let T := (slices b (rdzPairSpan x.1 x.2.2)).map swapFirst.toLinearMap
  let U := (slices c (rdzPairSpan x.1 x.2.1)).map rotateLast.toLinearMap
  have hS : rdzZeroSpan x ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    apply mem_slices.mpr
    intro i
    simpa [Pi.smul_def, smul_eq_mul, mul_assoc] using
      (rdzPairSpan x.2.1 x.2.2).smul_mem (x.1 t i)
        (Submodule.subset_span ⟨t, rfl⟩)
  have hT : rdzZeroSpan x ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    refine ⟨(fun j i k => x.2.1 t j * (x.1 t i * x.2.2 t k)), ?_, ?_⟩
    · exact mem_slices.mpr (fun j => (rdzPairSpan x.1 x.2.2).smul_mem _
        (Submodule.subset_span ⟨t, rfl⟩))
    · ext i j k
      change x.2.1 t j * (x.1 t i * x.2.2 t k) = _
      ring
  have hU : rdzZeroSpan x ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    refine ⟨(fun k i j => x.2.2 t k * (x.1 t i * x.2.1 t j)), ?_, ?_⟩
    · exact mem_slices.mpr (fun k => (rdzPairSpan x.1 x.2.1).smul_mem _
        (Submodule.subset_span ⟨t, rfl⟩))
    · ext i j k
      change x.2.2 t k * (x.1 t i * x.2.1 t j) = _
      ring
  have htop : S ⊔ T ⊔ U = ⊤ := by
    apply top_unique
    intro f _
    obtain ⟨d, hd⟩ := (rdzTangentSubmodule_eq_top_iff x).mp hfull
      (fun k i j => f i j k)
    let f₁ := fun i j k => ∑ t, d.1 t i * x.2.1 t j * x.2.2 t k
    let f₂ := fun j i k => ∑ t, x.1 t i * d.2.1 t j * x.2.2 t k
    let f₃ := fun k i j => ∑ t, x.1 t i * x.2.1 t j * d.2.2 t k
    have h₁ : f₁ ∈ S := by
      apply mem_slices.mpr
      intro i
      suffices (∑ t, fun j k => d.1 t i * x.2.1 t j * x.2.2 t k) ∈
          rdzPairSpan x.2.1 x.2.2 by
        convert this using 1
        ext u v
        simp [f₁, Finset.sum_apply]
      apply Submodule.sum_mem
      intro t _
      convert (rdzPairSpan x.2.1 x.2.2).smul_mem (d.1 t i)
        (Submodule.subset_span ⟨t, rfl⟩) using 1
      ext j k
      simp [mul_assoc]
    have h₂ : swapFirst f₂ ∈ T := by
      apply Submodule.mem_map.mpr
      refine ⟨f₂, mem_slices.mpr (fun j => ?_), rfl⟩
      suffices (∑ t, fun i k => x.1 t i * d.2.1 t j * x.2.2 t k) ∈
          rdzPairSpan x.1 x.2.2 by
        convert this using 1
        ext u v
        simp [f₂, Finset.sum_apply]
      apply Submodule.sum_mem
      intro t _
      convert (rdzPairSpan x.1 x.2.2).smul_mem (d.2.1 t j)
        (Submodule.subset_span ⟨t, rfl⟩) using 1
      ext i k
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have h₃ : rotateLast f₃ ∈ U := by
      apply Submodule.mem_map.mpr
      refine ⟨f₃, mem_slices.mpr (fun k => ?_), rfl⟩
      suffices (∑ t, fun i j => x.1 t i * x.2.1 t j * d.2.2 t k) ∈
          rdzPairSpan x.1 x.2.1 by
        convert this using 1
        ext u v
        simp [f₃, Finset.sum_apply]
      apply Submodule.sum_mem
      intro t _
      convert (rdzPairSpan x.1 x.2.1).smul_mem (d.2.2 t k)
        (Submodule.subset_span ⟨t, rfl⟩) using 1
      ext i j
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have heq : f = f₁ + swapFirst f₂ + rotateLast f₃ := by
      ext i j k
      have h := congrFun (congrFun (congrFun hd k) i) j
      change (∑ t, (d.1 t i * x.2.1 t j * x.2.2 t k +
        x.1 t i * d.2.1 t j * x.2.2 t k + x.1 t i * x.2.1 t j * d.2.2 t k)) = _ at h
      simpa [f₁, f₂, f₃, swapFirst, rotateLast, Finset.sum_add_distrib] using h.symm
    rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _
      ((show S ≤ S ⊔ T ⊔ U from le_sup_left.trans le_sup_left) h₁)
      ((show T ≤ S ⊔ T ⊔ U from le_sup_right.trans le_sup_left) h₂))
      ((show U ≤ S ⊔ T ⊔ U from le_sup_right) h₃)
  have h := finrank_three_subspaces S T U (rdzZeroSpan x) hS hT hU
  rw [htop, finrank_top] at h
  simpa [S, T, U, LinearEquiv.finrank_map_eq, finrank_slices,
    Module.finrank_pi_fintype, mul_assoc, mul_comm, mul_left_comm] using h

private theorem interior_arithmetic (a b c r s₁ s₂ s₃ z D : ℕ)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h₁ : s₁ + a ≤ r) (h₂ : s₂ + b ≤ r) (h₃ : s₃ + c ≤ r)
    (hz₁ : s₁ ≤ z) (hz₂ : s₂ ≤ z) (hz₃ : s₃ ≤ z)
    (hD : D + 2 * z ≤ a * s₁ + b * s₂ + c * s₃) :
    D + a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c - 2) * r + 2 * min a (min b c) := by
  have e₁ : s₁ + a + (r - a - s₁) = r := by omega
  have e₂ : s₂ + b + (r - b - s₂) = r := by omega
  have e₃ : s₃ + c + (r - c - s₃) = r := by omega
  have eσ : a + b + c - 2 + 2 = a + b + c := by omega
  have hbase : D + a ^ 2 + b ^ 2 + c ^ 2 +
      a * (r - a - s₁) + b * (r - b - s₂) + c * (r - c - s₃) + 2 * z ≤
      (a + b + c) * r := by
    nlinarith [congrArg (a * ·) e₁, congrArg (b * ·) e₂, congrArg (c * ·) e₃]
  by_cases hab : a ≤ b
  · by_cases hac : a ≤ c
    · rw [min_eq_left (le_min hab hac)]
      have h := Nat.mul_le_mul_right (r - a - s₁) ha
      nlinarith [Nat.zero_le (b * (r - b - s₂)), Nat.zero_le (c * (r - c - s₃)),
        congrArg (· * r) eσ]
    · rw [min_eq_right (by omega : c ≤ b), min_eq_right (by omega : c ≤ a)]
      have h := Nat.mul_le_mul_right (r - c - s₃) hc
      nlinarith [Nat.zero_le (a * (r - a - s₁)), Nat.zero_le (b * (r - b - s₂)),
        congrArg (· * r) eσ]
  · by_cases hbc : b ≤ c
    · rw [min_eq_left hbc, min_eq_right (by omega : b ≤ a)]
      have h := Nat.mul_le_mul_right (r - b - s₂) hb
      nlinarith [Nat.zero_le (a * (r - a - s₁)), Nat.zero_le (c * (r - c - s₃)),
        congrArg (· * r) eσ]
    · rw [min_eq_right (by omega : c ≤ b), min_eq_right (by omega : c ≤ a)]
      have h := Nat.mul_le_mul_right (r - c - s₃) hc
      nlinarith [Nat.zero_le (a * (r - a - s₁)), Nat.zero_le (b * (r - b - s₂)),
        congrArg (· * r) eσ]

/-- The strengthened lower bound for nonzero terms spanning all three modes. -/
theorem rdz_lower_bound_interior {a b c r : ℕ} (x : FactorSpace K a b c r)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hzero : addMap x = 0) (hfull : rdzTangentSubmodule x = ⊤)
    (hne : ∀ t, x.1 t ≠ 0 ∧ x.2.1 t ≠ 0 ∧ x.2.2 t ≠ 0)
    (hA : Submodule.span K (Set.range x.1) = ⊤)
    (hB : Submodule.span K (Set.range x.2.1) = ⊤)
    (hC : Submodule.span K (Set.range x.2.2) = ⊤) :
    a * b * c + a ^ 2 + b ^ 2 + c ^ 2 ≤
      (a + b + c - 2) * r + 2 * min a (min b c) := by
  have hp := finrank_pairSpan_bounds x hzero
  rw [hA, hB, hC] at hp
  simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at hp
  have hAr : a ≤ r := by simpa using finrank_le_of_span_eq_top hA
  have hBr : b ≤ r := by simpa using finrank_le_of_span_eq_top hB
  have hCr : c ≤ r := by simpa using finrank_le_of_span_eq_top hC
  have hz := finrank_zeroSpan_ge_max_pairSpan x hne
  have hz₁ := (le_max_left _ _).trans hz
  have hz₂ := (le_max_left _ _).trans ((le_max_right _ _).trans hz)
  have hz₃ := (le_max_right _ _).trans ((le_max_right _ _).trans hz)
  exact interior_arithmetic a b c r _ _ _ _ _ ha hb hc
    (by omega) (by omega) (by omega) hz₁ hz₂ hz₃ (tangent_dimension_bound x hfull)

/-- Matrix units in the first two factors, with a zero third factor,
form a regular decomposition of zero of length `a * b`.

No positivity assumptions on the format are needed. The third component of
the differential sends arbitrary coefficient vectors to arbitrary tensors.
-/
theorem exists_rdz_ab (a b c : ℕ) :
    ∃ x : FactorSpace K a b c (a * b),
      addMap x = 0 ∧ rdzTangentSubmodule x = ⊤ := by
  classical
  let e : Fin a × Fin b ≃ Fin (a * b) := finProdFinEquiv
  let x : FactorSpace K a b c (a * b) :=
    (fun t => Pi.single (e.symm t).1 1,
     fun t => Pi.single (e.symm t).2 1,
     fun _ => 0)
  refine ⟨x, ?_, ?_⟩
  · ext k i j
    simp [addMap, x]
  · apply (rdzTangentSubmodule_eq_top_iff x).mpr
    intro T
    refine ⟨(0, 0, fun t k => T k (e.symm t).1 (e.symm t).2), ?_⟩
    ext k i j
    change (∑ t, (0 * x.2.1 t j * x.2.2 t k +
      x.1 t i * 0 * x.2.2 t k + x.1 t i * x.2.1 t j *
        T k (e.symm t).1 (e.symm t).2)) = T k i j
    rw [← e.sum_comp]
    simp [x, Fintype.sum_prod_type, Pi.single_apply, mul_ite, ite_mul]


private theorem projected_tangent_full {a b c d r : ℕ}
    (x : FactorSpace K a b c r) (p : (Fin a → K) →ₗ[K] (Fin d → K))
    (hp : Function.Surjective p) (hx : rdzTangentSubmodule x = ⊤) :
    rdzTangentSubmodule (fun t => p (x.1 t), x.2.1, x.2.2) = ⊤ := by
  apply (rdzTangentSubmodule_eq_top_iff _).mpr
  intro T
  choose v hv using fun j k => hp (fun i => T k i j)
  obtain ⟨z, hz⟩ := (rdzTangentSubmodule_eq_top_iff x).mp hx (fun k i j => v j k i)
  refine ⟨(fun t => p (z.1 t), z.2.1, z.2.2), ?_⟩
  ext k i j
  have h := congrArg (fun f => p f i) (congrArg (fun f i => f k i j) hz)
  change (∑ t, (p (z.1 t) i * x.2.1 t j * x.2.2 t k +
    p (x.1 t) i * z.2.1 t j * x.2.2 t k +
    p (x.1 t) i * x.2.1 t j * z.2.2 t k)) = T k i j
  rw [← congrFun (hv j k) i]
  convert h using 1
  change _ = p (fun i => ∑ t, (z.1 t i * x.2.1 t j * x.2.2 t k +
    x.1 t i * z.2.1 t j * x.2.2 t k + x.1 t i * x.2.1 t j * z.2.2 t k)) i
  have he : (fun i => ∑ t, (z.1 t i * x.2.1 t j * x.2.2 t k +
      x.1 t i * z.2.1 t j * x.2.2 t k + x.1 t i * x.2.1 t j * z.2.2 t k)) =
      ∑ t, ((x.2.1 t j * x.2.2 t k) • z.1 t +
        (z.2.1 t j * x.2.2 t k) • x.1 t +
        (x.2.1 t j * z.2.2 t k) • x.1 t) := by
    ext i
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [he]
  simp only [map_sum, map_add, map_smul, Finset.sum_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro t _
  ring


private theorem finrank_span_except {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] {r : ℕ} (v : Fin r → V) (S : Submodule K V)
    (J : Finset (Fin r)) (h : ∀ t, t ∉ J → v t ∈ S) :
    finrank K (Submodule.span K (Set.range v)) ≤ finrank K S + J.card := by
  classical
  let W := Submodule.span K (Set.range (fun t : J => v t))
  have hle : Submodule.span K (Set.range v) ≤ S ⊔ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    by_cases ht : t ∈ J
    · exact (show W ≤ S ⊔ W from le_sup_right) (Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩)
    · exact (show S ≤ S ⊔ W from le_sup_left) (h t ht)
  have hdim : finrank K W ≤ J.card := by
    simpa [W, Set.finrank] using (finrank_range_le_card (R := K) (fun t : J => v t))
  exact (Submodule.finrank_mono hle).trans
    ((Submodule.finrank_add_le_finrank_add_finrank S W).trans (by omega))

private theorem exists_mode_projection {a : ℕ} (A : Submodule K (Fin a → K)) :
    ∃ p : (Fin a → K) →ₗ[K] (Fin (a - finrank K A) → K),
      Function.Surjective p ∧ ∀ u ∈ A, p u = 0 := by
  have hd : finrank K ((Fin a → K) ⧸ A) = a - finrank K A := by
    have h := A.finrank_quotient_add_finrank
    simp only [Module.finrank_pi, Fintype.card_fin] at h
    omega
  let e := (Module.finBasisOfFinrankEq K ((Fin a → K) ⧸ A) hd).equivFun
  refine ⟨e.toLinearMap.comp A.mkQ, e.surjective.comp A.mkQ_surjective, ?_⟩
  intro u hu
  change e (A.mkQ u) = 0
  rw [show A.mkQ u = 0 from (Submodule.Quotient.mk_eq_zero A).mpr hu, map_zero]


private theorem quotient_dimension_bound {a b c d r s k : ℕ}
    (x : FactorSpace K a b c r) (p : (Fin a → K) →ₗ[K] (Fin d → K))
    (hp : Function.Surjective p) (hx : rdzTangentSubmodule x = ⊤)
    (hpair : finrank K (rdzPairSpan x.2.1 x.2.2) ≤ s + k)
    (J₂ J₃ : Finset (Fin r))
    (h₂ : ∀ t, t ∉ J₂ → (fun i j => p (x.1 t) i * x.2.2 t j) = 0)
    (h₃ : ∀ t, t ∉ J₃ → (fun i j => p (x.1 t) i * x.2.1 t j) = 0) :
    d * b * c ≤ d * (s + k) + b * J₂.card + c * J₃.card := by
  let y : FactorSpace K d b c r := (fun t => p (x.1 t), x.2.1, x.2.2)
  have h := tangent_dimension_bound y (projected_tangent_full x p hp hx)
  have h₂' : finrank K (rdzPairSpan y.1 y.2.2) ≤ J₂.card := by
    convert! finrank_span_except (K := K) (fun t i j => p (x.1 t) i * x.2.2 t j) ⊥ J₂
        (fun t ht => by simpa only [Submodule.mem_bot] using h₂ t ht) using 1
    simp only [finrank_bot, zero_add]
  have h₃' : finrank K (rdzPairSpan y.1 y.2.1) ≤ J₃.card := by
    convert! finrank_span_except (K := K) (fun t i j => p (x.1 t) i * x.2.1 t j) ⊥ J₃
        (fun t ht => by simpa only [Submodule.mem_bot] using h₃ t ht) using 1
    simp only [finrank_bot, zero_add]
  have h₁' : d * finrank K (rdzPairSpan y.2.1 y.2.2) ≤ d * (s + k) :=
    Nat.mul_le_mul_left d hpair
  nlinarith [Nat.mul_le_mul_left b h₂', Nat.mul_le_mul_left c h₃']

private theorem tangent_swap_full {a b c r : ℕ} (x : FactorSpace K a b c r)
    (hx : rdzTangentSubmodule x = ⊤) :
    rdzTangentSubmodule (x.2.1, x.1, x.2.2) = ⊤ := by
  apply (rdzTangentSubmodule_eq_top_iff _).mpr
  intro T
  obtain ⟨z, hz⟩ := (rdzTangentSubmodule_eq_top_iff x).mp hx (fun k i j => T k j i)
  refine ⟨(z.2.1, z.1, z.2.2), ?_⟩
  ext k j i
  convert congrFun (congrFun (congrFun hz k) i) j using 1
  change (∑ t : Fin r, _) = ∑ t : Fin r, _
  apply Finset.sum_congr rfl
  intro t _
  ring

private theorem tangent_rotate_full {a b c r : ℕ} (x : FactorSpace K a b c r)
    (hx : rdzTangentSubmodule x = ⊤) :
    rdzTangentSubmodule (x.2.2, x.1, x.2.1) = ⊤ := by
  apply (rdzTangentSubmodule_eq_top_iff _).mpr
  intro T
  obtain ⟨z, hz⟩ := (rdzTangentSubmodule_eq_top_iff x).mp hx (fun k i j => T j k i)
  refine ⟨(z.2.2, z.1, z.2.1), ?_⟩
  ext j k i
  convert congrFun (congrFun (congrFun hz k) i) j using 1
  change (∑ t : Fin r, _) = ∑ t : Fin r, _
  apply Finset.sum_congr rfl
  intro t _
  ring

private theorem quotient_cost_outer (m q p r d R : ℤ)
    (hm : 2 ≤ m) (hq : 2 ≤ q) (hmp : m ≤ p) (hr : r < m * q)
    (hd : 0 ≤ d) (hdm : d < m) (hR : 0 ≤ R)
    (hquot : d * (q * p - r + m - d) ≤ (p - d) * R) :
    m * d ≤ (m - 1) * R := by
  by_cases hd0 : d = 0
  · subst d
    nlinarith
  have hd1 : 1 ≤ d := by omega
  let g := q * p - r + m - d
  have hg : 0 < g := by
    dsimp [g]
    nlinarith [mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ p - m by omega)]
  have hcoef : 0 ≤ (m - 1) * q - m := by
    nlinarith [mul_nonneg (show 0 ≤ m - 2 by omega) (show 0 ≤ q - 2 by omega)]
  have hgap : m * (p - d) ≤ (m - 1) * g := by
    dsimp [g]
    nlinarith [mul_nonneg (show 0 ≤ p - m by omega) hcoef,
      mul_nonneg (show 0 ≤ m - 1 by omega) (show 0 ≤ m * q - 1 - r by omega)]
  have hleft := mul_le_mul_of_nonneg_left hquot (show 0 ≤ m by omega)
  have hright := mul_le_mul_of_nonneg_right hgap hR
  change d * g ≤ (p - d) * R at hquot
  nlinarith

private theorem quotient_cost_last (m q p r d R : ℤ)
    (hm : 2 ≤ m) (hpm : p ≤ m) (hr : r < q * p)
    (hd : 0 ≤ d) (hdm : d < m) (hR : 0 ≤ R)
    (hquot : d * (q * p - r + m - d) ≤ (p - d) * R) :
    m * d ≤ (m - 1) * R := by
  by_cases hd0 : d = 0
  · subst d
    nlinarith
  have hd1 : 1 ≤ d := by omega
  let g := q * p - r + m - d
  have hg : 0 < g := by dsimp [g]; omega
  have hgap : m * (p - d) ≤ (m - 1) * g := by
    dsimp [g]
    nlinarith [mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m - p by omega),
      mul_nonneg (show 0 ≤ m - 1 by omega) (show 0 ≤ q * p - 1 - r by omega)]
  have hleft := mul_le_mul_of_nonneg_left hquot (show 0 ≤ m by omega)
  have hright := mul_le_mul_of_nonneg_right hgap hR
  change d * g ≤ (p - d) * R at hquot
  nlinarith

private theorem boundary_arithmetic (a b c r q r₁ r₂ r₃ A B C s₁ s₂ s₃ z D : ℤ)
    (ha : 2 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hA : A ≤ a)
    (hcount : q + r₁ + r₂ + r₃ = r)
    (h₁ : s₁ + A ≤ q) (h₂ : s₂ + B ≤ q) (h₃ : s₃ + C ≤ q)
    (hz : s₁ ≤ z)
    (hcost : a * (a - A) + b * (b - B) + c * (c - C) ≤
      (b + c - 2) * r₁ + (a + c - 2) * r₂ + (a + b - 2) * r₃)
    (hD : D + 2 * z ≤ a * s₁ + b * s₂ + c * s₃ +
      a * r₁ + b * r₂ + c * r₃) :
    D + a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c - 2) * r + 2 * a := by
  have h₁' := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ a - 2 by omega)
  have h₂' := mul_le_mul_of_nonneg_left h₂ hb
  have h₃' := mul_le_mul_of_nonneg_left h₃ hc
  have he := congrArg ((a + b + c - 2) * ·) hcount
  nlinarith


private theorem pair_span_restrict_bound {a b r : ℕ}
    (u : Fin r → Fin a → K) (v : Fin r → Fin b → K)
    (I J : Finset (Fin r))
    (hzero : ∀ t, t ∉ I → t ∉ J → u t = 0 ∨ v t = 0) :
    finrank K (rdzPairSpan u v) ≤
      finrank K (rdzPairSpan (fun l => u (I.equivFin.symm l))
        (fun l => v (I.equivFin.symm l))) + J.card := by
  classical
  convert! finrank_span_except (K := K) (fun t i j => u t i * v t j)
    (rdzPairSpan (fun l => u (I.equivFin.symm l))
      (fun l => v (I.equivFin.symm l))) J (fun t ht => ?_) using 1
  by_cases hi : t ∈ I
  · have he : I.equivFin.symm (I.equivFin ⟨t, hi⟩) = ⟨t, hi⟩ :=
      I.equivFin.symm_apply_apply _
    apply Submodule.subset_span
    refine ⟨I.equivFin ⟨t, hi⟩, ?_⟩
    simp only [he]
  · rcases hzero t hi ht with hu | hv
    · have he : (fun i j => u t i * v t j) = 0 := by
        ext i j
        simp [hu]
      rw [he]
      exact Submodule.zero_mem _
    · have he : (fun i j => u t i * v t j) = 0 := by
        ext i j
        simp [hv]
      rw [he]
      exact Submodule.zero_mem _

private theorem finrank_span_range_bounds {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] {q : ℕ} (v : Fin q → V) :
    finrank K (Submodule.span K (Set.range v)) ≤ q ∧
      finrank K (Submodule.span K (Set.range v)) ≤ finrank K V := by
  constructor
  · simpa only [Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := K) v
  · simpa only [finrank_top] using Submodule.finrank_mono
      (show Submodule.span K (Set.range v) ≤ ⊤ from le_top)

private theorem finrank_span_range_pos {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] {q : ℕ} (v : Fin q → V) (t : Fin q) (ht : v t ≠ 0) :
    0 < finrank K (Submodule.span K (Set.range v)) := by
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  exact ⟨⟨v t, Submodule.subset_span ⟨t, rfl⟩⟩, fun h => ht (congrArg Subtype.val h)⟩

private theorem projected_pair_zero {a b d r : ℕ}
    (u : Fin r → Fin a → K) (v : Fin r → Fin b → K)
    (I J : Finset (Fin r)) (p : (Fin a → K) →ₗ[K] (Fin d → K))
    (hp : ∀ t ∈ I, p (u t) = 0)
    (hzero : ∀ t, t ∉ I → t ∉ J → u t = 0 ∨ v t = 0) :
    ∀ t, t ∉ J → (fun i j => p (u t) i * v t j) = 0 := by
  intro t ht
  by_cases hi : t ∈ I
  · ext i j
    simp [hp t hi]
  · rcases hzero t hi ht with hu | hv
    · ext i j
      simp [hu]
    · ext i j
      simp [hv]

set_option maxHeartbeats 2000000 in
/-- The universal boundary-strata lower bound for regular decompositions of zero. -/
theorem rdz_lower_bound_universal {a b c r : ℕ} (x : FactorSpace K a b c r)
    (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hzero : addMap x = 0) (hfull : rdzTangentSubmodule x = ⊤) :
    a * b ≤ r ∨
      a * b * c + a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c - 2) * r + 2 * a := by
  classical
  by_cases hr : a * b ≤ r
  · exact Or.inl hr
  apply Or.inr
  have hrlt : r < a * b := by omega
  let I : Finset (Fin r) := Finset.univ.filter
    (fun t => x.1 t ≠ 0 ∧ x.2.1 t ≠ 0 ∧ x.2.2 t ≠ 0)
  let J₁ : Finset (Fin r) := Finset.univ.filter (fun t => x.1 t = 0)
  let J₂ : Finset (Fin r) := Finset.univ.filter (fun t => x.1 t ≠ 0 ∧ x.2.1 t = 0)
  let J₃ : Finset (Fin r) := Finset.univ.filter
    (fun t => x.1 t ≠ 0 ∧ x.2.1 t ≠ 0 ∧ x.2.2 t = 0)
  let e := I.equivFin.symm
  let y : FactorSpace K a b c I.card :=
    (fun l => x.1 (e l), fun l => x.2.1 (e l), fun l => x.2.2 (e l))
  have hy (l : Fin I.card) : y.1 l ≠ 0 ∧ y.2.1 l ≠ 0 ∧ y.2.2 l ≠ 0 := by
    have h := (e l).property
    simpa only [I, Finset.mem_filter, Finset.mem_univ, true_and] using h
  have he (t : Fin r) (ht : t ∈ I) : ∃ l, (e l : Fin r) = t :=
    ⟨I.equivFin ⟨t, ht⟩, congrArg Subtype.val (I.equivFin.symm_apply_apply _)⟩
  have hout₁ : ∀ t, t ∉ I → t ∉ J₁ → x.2.1 t = 0 ∨ x.2.2 t = 0 := by
    intro t hi hj
    simp only [I, J₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    tauto
  have hout₂ : ∀ t, t ∉ I → t ∉ J₂ → x.1 t = 0 ∨ x.2.2 t = 0 := by
    intro t hi hj
    simp only [I, J₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    tauto
  have hout₃ : ∀ t, t ∉ I → t ∉ J₃ → x.1 t = 0 ∨ x.2.1 t = 0 := by
    intro t hi hj
    simp only [I, J₃, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    tauto
  have hcount : I.card + J₁.card + J₂.card + J₃.card = r := by
    simp only [I, J₁, J₂, J₃, Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _t : Fin r, 1 := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases h₁ : x.1 t = 0 <;> by_cases h₂ : x.2.1 t = 0 <;>
          by_cases h₃ : x.2.2 t = 0 <;> simp [h₁, h₂, h₃]
      _ = r := by simp
  have hyzero : addMap y = 0 := by
    ext k i j
    change (∑ l, x.1 (e l) i * x.2.1 (e l) j * x.2.2 (e l) k) = 0
    rw [e.sum_comp (fun t : I => x.1 t i * x.2.1 t j * x.2.2 t k),
      Finset.sum_coe_sort I (fun t : Fin r => x.1 t i * x.2.1 t j * x.2.2 t k)]
    calc
      _ = ∑ t : Fin r, x.1 t i * x.2.1 t j * x.2.2 t k := by
        apply Finset.sum_subset (Finset.subset_univ I)
        intro t _ ht
        have hz : x.1 t = 0 ∨ x.2.1 t = 0 ∨ x.2.2 t = 0 := by
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          tauto
        rcases hz with h | h | h <;> simp [h]
      _ = 0 := congrFun (congrFun (congrFun hzero k) i) j
  let A := finrank K (Submodule.span K (Set.range y.1))
  let B := finrank K (Submodule.span K (Set.range y.2.1))
  let C := finrank K (Submodule.span K (Set.range y.2.2))
  let s₁ := finrank K (rdzPairSpan y.2.1 y.2.2)
  let s₂ := finrank K (rdzPairSpan y.1 y.2.2)
  let s₃ := finrank K (rdzPairSpan y.1 y.2.1)
  let z := finrank K (rdzZeroSpan y)
  have hAq : A ≤ I.card := (finrank_span_range_bounds (K := K) y.1).1
  have hBq : B ≤ I.card := (finrank_span_range_bounds (K := K) y.2.1).1
  have hCq : C ≤ I.card := (finrank_span_range_bounds (K := K) y.2.2).1
  have hA : A ≤ a := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using
      (finrank_span_range_bounds (K := K) y.1).2
  have hB : B ≤ b := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using
      (finrank_span_range_bounds (K := K) y.2.1).2
  have hC : C ≤ c := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using
      (finrank_span_range_bounds (K := K) y.2.2).2
  have hpair := finrank_pairSpan_bounds y hyzero
  have hs₁ : s₁ + A ≤ I.card := by
    have : s₁ ≤ I.card - A := hpair.1
    omega
  have hs₂ : s₂ + B ≤ I.card := by
    have : s₂ ≤ I.card - B := hpair.2.1
    omega
  have hs₃ : s₃ + C ≤ I.card := by
    have : s₃ ≤ I.card - C := hpair.2.2
    omega
  have hp₁ : finrank K (rdzPairSpan x.2.1 x.2.2) ≤ s₁ + J₁.card :=
    pair_span_restrict_bound x.2.1 x.2.2 I J₁ hout₁
  have hp₂ : finrank K (rdzPairSpan x.1 x.2.2) ≤ s₂ + J₂.card :=
    pair_span_restrict_bound x.1 x.2.2 I J₂ hout₂
  have hp₃ : finrank K (rdzPairSpan x.1 x.2.1) ≤ s₃ + J₃.card :=
    pair_span_restrict_bound x.1 x.2.1 I J₃ hout₃
  have hzle : z ≤ finrank K (rdzZeroSpan x) := by
    apply Submodule.finrank_mono
    unfold rdzZeroSpan
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨(e l : Fin r), rfl⟩
  have hD : a * b * c + 2 * z ≤ a * s₁ + b * s₂ + c * s₃ +
      a * J₁.card + b * J₂.card + c * J₃.card := by
    have h := tangent_dimension_bound x hfull
    nlinarith only [h, hzle, Nat.mul_le_mul_left a hp₁, Nat.mul_le_mul_left b hp₂,
      Nat.mul_le_mul_left c hp₃]
  by_cases hI : I.card = 0
  · have h₁ : s₁ = 0 := by omega
    have h₂ : s₂ = 0 := by omega
    have h₃ : s₃ = 0 := by omega
    have hw : a * J₁.card + b * J₂.card + c * J₃.card ≤ c * r := by
      have heq := congrArg (c * ·) hcount
      rw [hI] at heq
      nlinarith only [heq, Nat.mul_le_mul_right J₁.card (hab.trans hbc),
        Nat.mul_le_mul_right J₂.card hbc]
    have hlt := Nat.mul_lt_mul_of_pos_left hrlt (show 0 < c by omega)
    simp only [h₁, h₂, h₃, mul_zero, zero_add, add_zero] at hD
    nlinarith only [hD, hw, hlt, Nat.zero_le z]
  have hIp : 0 < I.card := by omega
  have hAp : 0 < A := finrank_span_range_pos (K := K) y.1 ⟨0, hIp⟩ (hy ⟨0, hIp⟩).1
  have hBp : 0 < B := finrank_span_range_pos (K := K) y.2.1 ⟨0, hIp⟩ (hy ⟨0, hIp⟩).2.1
  have hCp : 0 < C := finrank_span_range_pos (K := K) y.2.2 ⟨0, hIp⟩ (hy ⟨0, hIp⟩).2.2
  have hmem {n : ℕ} (u : Fin r → Fin n → K) (t : Fin r) (ht : t ∈ I) :
      u t ∈ Submodule.span K (Set.range (fun l : Fin I.card => u (e l))) := by
    obtain ⟨l, hl⟩ := he t ht
    exact Submodule.subset_span ⟨l, congrArg u hl⟩
  obtain ⟨p₁, hp₁surj, hp₁zero⟩ :=
    exists_mode_projection (Submodule.span K (Set.range y.1))
  obtain ⟨p₂, hp₂surj, hp₂zero⟩ :=
    exists_mode_projection (Submodule.span K (Set.range y.2.1))
  obtain ⟨p₃, hp₃surj, hp₃zero⟩ :=
    exists_mode_projection (Submodule.span K (Set.range y.2.2))
  have hp₁I : ∀ t ∈ I, p₁ (x.1 t) = 0 := fun t ht => hp₁zero _ (hmem x.1 t ht)
  have hp₂I : ∀ t ∈ I, p₂ (x.2.1 t) = 0 := fun t ht => hp₂zero _ (hmem x.2.1 t ht)
  have hp₃I : ∀ t ∈ I, p₃ (x.2.2 t) = 0 := fun t ht => hp₃zero _ (hmem x.2.2 t ht)
  have hQ₁ := quotient_dimension_bound x p₁ hp₁surj hfull hp₁ J₂ J₃
    (projected_pair_zero x.1 x.2.2 I J₂ p₁ hp₁I hout₂)
    (projected_pair_zero x.1 x.2.1 I J₃ p₁ hp₁I hout₃)
  have hQ₂ := quotient_dimension_bound (x.2.1, x.1, x.2.2) p₂ hp₂surj
    (tangent_swap_full x hfull) hp₂ J₁ J₃
    (projected_pair_zero x.2.1 x.2.2 I J₁ p₂ hp₂I hout₁)
    (projected_pair_zero x.2.1 x.1 I J₃ p₂ hp₂I
      (fun t hi hj => (hout₃ t hi hj).symm))
  have hQ₃ := quotient_dimension_bound (x.2.2, x.1, x.2.1) p₃ hp₃surj
    (tangent_rotate_full x hfull) hp₃ J₁ J₂
    (projected_pair_zero x.2.2 x.2.1 I J₁ p₃ hp₃I
      (fun t hi hj => (hout₁ t hi hj).symm))
    (projected_pair_zero x.2.2 x.1 I J₂ p₃ hp₃I
      (fun t hi hj => (hout₂ t hi hj).symm))
  have hcountZ : (I.card : ℤ) + J₁.card + J₂.card + J₃.card = r := by exact_mod_cast hcount
  have hs₁Z : (s₁ : ℤ) + A ≤ I.card := by exact_mod_cast hs₁
  have hs₂Z : (s₂ : ℤ) + B ≤ I.card := by exact_mod_cast hs₂
  have hs₃Z : (s₃ : ℤ) + C ≤ I.card := by exact_mod_cast hs₃
  have hQ₁Z : ((a : ℤ) - A) * b * c ≤
      ((a : ℤ) - A) * (s₁ + (J₁.card : ℤ)) + b * (J₂.card : ℤ) + c * (J₃.card : ℤ) := by
    have hh : (↑(a - A) : ℤ) * b * c ≤
        (↑(a - A) : ℤ) * (s₁ + (J₁.card : ℤ)) + b * (J₂.card : ℤ) + c * (J₃.card : ℤ) := by
      exact_mod_cast hQ₁
    rwa [Nat.cast_sub hA] at hh
  have hQ₂Z : ((b : ℤ) - B) * a * c ≤
      ((b : ℤ) - B) * (s₂ + (J₂.card : ℤ)) + a * (J₁.card : ℤ) + c * (J₃.card : ℤ) := by
    have hh : (↑(b - B) : ℤ) * a * c ≤
        (↑(b - B) : ℤ) * (s₂ + (J₂.card : ℤ)) + a * (J₁.card : ℤ) + c * (J₃.card : ℤ) := by
      exact_mod_cast hQ₂
    rwa [Nat.cast_sub hB] at hh
  have hQ₃Z : ((c : ℤ) - C) * a * b ≤
      ((c : ℤ) - C) * (s₃ + (J₃.card : ℤ)) + a * (J₁.card : ℤ) + b * (J₂.card : ℤ) := by
    have hh : (↑(c - C) : ℤ) * a * b ≤
        (↑(c - C) : ℤ) * (s₃ + (J₃.card : ℤ)) + a * (J₁.card : ℤ) + b * (J₂.card : ℤ) := by
      exact_mod_cast hQ₃
    rwa [Nat.cast_sub hC] at hh
  have hc₁ : (a : ℤ) * (a - (A : ℤ)) ≤
      (a - 1 : ℤ) * ((J₂.card : ℤ) + J₃.card) := by
    apply quotient_cost_outer a b c r ((a : ℤ) - A) ((J₂.card : ℤ) + J₃.card)
      (by exact_mod_cast ha) (by exact_mod_cast (show 2 ≤ b by omega))
      (by exact_mod_cast hab.trans hbc) (by exact_mod_cast hrlt)
      (by omega) (by omega) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hs₁Z (show 0 ≤ (a : ℤ) - A by omega)
    have heq := congrArg (((a : ℤ) - A) * ·) hcountZ
    nlinarith only [hQ₁Z, hmul, heq, mul_nonneg (show 0 ≤ (c : ℤ) - b by omega)
      (show 0 ≤ (J₂.card : ℤ) by positivity)]
  have hc₂ : (b : ℤ) * (b - (B : ℤ)) ≤
      (b - 1 : ℤ) * ((J₁.card : ℤ) + J₃.card) := by
    apply quotient_cost_outer b a c r ((b : ℤ) - B) ((J₁.card : ℤ) + J₃.card)
      (by exact_mod_cast (show 2 ≤ b by omega)) (by exact_mod_cast ha)
      (by exact_mod_cast hbc) (by exact_mod_cast (by simpa [mul_comm] using hrlt))
      (by omega) (by omega) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hs₂Z (show 0 ≤ (b : ℤ) - B by omega)
    have heq := congrArg (((b : ℤ) - B) * ·) hcountZ
    nlinarith only [hQ₂Z, hmul, heq, mul_nonneg (show 0 ≤ (c : ℤ) - a by omega)
      (show 0 ≤ (J₁.card : ℤ) by positivity)]
  have hc₃ : (c : ℤ) * (c - (C : ℤ)) ≤
      (c - 1 : ℤ) * ((J₁.card : ℤ) + J₂.card) := by
    apply quotient_cost_last c a b r ((c : ℤ) - C) ((J₁.card : ℤ) + J₂.card)
      (by exact_mod_cast (show 2 ≤ c by omega)) (by exact_mod_cast hbc)
      (by exact_mod_cast hrlt) (by omega) (by omega) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hs₃Z (show 0 ≤ (c : ℤ) - C by omega)
    have heq := congrArg (((c : ℤ) - C) * ·) hcountZ
    nlinarith only [hQ₃Z, hmul, heq, mul_nonneg (show 0 ≤ (b : ℤ) - a by omega)
      (show 0 ≤ (J₁.card : ℤ) by positivity)]
  have hz : s₁ ≤ z := (le_max_left _ _).trans (finrank_zeroSpan_ge_max_pairSpan y hy)
  have hDZ : (a : ℤ) * b * c + 2 * z ≤
      a * (s₁ : ℤ) + b * (s₂ : ℤ) + c * (s₃ : ℤ) +
      a * (J₁.card : ℤ) + b * (J₂.card : ℤ) + c * (J₃.card : ℤ) := by
    exact_mod_cast hD
  have hfinal := boundary_arithmetic (a : ℤ) b c r I.card J₁.card J₂.card J₃.card
    A B C s₁ s₂ s₃ z (a * b * c)
    (by exact_mod_cast ha) (by positivity) (by positivity) (by exact_mod_cast hA)
    hcountZ hs₁Z hs₂Z hs₃Z (by exact_mod_cast hz)
    (by nlinarith only [hc₁, hc₂, hc₃]) hDZ
  have hσ : (↑(a + b + c - 2) : ℤ) = a + b + c - 2 := by omega
  have hgoal : (↑(a * b * c + a ^ 2 + b ^ 2 + c ^ 2) : ℤ) ≤
      ↑((a + b + c - 2) * r + 2 * a) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hσ]
    exact hfinal
  exact_mod_cast hgoal

/-- The strengthened lower bound holds on every boundary stratum of a cube. -/
theorem rdz_lower_bound_cube {n r : ℕ} (x : FactorSpace K n n n r)
    (hn : 2 ≤ n) (hzero : addMap x = 0) (hfull : rdzTangentSubmodule x = ⊤) :
    n ^ 3 + 3 * n ^ 2 ≤ (3 * n - 2) * r + 2 * n := by
  rcases rdz_lower_bound_universal x hn le_rfl le_rfl hzero hfull with hr | h
  · have hmul := Nat.mul_le_mul_left (3 * n - 2) hr
    have hσ : 3 * n - 2 + 2 = 3 * n := by omega
    have heq := congrArg (· * (n * n)) hσ
    by_cases h₂ : n = 2
    · subst n
      norm_num at hmul ⊢
      omega
    have h₃ : 3 ≤ n := by omega
    have hcub := Nat.mul_le_mul_right (n * n) h₃
    nlinarith only [hmul, heq, hcub, Nat.zero_le (n * n), Nat.zero_le n]
  · have heq : n + n + n = 3 * n := by omega
    rw [heq] at h
    nlinarith only [h]

/-- No regular zero decomposition of a five-dimensional cube has length at most fourteen. -/
theorem no_rdz_555_le_14 {r : ℕ} (hr : r ≤ 14) (x : FactorSpace K 5 5 5 r)
    (hzero : addMap x = 0) : rdzTangentSubmodule x ≠ ⊤ := by
  intro hfull
  have h := rdz_lower_bound_cube x (by decide) hzero hfull
  norm_num at h
  omega

end TensorRankCore
