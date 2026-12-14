import Max.Arithmetic.DyadicPencilReturn

/-! The cost of deletion is the first quadratic iterate in the linear orbit. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

open Module Polynomial Submodule

set_option autoImplicit false

noncomputable section

variable {n t k V : ℕ} {h : ℤ}

theorem orbit_stable {E : Type*} [AddCommGroup E] [Module Binary E]
    {s : End Binary E} (v : E) : orbit s v ≤ (orbit s v).comap s := by
  intro x hx
  simpa only [mem_comap, pow_one] using pow_mem_orbit _ _ hx 1

/-- Modulo a stable subspace, one remaining nilpotent generator
measures the codimension by its first vanishing iterate. -/
theorem quotient_length_iff {E : Type*} [AddCommGroup E] [Module Binary E]
    {s : End Binary E} {P : Submodule Binary E} {b : E}
    (hg : P ⊔ orbit s b = ⊤) (hb : Dies s b) (hs : P ≤ P.comap s) :
    finrank Binary (E ⧸ P) ≤ k ↔ (s ^ k) b ∈ P := by
  let u : End Binary (E ⧸ P) := P.mapQ P s hs
  have he (j : ℕ) : (u ^ j) (P.mkQ b) = P.mkQ ((s ^ j) b) := by
    unfold u
    rw [← P.mapQ_pow hs]
    rfl
  have hd : Dies u (P.mkQ b) := by
    obtain ⟨j, hj⟩ := hb
    exact ⟨j, by rw [he, hj, map_zero]⟩
  have ht : orbit u (P.mkQ b) = ⊤ := by
    apply eq_top_iff.mpr
    intro w _
    obtain ⟨v, rfl⟩ := P.mkQ_surjective w
    have hl : P ⊔ orbit s b ≤ (orbit u (P.mkQ b)).comap P.mkQ := by
      rw [sup_le_iff]
      constructor
      · intro x hx
        rw [mem_comap, show P.mkQ x = 0 from (Quotient.mk_eq_zero P).mpr hx]
        exact zero_mem _
      · rw [orbit_le]
        intro j
        rw [mem_comap, ← he]
        exact pow_mem _ _ _
    rw [hg] at hl
    exact hl (mem_top : v ∈ (⊤ : Submodule Binary E))
  have hl : length u (P.mkQ b) = finrank Binary (E ⧸ P) := by
    rw [length, ht, finrank_top]
  rw [← hl, length_le_iff _ _ hd, he, mkQ_apply, Quotient.mk_eq_zero]

private theorem pair_linear (F : ℤ[X]) :
    pair n h F 0 = reduce n h (act n h F (generator n h 1 0)) := by
  simp [pair, act]

private theorem in_linear (v : Q n h) :
    v ∈ orbit (delta n h) (alpha n h) ↔ ∃ F, pair n h F 0 = v := by
  constructor
  · intro hv
    induction hv using span_induction with
    | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      exact ⟨X ^ j, by rw [pair_linear, act_pow, step_pow_reduce]; rfl⟩
    | zero => exact ⟨0, by simp [pair, act]⟩
    | add v w _ _ hv hw =>
      obtain ⟨F, rfl⟩ := hv
      obtain ⟨G, rfl⟩ := hw
      exact ⟨F + G, by rw [← pair_add, add_zero]⟩
    | smul a v _ hv =>
      rcases (show ∀ c : Binary, c = 0 ∨ c = 1 by decide) a with rfl | rfl
      · exact ⟨0, by simp [pair, act]⟩
      · simpa using hv
  · rintro ⟨F, rfl⟩
    rw [pair_linear]
    induction F using Polynomial.induction_on with
    | C a =>
      have hc : act n h (C a) (generator n h 1 0) = a • generator n h 1 0 := by simp [act]
      rw [hc, map_zsmul]
      exact (orbit (delta n h) (alpha n h)).toAddSubgroup.zsmul_mem (self_mem _ _) a
    | add F G hf hg => rw [act_add, map_add]; exact add_mem hf hg
    | monomial k a ih =>
      rw [pow_succ', mul_left_comm, act_mul,
        show ∀ v, act n h X v = (step n h 0 ^ 1) v by intro v; simp [act], step_pow_reduce]
      exact pow_mem_orbit _ _ ih _

theorem simplified_le_iff (n : ℕ) (h : ℤ) (k : ℕ) :
    simplified n h ≤ k ↔ ∃ F, pair n h F (X ^ k) = 0 := by
  rw [simplified, ← linear_space, quotient_length_iff (generated n h) ⟨_, kill_beta n h⟩
    (orbit_stable _), in_linear]
  apply exists_congr
  intro F
  rw [pair_linear, pair, act_pow, map_add, step_pow_reduce]
  exact ⟨fun he => by rw [he]; exact double_zero n h _, fun he =>
    add_right_cancel (he.trans (double_zero n h _).symm)⟩

theorem simplified_return (hh : h ≠ 0) (ht : Returns h t) (n : ℕ) :
    simplified (t + n) h = t + simplified n h := by
  apply le_antisymm
  · obtain ⟨F, hf⟩ := (simplified_le_iff n h _).mp le_rfl
    rw [simplified_le_iff, pow_add]
    exact ⟨X ^ t * F, by rw [pair_shift, pair_return_shift hh ht, hf]⟩
  · obtain ⟨F, hf⟩ := (simplified_le_iff (t + n) h _).mp le_rfl
    obtain ⟨A, B, U, W, rfl, hw, _⟩ := (pair_return hh ht _ _).mp hf
    have h₁ : t ≤ simplified (t + n) h := by
      by_contra! hk
      have hc := congrArg (fun P : ℤ[X] => P.coeff (simplified (t + n) h)) hw
      rw [coeff_X_pow_self, coeff_add, coeff_X_pow_mul', if_neg (by omega), two_mul,
        coeff_add] at hc
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h₁
    rw [hk, pow_add, ← add_zero (X ^ t * X ^ k : ℤ[X]), ← mul_zero (2 : ℤ[X]),
      pair_even, pair_shift, pair_return_shift hh ht] at hf
    rw [hk, Nat.add_le_add_iff_left, simplified_le_iff]
    exact ⟨U, hf⟩

theorem dimension_return (hh : h ≠ 0) (ht : Returns h t) (n : ℕ) :
    finrank Binary (Q (t + n) h) = 2 * t + finrank Binary (Q n h) := by
  rw [← simplified_add, simplified_return hh ht, p_return hh ht, ← simplified_add]
  omega

theorem coupled_return (hh : h ≠ 0) (ht : Returns h t) (n : ℕ) :
    coupled (t + n) h = t + coupled n h := by
  have hc := coupled_add (t + n) h
  rw [dimension_return hh ht, coupled_length_return hh ht] at hc
  have := coupled_add n h
  omega

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
