import Max.Hypotheses.Electrostatics.KernelJetsRadial

/-! # Low moments and contact at a moving strip edge -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Radial

open JetControl Cubic Finset
set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode Ambient} {y : ι → UnitNode Ambient}
  {w : κ → ℝ} {v : ι → ℝ} {r s : ℝ} {D : ℕ}

/-- Keep the physical weights. Clearing the denominator avoids assuming
that either shell, or the off-pole part of the inner shell, has mass. -/
def deficit (q s innerMass outerTwo outerFour : ℝ) : ℝ :=
  35 * (s - 1/5) * (q^2 * innerMass + q * outerTwo) - 12 * (outerFour - q * outerTwo)

/-- Exact remainder in the first-order width bound. Only two zonal rows
are needed, with no restriction on the outer directions. -/
theorem deficit_eq (mom : TwoRadius x y w v r D) (budget : 4 ≤ D) (s : ℝ) :
    deficit (r^2) s (∑ i, v i) (evaluate x w fun u => P₂ (u 2 ^ 2))
      (evaluate x w fun u => P₄ (u 2)) =
    105/2 * r^4 * ∑ i, v i * ((s - (y i).val 2 ^ 2) * (1 - (y i).val 2 ^ 2)) := by
  have h₂ : Band.Layer 1 (fun u : Ambient => P₂ (u 2 ^ 2)) := by
    simpa using OcticProfile.symTwo_layer 1
  have h₄ : Band.Layer 3 (fun u : Ambient => P₄ (u 2)) := by
    simpa [symFour, P₄, ← pow_mul] using symFour_layer 1 0
  rw [deficit, eq_neg_of_add_eq_zero_left (mom.balance 1 (by omega) _ h₂),
    eq_neg_of_add_eq_zero_left (mom.balance 3 (by omega) _ h₄)]
  simp only [evaluate, mul_sum, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold P₂ P₄
  ring

/-- Any active inner site strictly inside the belt incurs a strict loss. -/
theorem edge_contact (mom : TwoRadius x y w v r D) (budget : 4 ≤ D)
    (inner : ∀ i, 0 < v i → (y i).val 2 ^ 2 = 1 ∨ (y i).val 2 ^ 2 ≤ s) :
    let gap := deficit (r^2) s (∑ i, v i) (evaluate x w fun u => P₂ (u 2 ^ 2))
      (evaluate x w fun u => P₄ (u 2))
    0 ≤ gap ∧ (gap = 0 ↔ ∀ i, 0 < v i → (y i).val 2 ^ 2 = 1 ∨ (y i).val 2 ^ 2 = s) := by
  dsimp only
  rw [deficit_eq mom budget]
  have pos : 0 < 105/2 * r^4 := mul_pos (by norm_num) (pow_pos mom.radius.1 _)
  have nn (i : ι) (_ : i ∈ univ) :
      0 ≤ v i * ((s - (y i).val 2 ^ 2) * (1 - (y i).val 2 ^ 2)) := by
    rcases (mom.inner i).eq_or_lt with h | h
    · simp [← h]
    rcases inner i h with pole | belt
    · simp [pole]
    exact mul_nonneg h.le (mul_nonneg (sub_nonneg.mpr belt)
      (by linarith [sphere_eq (y i), sq_nonneg ((y i).val 0), sq_nonneg ((y i).val 1)]))
  refine ⟨mul_nonneg pos.le (sum_nonneg nn), ?_⟩
  rw [mul_eq_zero, or_iff_right pos.ne', sum_eq_zero_iff_of_nonneg nn]
  constructor
  · intro zero i h
    have hz := (mul_eq_zero.mp (zero i (mem_univ _))).resolve_left h.ne'
    exact (mul_eq_zero.mp hz).symm.imp (fun e => (sub_eq_zero.mp e).symm)
      (fun e => (sub_eq_zero.mp e).symm)
  · intro contact i _
    rcases (mom.inner i).eq_or_lt with h | h
    · simp [← h]
    rcases contact i h with e | e <;> simp [e]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Radial
