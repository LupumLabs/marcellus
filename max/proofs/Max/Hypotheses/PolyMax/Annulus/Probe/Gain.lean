import Max.Hypotheses.PolyMax.Annulus.Probe.Curve

/-! # Controlling the loss in the marked margin for one auxiliary site -/

namespace Max.Hypotheses.PolyMax.Annulus.Probe

open Finset Distance

set_option autoImplicit false
noncomputable section

variable {n t : ℕ} {H : ℝ} {p : Fin n → Space}

private theorem lift_upper (big : 8 ≤ H) (cap : (t:ℝ) ≤ H) :
    ‖lift (coords (curve t))‖ ≤ H^8 := by
  have one : 1 ≤ H := by linarith
  have le : 2 ≤ H^4 := by
    exact (show 2 ≤ H by linarith).trans (le_self_pow₀ one (by decide))
  have h := column_le (p := fun _ : Fin 1 => curve t) le (fun _ => curve_upper big cap) 0
  rw [column, ← pow_mul] at h
  exact h

private theorem payment {x y : Ambient} {a : ℂ} {L : Ambient →ₗ[ℂ] ℂ}
    (big : 8 ≤ H) (old : L y = 0) (bd : ∀ z, ‖L z‖ ≤ 4 * ‖z‖)
    (sep : 1 / H^115 ≤ ‖L x‖) (small : ‖x‖ ≤ H^8) :
    ‖a‖ ≤ H^130 * ‖a • x + y‖ ∧ ‖y‖ ≤ H^130 * ‖a • x + y‖ := by
  have pos : 0 < H := by linarith
  have one : 1 ≤ H := by linarith
  let z := a • x + y
  have first : ‖a‖ ≤ H^116 * ‖z‖ := by
    have h := bd z
    change ‖L (a • x + y)‖ ≤ _ at h
    rw [map_add,old,add_zero,map_smul,norm_smul] at h
    have low := (mul_le_mul_of_nonneg_left sep (norm_nonneg a)).trans h
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at low
    exact low.trans (calc
      4 * ‖z‖ * H^115 ≤ H * ‖z‖ * H^115 := by gcongr; linarith
      _ = _ := by ring)
  refine ⟨first.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ one (by decide)) (norm_nonneg _)),?_⟩
  have step : 1 + H^124 ≤ H^130 := calc
    _ ≤ H^124 + H^124 := by gcongr; exact one_le_pow₀ one
    _ ≤ H^6 * H^124 := by
      rw [← two_mul]
      gcongr
      exact (show 2 ≤ H by linarith).trans (le_self_pow₀ one (by decide))
    _ = _ := by ring
  calc
    ‖y‖ = ‖z - a • x‖ := by simp [z]
    _ ≤ ‖z‖ + ‖a • x‖ := norm_sub_le _ _
    _ ≤ ‖z‖ + H^116 * ‖z‖ * H^8 := by
      rw [norm_smul]
      exact add_le_add le_rfl (mul_le_mul first small (norm_nonneg _) ((norm_nonneg a).trans first))
    _ = (1+H^124) * ‖z‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right step (norm_nonneg _)

/-- The cost of inserting one probe is a fixed power of the node bound. -/
theorem Separates.gain (sep : Separates p H t) (big : 8 ≤ H) (cap : (t:ℝ) ≤ H)
    {s : Finset (Option (Fin n))} (hs : s.card ≤ 3) (a : ℂ) (c : Option (Fin n) → ℂ) :
    let y := ∑ j ∈ s, c j • column p j
    let z := a • lift (coords (curve t)) + y
    ‖a‖ ≤ H^130 * ‖z‖ ∧ ‖y‖ ≤ H^130 * ‖z‖ := by
  obtain ⟨L,zero,bd,low⟩ := sep s hs
  refine payment big ?_ bd low (lift_upper big cap)
  rw [map_sum]
  apply sum_eq_zero
  intro i hi
  rw [map_smul,zero i hi,smul_zero]

end
end Max.Hypotheses.PolyMax.Annulus.Probe
