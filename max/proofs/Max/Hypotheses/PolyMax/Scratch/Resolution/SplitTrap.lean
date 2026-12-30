import Max.Hypotheses.PolyMax.Scratch.Resolution.SplitChord

/-! # Trapping an entire component from one derivative estimate

At relative threshold τ ≤ 2^−(2L+24), a single observation with gain
at least 2^−L traps its whole normalized small-field component in the
comparison ball. The estimate uses both endpoint residuals, so it
applies with no exact zero in the component.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.SplitTrap

open Electrostatics Conditioned SplitScale SplitGain Set

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x y : Space}
variable {τ : ℝ}

private theorem threshold (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (fine : τ ≤ ((2:ℝ)^(2*L+24))⁻¹) :
    (2:ℝ)^L * (τ * scale p q x) ≤ slope p q x * reach p x L / 64 := by
  have pos := Component.scale_positive active off
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right fine pos.le) (by positivity : (0:ℝ) ≤ 2^L))
  rw [scale_eq,reach,pow_add,mul_comm 2 L,pow_mul]
  unfold gap
  apply le_of_eq
  field_simp
  ring

theorem boundary (active : ∃ i, q i ≠ 0) (g : Gain p q x L) (hx : x ∈ smallField p q τ)
    (fine : τ ≤ ((2:ℝ)^(2*L+24))⁻¹) (edge : dist x y = reach p x L) :
    y ∉ smallField p q τ := by
  intro hy
  have off := hx.1
  have rp := reach_pos off L
  have tp : 0 < τ := pos_of_mul_pos_left ((norm_nonneg _).trans_lt hx.2)
    (Component.scale_positive active off).le
  have hsc := scale_ratio active off (show dist x y ≤ 2 * reach p x L by linarith)
    (centre off L)
  have lt := hy.2.trans_le (mul_le_mul_of_nonneg_left hsc tp.le)
  let v := fderiv ℝ (field p q) x (y-x)
  have err : ‖field p q y - field p q x - v‖ ≤ ‖v‖/8 :=
    relative active off g (by rw [dist_self]; exact rp.le) edge.le
  have tri : ‖v‖ ≤ ‖field p q x‖ + ‖field p q y‖ + ‖field p q y - field p q x - v‖ := by
    have h := norm_le_norm_sub_add v (field p q y - field p q x)
    rw [norm_sub_rev] at h
    linarith only [h,norm_sub_le (field p q y) (field p q x)]
  have bound : ‖v‖ < 9 * (τ * scale p q x) := by
    linarith only [tri,err,hx.2,lt,mul_pos tp (Component.scale_positive active off)]
  have gain : slope p q x * reach p x L ≤ (2:ℝ)^L * ‖v‖ := by
    rw [← edge,dist_comm,dist_eq_norm]
    exact g _
  have high := gain.trans_lt (mul_lt_mul_of_pos_left bound (by positivity))
  linarith only [high,threshold active off fine,mul_pos (slope_pos active off) rp]

/-- The comparison ball contains the entire component, including distant candidate exits. -/
theorem trapped (active : ∃ i, q i ≠ 0) (g : Gain p q x L) (hx : x ∈ smallField p q τ)
    (fine : τ ≤ ((2:ℝ)^(2*L+24))⁻¹)
    (hy : y ∈ connectedComponentIn (smallField p q τ) x) : dist x y < reach p x L := by
  by_contra! far
  have cont : Continuous (fun z => dist x z) := continuous_const.dist continuous_id
  obtain ⟨z,hz,hit⟩ := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn hx) hy cont.continuousOn
    (show reach p x L ∈ Icc (dist x x) (dist x y) from
      ⟨by rw [dist_self]; exact (reach_pos hx.1 L).le,far⟩)
  exact boundary active g hx fine hit (connectedComponentIn_subset _ _ hz)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.SplitTrap
