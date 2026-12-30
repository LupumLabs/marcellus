import Max.Hypotheses.PolyMax.Conditioned.Anchored
import Max.Hypotheses.PolyMax.Conditioned.Estimate

/-! # A chart-wide polynomial separating two field levels -/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Packing.Charts Parabolic MvPolynomial

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {y : Space} {ε τ : ℝ}
    {c : Chart Space} {P : Polynomial ℝ}

private theorem compare (h : Accurate P ε) (g : Domain p c y)
    (active : ∃ j, q j ≠ 0) (pos : 0 < τ) (fine : 8192 * ε ≤ τ) :
    let w := dist y c.center * slope p q y
    let t := 3 * τ / 16 * size c P p q y
    0 < t ∧ (‖field p q y‖ ≤ τ / 16 * w → ‖vector c P p q y‖ < t) ∧
      (‖vector c P p q y‖ < t → ‖field p q y‖ < τ / 2 * w) := by
  intro w t
  have hw : 0 < w := mul_pos g.radial (slope_pos active g.away)
  have lo : w ≤ 2 * size c P p q y := (h.size g q).1
  have hi : size c P p q y ≤ 2 * w := (h.size g q).2
  have err : ‖vector c P p q y - field p q y‖ ≤ τ / 64 * w :=
    (h.vector g q).trans (mul_le_mul_of_nonneg_right (by linarith [h.nonneg]) hw.le)
  have s : 0 < size c P p q y := by linarith
  have tw := mul_pos pos hw
  refine ⟨by unfold t; positivity, fun a => ?_, fun a => ?_⟩
  · have e := norm_sub_norm_le (vector c P p q y) (field p q y)
    unfold t
    linarith only [a,err,e,tw,mul_le_mul_of_nonneg_left lo pos.le]
  · have e := norm_sub_norm_le (field p q y) (vector c P p q y)
    rw [norm_sub_rev] at e
    unfold t at a
    linarith only [a,err,e,tw,mul_le_mul_of_nonneg_left hi pos.le]

def degree (L : ℕ) := 2 * (8 * (77 * (L+36)) + 10)

/-- The accepted set contains the low-field core and excludes the high
level. Only points satisfying the chart's distance bounds are tested. -/
theorem separator (c : Chart Space) (active : ∃ j, q j ≠ 0) (p : Fin n → Space)
    (L : ℕ) (fine : ((2 : ℝ)^L)⁻¹ ≤ τ) :
    ∃ Q : MvPolynomial (Fin 3) ℝ, Q.totalDegree ≤ degree L ∧
      ∀ z, let y := point c.center z
        let w := dist y c.center * slope p q y
        Domain p c y →
        (‖field p q y‖ ≤ τ / 16 * w → 0 < eval z Q) ∧
        (0 < eval z Q → ‖field p q y‖ < τ / 2 * w) := by
  obtain ⟨P,deg,err⟩ := approximate_anchored_degree (L+13)
  let ε := ((2 : ℝ)^(L+13))⁻¹
  have bits : 8192 * ε = ((2 : ℝ)^L)⁻¹ := by
    unfold ε
    rw [pow_add]
    norm_num
    field_simp
  have small : ε ≤ 1/64 := by
    have le : ((2 : ℝ)^L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  have h : Accurate P ε := ⟨by unfold ε; positivity, small,err⟩
  obtain ⟨Q,le,pass⟩ := test c P p q deg (3*τ/16)
  refine ⟨Q,le,?_⟩
  intro z y w g
  have pos : 0 < τ := lt_of_lt_of_le (by positivity) fine
  obtain ⟨hs,low,high⟩ := compare h g active pos (bits.le.trans fine)
  have iff := pass z g.radial hs
  exact ⟨iff.mpr ∘ low, high ∘ iff.mp⟩

end
end Max.Hypotheses.PolyMax.Conditioned
