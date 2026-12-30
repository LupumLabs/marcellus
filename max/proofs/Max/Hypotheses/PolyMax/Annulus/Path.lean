import Max.Hypotheses.PolyMax.Annulus.Path.Bounds
import Max.Hypotheses.PolyMax.Annulus.Path.Crossings

/-! # Distance ratios along paths with few level crossings -/

namespace Max.Hypotheses.PolyMax.Annulus.Path

set_option autoImplicit false

/-- Integrate the crossing bound in logarithmic coordinates. -/
theorem log_change {n : ℕ} {f : Fin n → ℝ} {b B : ℝ} {k : ℕ}
    (hb : 0 < b) (hB : b ≤ B) (lo : ∀ i, b ≤ f i) (hi : ∀ i, f i ≤ B)
    (cut : ∀ t : ℝ, crossings {i | f i ≤ t} ≤ k) :
    ∑ i, |Real.log (f (src i)) - Real.log (f (dst i))| ≤ (k : ℝ) * Real.log (B/b) := by
  have pos (i : Fin n) := hb.trans_le (lo i)
  rw [Real.log_div (hb.trans_le hB).ne' hb.ne']
  refine sum_abs_sub_le (f := fun i => Real.log (f i)) (Real.log_le_log hb hB)
    (fun i => Real.log_le_log hb (lo i)) (fun i => Real.log_le_log (pos i) (hi i)) ?_
  intro t
  simpa only [Real.log_le_iff_le_exp (pos _)] using cut (Real.exp t)

/-- The normalized squared moduli may use any common positive scale. The bound
only needs sublevel crossing counts for these normalized values. -/
theorem variation_le {n : ℕ} {r : Fin n → ℂ} {f : Fin n → ℝ} {b B c : ℝ} {k : ℕ}
    (hb : 0 < b) (hB : b ≤ B) (hc : 0 < c) (ratio : ∀ i, ‖r i‖ ^ 2 = c * f i)
    (lo : ∀ i, b ≤ f i) (hi : ∀ i, f i ≤ B)
    (cut : ∀ t : ℝ, crossings {i | f i ≤ t} ≤ k) :
    variation r ≤ (k : ℝ) * Real.log (B/b) := by
  have pos (i : Fin n) := hb.trans_le (lo i)
  have change (i j : Fin n) :
      Real.log (‖r i / r j‖ ^ 2) = Real.log (f i) - Real.log (f j) := by
    rw [norm_div, div_pow, ratio, ratio, mul_div_mul_left _ _ hc.ne',
      Real.log_div (pos i).ne' (pos j).ne']
  unfold variation
  simp_rw [change]
  exact log_change hb hB lo hi cut

end Max.Hypotheses.PolyMax.Annulus.Path
