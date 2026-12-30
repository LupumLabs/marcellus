import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveIdeal

/-! # Slack on the unit sphere of the identity chart

The operator price permits substitutions of coefficient mass three.
At a single real point of the unit sphere the mass is at most one,
so half of that price already bounds the tail for every d ≥ 1.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveInterior

open MvPolynomial Finset Electrostatics BranchFormShear BranchFlatMoment
open HeightAdaptiveProjected HeightAdaptiveMap HeightAdaptiveOmit
open BranchFormMass (size)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c b w : Space} {r M : ℝ}

theorem value (unit : ‖w‖ = 1) (P : Form) : |eval w P| ≤ size P := by
  have h : UnitBox (fun _ : Unit => w) := by
    intro _ j
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans unit.le
  exact (mass P _).point h ()

theorem tail (h : Bound p q c b r M) (unit : ‖w‖ = 1) (pos : 0 < d) :
    |⟪b,field p q (c+r • w)⟫ - eval w (truncation p q c b r standard d)| ≤
      price p c r M d := by
  have lim := converges h (u := w) (by rw [unit]; norm_num)
  have sum := (hasSum_nat_add_iff' d).mpr lim
  have geom := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right (price p c r M d / 2)
  rw [truncation,compose,usual,map_sum,← Real.norm_eq_abs]
  apply (sum.norm_le_of_bounded geom ?_).trans_eq (by ring)
  intro l
  rw [Real.norm_eq_abs]
  apply (value unit _).trans
  have big : (2:ℝ) ≤ 3^(l+d) := by
    exact (show (2:ℝ) ≤ 3^1 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have nn : 0 ≤ size (row p q c b r (l+d)) := by unfold size; positivity
  linarith only [term (d := d) h l,mul_le_mul_of_nonneg_left big nn]

theorem test (h : Bound p q c b r M) (unit : ‖w‖ = 1)
    (weak : |⟪b,field p q (c+r • w)⟫| ≤ price p c r M d) :
    |eval w (truncation p q c b r standard d)| ≤ 2*price p c r M d := by
  rcases Nat.eq_zero_or_pos d with zero|pos
  · have nn := (abs_nonneg _).trans weak
    rw [zero] at nn ⊢
    simpa [truncation] using mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) nn
  simpa only [sub_sub_cancel,two_mul] using
    (abs_sub _ _).trans (add_le_add weak (tail h unit pos))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveInterior
