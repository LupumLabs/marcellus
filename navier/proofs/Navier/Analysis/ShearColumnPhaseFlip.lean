import Navier.Analysis.ShearColumnPhaseSmall

/-!
# Half-period translation and the central interval

Translating y by π changes the first harmonic and the signed reading
by a minus sign. The second harmonic and drift are unchanged.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

open Small

set_option autoImplicit false
noncomputable section

private def halfTurn : Sector →L[ℝ] Sector :=
  ContinuousLinearMap.id ℝ Sector - (2:ℝ) • oddPart

private def parity (j : ℤ) : ℂ := if j % 2 = 1 then -1 else 1

private theorem halfTurn_apply (v : Sector) (j : ℤ) :
    halfTurn v j = parity j * v j := by
  change (v - (2:ℝ) • oddPart v) j = parity j * v j
  simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
    parity, odd_apply]
  split <;> simp [two_smul]

private theorem halfTurn_norm (v : Sector) : ‖halfTurn v‖ = ‖v‖ := by
  have h (j : ℤ) : ‖halfTurn v j‖ = ‖v j‖ := by
    rw [halfTurn_apply, parity]
    split <;> simp
  exact le_antisymm (lp.norm_mono (by norm_num) fun j => (h j).le)
    (lp.norm_mono (by norm_num) fun j => (h j).ge)

private theorem turn_transport (a b c d s : ℝ) (v : Sector) (j : ℤ) :
    advection (-a) b c d s (halfTurn v) j = parity j * advection a b c d s v j := by
  have flip (k : ℤ) (h : k % 2 ≠ j % 2) : parity k = -parity j := by
    unfold parity
    split_ifs <;> first | omega | ring
  simp only [advection, halfTurn_apply, flip (j-1) (by omega), flip (j+1) (by omega),
    show parity (j-2) = parity j by unfold parity; rw [show (j-2)%2 = j%2 by omega],
    show parity (j+2) = parity j by unfold parity; rw [show (j+2)%2 = j%2 by omega]]
  push_cast
  ring

variable {a b c d T : ℝ} {f : ℝ → Sector}

theorem Evolution.flip (flow : Evolution a b c d T f) :
    ∃ g : ℝ → Sector, Evolution (-a) b c d T g ∧ ‖g 0‖^2 = ‖f 0‖^2 ∧
      (g T 1).re = -(f T 1).re := by
  refine ⟨fun s => halfTurn (f s), ⟨halfTurn.continuous.comp_continuousOn flow.state, ?_⟩,
    by rw [halfTurn_norm], by norm_num [halfTurn_apply, parity]⟩
  intro s hs
  obtain ⟨w,hw,row⟩ := flow.row s hs
  refine ⟨halfTurn w, halfTurn.hasFDerivAt.comp_hasDerivAt s hw, fun j => ?_⟩
  have bg : halfTurn background = background := by simp [halfTurn, odd_background]
  have source := turn_transport a b c d s background j
  rw [bg, background_row, background_row] at source
  rw [halfTurn_apply, row, halfTurn_apply, turn_transport, source]
  ring

/-- Keep the peak bracket to six places and charge the odd and even
launch norms separately. The other velocity costs may be dropped. -/
theorem Evolution.central (flow : Evolution a b c d T f) (peak : LinearPeak T)
    (ha : |a| ≤ 0.8) (budget : a^2 + ‖f 0‖^2 ≤ 4) : ‖f T 1‖ ≤ 2.432 := by
  have h : Real.exp T - 1 ≤ 0.912278 := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (-T))
    have one : Real.exp T * Real.exp (-T) = 1 := by
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    linarith only [peak.coordinate.1, one]
  have e : Real.exp (-T)^2 ≤ 0.273463 :=
    (pow_le_pow_left₀ (Real.exp_pos _).le peak.coordinate.2.le 2).trans (by norm_num)
  refine ((flow.first_bound peak.mem.1).trans
    (mul_le_mul_of_nonneg_right e (transfer_nonneg a (f 0) peak.mem.1))).trans ?_
  have t := mul_le_mul ha (show T ≤ 0.648295 by linarith only [peak.time.2])
    peak.mem.1 (by norm_num)
  have charge := mul_le_mul_of_nonneg_right t (allowance_nonneg (f 0))
  have lin := mul_le_mul_of_nonneg_left h (abs_nonneg a)
  have odd := sq_nonneg (0.668 * ‖oddPart (f 0)‖ - 1)
  have even := sq_nonneg (0.668 * ‖f 0 - oddPart (f 0)‖ - 0.8 * 0.648295 * 1.362)
  rw [← sq_abs a] at budget
  unfold transfer
  unfold allowance at charge ⊢
  linarith only [charge, lin, odd, even, split_norm (f 0), budget, ha, sq_nonneg (|a|-0.8)]

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Evolution.flip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Evolution.flip

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Evolution.central' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Evolution.central
