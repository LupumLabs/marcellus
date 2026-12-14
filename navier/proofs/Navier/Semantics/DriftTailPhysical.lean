import Navier.Semantics.DriftDepthMonotoneTail

namespace Navier.Semantics.DriftDepthMonotone

open Real Set MeasureTheory

set_option autoImplicit false

noncomputable section

/-- The speed on unit depth normalized by the original injected impulse. -/
def unitSpeed (h Q : ℝ) (U : ℝ → ℝ) (x : ℝ) : ℝ := h * U (h * x) / Q

private def unitCumulative (h Q : ℝ) (W : ℝ → ℝ) (x : ℝ) : ℝ := W (h * x) / Q

/-- Every normalized depth interval uses the mass of the same physical profile. -/
theorem unit_mass_eq (h Q a b : ℝ) (U : ℝ → ℝ) :
    (∫ x in a..b, unitSpeed h Q U x) = (∫ y in (h * a)..(h * b), U y) / Q := by
  have scale := intervalIntegral.smul_integral_comp_mul_left U h (a := a) (b := b)
  simp only [smul_eq_mul] at scale
  rw [div_eq_inv_mul, ← scale, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  rw [unitSpeed, div_eq_inv_mul]

/-- The original physical moment is the normalized moment multiplied by the impulse squared. -/
theorem profileMoment_eq_unit {h Q : ℝ} (U : ℝ → ℝ) (impulse : 0 < Q) :
    DriftShearBound.profileMoment h U = Q ^ 2 * DriftShearBound.profileMoment 1 (unitSpeed h Q U) := by
  have scale := intervalIntegral.smul_integral_comp_mul_left
    (fun y => y * U y ^ 2) h (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at scale
  unfold DriftShearBound.profileMoment
  rw [← scale, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [unitSpeed]
  field_simp [impulse.ne']

/-- A normalized deficit and a nonnegative allowance give a signed physical bound. -/
theorem profileMoment_le_of_unit_defect {h Q Qhi a phiHi deltaLo : ℝ} {U : ℝ → ℝ}
    (impulse : 0 < Q) (impulseHi : Q ≤ Qhi) (allowance : 0 ≤ phiHi - deltaLo)
    (phi : primitive a ≤ phiHi)
    (defect : deltaLo ≤ primitive a - DriftShearBound.profileMoment 1 (unitSpeed h Q U)) :
    DriftShearBound.profileMoment h U ≤ Qhi ^ 2 * (phiHi - deltaLo) := by
  have j : DriftShearBound.profileMoment 1 (unitSpeed h Q U) ≤ phiHi - deltaLo := by linarith
  have squares : Q ^ 2 ≤ Qhi ^ 2 := by
    have product := mul_nonneg (sub_nonneg.mpr impulseHi) (show 0 ≤ Qhi + Q by linarith)
    nlinarith only [product]
  calc
    _ = Q ^ 2 * DriftShearBound.profileMoment 1 (unitSpeed h Q U) := profileMoment_eq_unit U impulse
    _ ≤ Q ^ 2 * (phiHi - deltaLo) := mul_le_mul_of_nonneg_left j (sq_nonneg Q)
    _ ≤ _ := mul_le_mul_of_nonneg_right squares allowance

/-- The physical tail mass and fraction certify an upper for this terminal profile. -/
theorem profileMoment_le_of_bed_tail {h Q Qhi ell alo ahi Plo phiHi deltaLo : ℝ}
    {W U : ℝ → ℝ} (depth : 0 < h) (impulse : 0 < Q) (impulseHi : Q ≤ Qhi)
    (ell₀ : 0 ≤ ell) (ell₁ : ell ≤ 1 / 2)
    (contW : ContinuousOn W (Icc 0 h)) (contU : ContinuousOn U (Icc 0 h))
    (surface : W 0 = 0) (mass : ∀ y ∈ Icc 0 h, 0 ≤ W y ∧ W y < Q)
    (positive : ∀ y ∈ Icc 0 h, 0 ≤ U y)
    (depthW : ∀ y ∈ Ioo 0 h, HasDerivAt W (U y) y)
    (enclosed : ReservedEnvelope h Q W U)
    (surviving : (∫ y in 0..h, U y) / Q ∈ Icc alo ahi)
    (lower : 0 ≤ alo - 2 * ell ^ 2) (upper : ahi < 1)
    (bed : ∀ x ∈ Icc (1 - ell) 1, unitSpeed h Q U x ≤ 4 * (1 - x))
    (tail₀ : 0 ≤ Plo) (tail : Plo ≤ ∫ y in (h * (1 - ell))..h, U y)
    (gap : 0 ≤ min (envelope (alo - 2 * ell ^ 2)) (envelope ahi) - 4 * ell * (1 - ell))
    (phi : ∀ a ∈ Icc alo ahi, primitive a ≤ phiHi)
    (delta : deltaLo ≤ Plo / Qhi *
      (min (envelope (alo - 2 * ell ^ 2)) (envelope ahi) - 4 * ell * (1 - ell)))
    (allowance : 0 ≤ phiHi - deltaLo) :
    DriftShearBound.profileMoment h U ≤ Qhi ^ 2 * (phiHi - deltaLo) := by
  have mapped (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : h * x ∈ Icc 0 h :=
    ⟨mul_nonneg depth.le hx.1, mul_le_of_le_one_right depth.le hx.2⟩
  have ch : ContinuousOn (fun x : ℝ => h * x) (Icc 0 1) := by fun_prop
  let w := unitCumulative h Q W
  let v := unitSpeed h Q U
  have cw : ContinuousOn w (Icc 0 1) := (contW.comp ch mapped).div_const Q
  have cv : ContinuousOn v (Icc 0 1) := ((contU.comp ch mapped).const_mul h).div_const Q
  have ws : w 0 = 0 := by simp [w, unitCumulative, surface]
  have wm (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ w x ∧ w x < 1 :=
    ⟨div_nonneg (mass _ (mapped x hx)).1 impulse.le, (div_lt_one impulse).mpr (mass _ (mapped x hx)).2⟩
  have vp (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ v x :=
    div_nonneg (mul_nonneg depth.le (positive _ (mapped x hx))) impulse.le
  have dw (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt w (v x) x := by
    have hx' : h * x ∈ Ioo 0 h :=
      ⟨mul_pos depth hx.1, mul_lt_of_lt_one_right depth hx.2⟩
    refine (((depthW _ hx').comp x ((hasDerivAt_id' x).const_mul h)).div_const Q).congr_deriv ?_
    simp only [v, unitSpeed, mul_one]
    rw [mul_comm (U (h * x)) h]
  have env : ReservedEnvelope 1 1 w v := by
    intro x hx
    simp only [w, v, unitCumulative, unitSpeed, div_one, one_mul]
    calc
      x * (h * U (h * x) / Q) = (h * x * U (h * x)) / Q := by ring
      _ ≤ (Q * envelope (W (h * x) / Q)) / Q :=
        div_le_div_of_nonneg_right (enclosed _ (mapped x hx)) impulse.le
      _ = _ := by field_simp [impulse.ne']
  have complete : (∫ y in 0..h, U y) = W h := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le depth.le contW depthW
      (contU.intervalIntegrable_of_Icc depth.le), surface, sub_zero]
  have wf : w 1 = (∫ y in 0..h, U y) / Q := by
    simp only [w, unitCumulative, mul_one, complete]
  have wInterval : w 1 ∈ Icc alo ahi := wf ▸ surviving
  have vm : Plo / Qhi ≤ ∫ x in (1 - ell)..1, v x := by
    rw [unit_mass_eq, mul_one]
    exact (div_le_div_of_nonneg_left tail₀ impulse impulseHi).trans
      (div_le_div_of_nonneg_right tail impulse.le)
  have deficit := bed_tail_le_terminal_defect ell₀ ell₁ cw cv ws wm vp dw env
    wInterval.1 wInterval.2 lower upper bed vm gap
  exact profileMoment_le_of_unit_defect impulse impulseHi allowance (phi _ wInterval) (delta.trans deficit)

end

end Navier.Semantics.DriftDepthMonotone

/-- info: 'Navier.Semantics.DriftDepthMonotone.unit_mass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.unit_mass_eq

/-- info: 'Navier.Semantics.DriftDepthMonotone.profileMoment_eq_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.profileMoment_eq_unit

/-- info: 'Navier.Semantics.DriftDepthMonotone.profileMoment_le_of_unit_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.profileMoment_le_of_unit_defect

/-- info: 'Navier.Semantics.DriftDepthMonotone.profileMoment_le_of_bed_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.profileMoment_le_of_bed_tail
