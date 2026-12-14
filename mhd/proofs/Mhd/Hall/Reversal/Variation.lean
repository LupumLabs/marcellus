import Mhd.Hall.Reversal.Companion
import Mhd.Hall.Reversal.Lift

/-!
# Uniform field estimates from coordinate variation

Integrating the residual on the prepared orbit keeps the cost of each lift
column separate. At critical damping the companion reverses direction, so
its variation must include both legs of the excursion.
-/

namespace Mhd.HallReversal

open Set Filter
open scoped Topology

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {ω d h t : ℝ} {z : ℝ → PairState}

/-- The initial and final magnitudes plus the distance traveled by one coordinate. -/
def coordinateCharge (H : PairState →L[ℂ] PairState) (z : ℝ → PairState)
    (i : Fin 2) (t : ℝ) : ℝ :=
  ‖z 0 i‖ + ‖z t i‖ + ∫ s in (0 : ℝ)..t, ‖H (z s) i‖

private theorem CompanionFlow.path_continuous (hz : CompanionFlow ω d h z) :
    Continuous z :=
  continuous_iff_continuousAt.mpr fun s => (hz s).continuousAt

private theorem CompanionFlow.speed_continuous (hz : CompanionFlow ω d h z) (i : Fin 2) :
    Continuous (fun s => companionGenerator ω d h (z s) i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) i).comp
    ((companionGenerator ω d h).continuous.comp hz.path_continuous)

namespace ContractiveFlow

/-- Integrate the time-dependent lift defect. Only the lifted orbit must lie
in the generator domain, even at the initial time. -/
theorem field_error_integral_le (F : ContractiveFlow X) (E J : PairState →L[ℂ] X)
    (hz : CompanionFlow ω d h z)
    (hgen : ∀ x, HasDerivWithinAt (fun u => F.S u (J x))
      (E (companionGenerator ω d h x)) (Ici 0) 0) (ht : 0 ≤ t) :
    ‖F.S t (E (z 0)) - E (z t)‖ ≤ ‖(J - E) (z 0)‖ + ‖(J - E) (z t)‖ +
      ∫ s in (0 : ℝ)..t, ‖(J - E) (companionGenerator ω d h (z s))‖ := by
  let v := E (z 0)
  let y := fun s => J (z s)
  let f := fun s => ‖F.S s v - y s‖
  let H := companionGenerator ω d h
  let R := fun s => ‖(J - E) (H (z s))‖
  have hR : Continuous R :=
    ((J - E).continuous.comp (H.continuous.comp hz.path_continuous)).norm
  have hf : ContinuousOn f (Icc 0 t) :=
    (((F.strong v).mono Icc_subset_Ici_self).sub
      (J.continuous.comp hz.path_continuous).continuousOn).norm
  have hB (s : ℝ) : HasDerivAt (fun u => f 0 + ∫ r in (0 : ℝ)..u, R r) (R s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hR.intervalIntegrable 0 s)
      hR.aestronglyMeasurable.stronglyMeasurableAtFilter hR.continuousAt).const_add _
  have hmid : f t ≤ f 0 + ∫ r in (0 : ℝ)..t, R r := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary
      (B := fun u => f 0 + ∫ r in (0 : ℝ)..u, R r) (B' := R)
      hf (by simp) (fun s _ => (hB s).continuousAt.continuousWithinAt)
      (fun s _ => (hB s).hasDerivWithinAt) ?_ (right_mem_Icc.mpr ht)
    intro s hs r hr
    have hshift : HasDerivWithinAt (fun u => F.S (u - s) (y s)) (E (H (z s))) (Ici s) s := by
      simpa only [Function.comp_def, one_smul, id_eq] using (hgen (z s)).scomp_of_eq s
        ((hasDerivWithinAt_id s (Ici s)).sub_const s)
        (fun u hu => show 0 ≤ u - s from sub_nonneg.mpr hu) (sub_self s).symm
    have hy : HasDerivWithinAt y (J (H (z s))) (Ici s) s :=
      (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hz s).hasDerivWithinAt
    have hdef : HasDerivWithinAt (fun u => y u - F.S (u - s) (y s))
        ((J - E) (H (z s))) (Ici s) s := hy.sub hshift
    refine (hdef.liminf_right_slope_norm_le hr).mp ?_
    filter_upwards [self_mem_nhdsWithin] with u hu hstep
    have hu' : 0 ≤ u - s := sub_nonneg.mpr (le_of_lt hu)
    have hdiff : f u - f s ≤ ‖y u - F.S (u - s) (y s)‖ := by
      apply sub_le_iff_le_add.mpr
      rw [add_comm, norm_sub_rev (y u)]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (F.S (u - s) (y s)) _).trans ?_
      apply add_le_add_left
      have hflow := F.add hu' hs.1 v
      rw [sub_add_cancel] at hflow
      rw [hflow, ← map_sub]
      exact F.contract hu' _
    simp only [sub_self, F.zero, norm_zero, sub_zero] at hstep
    rw [slope_def_field, div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hu')).trans_lt hstep
  have hstart : f 0 = ‖(J - E) (z 0)‖ := by
    simp only [f, y, v, F.zero, sub_apply, norm_sub_rev (E (z 0))]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (J (z t)) _).trans ?_
  rw [hstart] at hmid
  exact (add_le_add_left hmid _).trans_eq (add_right_comm _ _ _)

private theorem columns_le (D : PairState →L[ℂ] X) {a b : ℝ}
    (ha : ‖D !₂[1, 0]‖ ≤ a) (hb : ‖D !₂[0, 1]‖ ≤ b) (x : PairState) :
    ‖D x‖ ≤ a * ‖x 0‖ + b * ‖x 1‖ := by
  have split : D x = x 0 • D !₂[1, 0] + x 1 • D !₂[0, 1] := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, mul_comm a, mul_comm b]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

/-- Two separate column bounds suffice for a fixed preparation. No mixed
Gram entry or bound on the operator norm of the defect is needed. -/
theorem coordinate_field_error_le (F : ContractiveFlow X) (E J : PairState →L[ℂ] X)
    {a b : ℝ} (ha : ‖(J - E) !₂[1, 0]‖ ≤ a) (hb : ‖(J - E) !₂[0, 1]‖ ≤ b)
    (hz : CompanionFlow ω d h z)
    (hgen : ∀ x, HasDerivWithinAt (fun u => F.S u (J x))
      (E (companionGenerator ω d h x)) (Ici 0) 0) (ht : 0 ≤ t) :
    ‖F.S t (E (z 0)) - E (z t)‖ ≤
      a * coordinateCharge (companionGenerator ω d h) z 0 t +
      b * coordinateCharge (companionGenerator ω d h) z 1 t := by
  let H := companionGenerator ω d h
  have hD := columns_le (J - E) ha hb
  have hR := ((J - E).continuous.comp (H.continuous.comp hz.path_continuous)).norm
  have hu := (hz.speed_continuous 0).norm.const_mul a
  have hv := (hz.speed_continuous 1).norm.const_mul b
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht (hR.intervalIntegrable _ _)
    ((hu.add hv).intervalIntegrable _ _) (fun s _ => hD (H (z s)))
  simp only [Pi.add_apply, Function.comp_apply] at hi
  rw [intervalIntegral.integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  refine (F.field_error_integral_le E J hz hgen ht).trans ?_
  refine (add_le_add (add_le_add (hD (z 0)) (hD (z t))) hi).trans_eq ?_
  unfold coordinateCharge
  ring

end ContractiveFlow

/-- On a real monotone segment the integral of the speed is the signed
endpoint difference. We verify the sign on each segment separately. -/
private theorem CompanionFlow.segment (hz : CompanionFlow ω d h z) (i : Fin 2)
    {l : ℝ} (hlt : l ≤ t) (σ : ℝ)
    (hsign : ∀ s ∈ Icc l t, ‖companionGenerator ω d h (z s) i‖ =
      σ * (companionGenerator ω d h (z s) i).re) :
    (∫ s in l..t, ‖companionGenerator ω d h (z s) i‖) =
      σ * (z t i).re - σ * (z l i).re := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => σ * (z s i).re)
    ?_ ((hz.speed_continuous i).norm.intervalIntegrable _ _)
  rw [uIcc_of_le hlt]
  intro s hs
  rw [hsign s hs]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hz.coord_deriv i s)).const_mul σ

private theorem neg_speed {x : ℝ} (hx : x ≤ 0) :
    ‖(x : ℂ)‖ = -1 * (x : ℂ).re := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hx, Complex.ofReal_re, neg_one_mul]

private theorem pos_speed {x : ℝ} (hx : 0 ≤ x) :
    ‖(x : ℂ)‖ = 1 * (x : ℂ).re := by
  rw [Complex.norm_real, Real.norm_of_nonneg hx, Complex.ofReal_re, one_mul]

/-- Until the quarter turn, both real coordinates decrease. -/
theorem abruptState_charges (hω : 0 < ω) (ht : 0 ≤ t) (hphase : ω * t ≤ Real.pi / 2) :
    coordinateCharge (companionGenerator ω 0 0) (abruptState ω) 0 t = 2 ∧
    coordinateCharge (companionGenerator ω 0 0) (abruptState ω) 1 t =
      2 * Real.sin (ω * t) := by
  have htrig (s : ℝ) (hs : s ∈ Icc 0 t) :
      0 ≤ Real.cos (ω * s) ∧ 0 ≤ Real.sin (ω * s) := by
    have hp := (mul_le_mul_of_nonneg_left hs.2 hω.le).trans hphase
    have hn := mul_nonneg hω.le hs.1
    exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hp⟩,
      Real.sin_nonneg_of_nonneg_of_le_pi hn (by linarith [Real.pi_pos])⟩
  have hu := (abruptState_flow ω).segment 0 ht (-1) fun s hs => by
    have he : companionGenerator ω 0 0 (abruptState ω s) 0 =
        ((ω * -Real.sin (ω * s) : ℝ) : ℂ) := by simp [abruptState]
    rw [he]
    exact neg_speed (mul_nonpos_of_nonneg_of_nonpos hω.le (neg_nonpos.mpr (htrig s hs).2))
  have hv := (abruptState_flow ω).segment 1 ht (-1) fun s hs => by
    have he : companionGenerator ω 0 0 (abruptState ω s) 1 =
        ((-ω * Real.cos (ω * s) : ℝ) : ℂ) := by simp [abruptState]
    rw [he]
    exact neg_speed (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω.le) (htrig s hs).1)
  obtain ⟨hc, hs⟩ := htrig t (right_mem_Icc.mpr ht)
  unfold coordinateCharge
  rw [hu, hv]
  simp only [abruptState, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
    Real.norm_eq_abs, Complex.ofReal_re, abs_neg, abs_of_nonneg hc, abs_of_nonneg hs]
  simp
  constructor <;> ring

/-- The visible column costs exactly two even for arbitrarily long ramp windows. -/
theorem criticalState_visible_charge (hω : 0 < ω) (ht : 0 ≤ t) :
    coordinateCharge (companionGenerator ω (2 * ω) 0) (criticalState ω) 0 t = 2 := by
  have hu := (criticalState_flow ω).segment 0 ht (-1) fun s hs => by
    have he : companionGenerator ω (2 * ω) 0 (criticalState ω s) 0 =
        ((-(ω * (ω * s) * Real.exp (-(ω * s))) : ℝ) : ℂ) := by
      simp [criticalState]
      ring
    rw [he]
    exact neg_speed (neg_nonpos.mpr (mul_nonneg (mul_nonneg hω.le
      (mul_nonneg hω.le hs.1)) (Real.exp_pos _).le))
  unfold coordinateCharge
  rw [hu]
  have hp : 0 ≤ (1 + ω * t) * Real.exp (-(ω * t)) := by positivity
  simp only [criticalState, Matrix.cons_val_zero, Complex.norm_real,
    Real.norm_eq_abs, Complex.ofReal_re, abs_of_nonneg hp]
  simp
  ring

private theorem criticalState_speed (ω s : ℝ) :
    companionGenerator ω (2 * ω) 0 (criticalState ω s) 1 =
      ((ω * (ω * s - 1) * Real.exp (-(ω * s)) : ℝ) : ℂ) := by
  simp [criticalState]
  ring

/-- Before the turn the signed companion is decreasing. -/
private theorem criticalState_outward (hω : 0 < ω) (ht : 0 ≤ t) (hp : ω * t ≤ 1) :
    (∫ s in (0 : ℝ)..t, ‖companionGenerator ω (2 * ω) 0 (criticalState ω s) 1‖) =
      ω * t * Real.exp (-(ω * t)) := by
  have hv := (criticalState_flow ω).segment 1 ht (-1) fun s hs => by
    rw [criticalState_speed]
    exact neg_speed (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hω.le
        (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left hs.2 hω.le).trans hp))) (Real.exp_pos _).le)
  rw [hv]
  simp only [criticalState, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_re]
  ring

/-- Both legs of the excursion contribute. Past the turn the amount traveled
back towards zero cancels the decrease of the terminal magnitude. -/
theorem criticalState_companion_charge (hω : 0 < ω) (ht : 0 ≤ t) :
    coordinateCharge (companionGenerator ω (2 * ω) 0) (criticalState ω) 1 t =
      if ω * t ≤ 1 then 2 * (ω * t * Real.exp (-(ω * t))) else 2 * Real.exp (-1) := by
  have hnorm (s : ℝ) (hs : 0 ≤ s) :
      ‖criticalState ω s 1‖ = ω * s * Real.exp (-(ω * s)) := by
    change ‖((-(ω * s) * Real.exp (-(ω * s)) : ℝ) : ℂ)‖ = _
    rw [neg_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
  unfold coordinateCharge
  rw [hnorm 0 le_rfl, hnorm t ht, mul_zero, zero_mul, zero_add]
  split
  · next hp =>
      rw [criticalState_outward hω ht hp, two_mul]
  · next hp =>
      let p := 1 / ω
      have hp0 : 0 ≤ p := by unfold p; positivity
      have hpt : p ≤ t := (div_le_iff₀' hω).mpr (le_of_not_ge hp)
      have hturn : ω * p = 1 := mul_one_div_cancel hω.ne'
      have hback := (criticalState_flow ω).segment 1 hpt 1 fun s hs => by
        rw [criticalState_speed]
        have hps := hturn.symm.le.trans (mul_le_mul_of_nonneg_left hs.1 hω.le)
        exact pos_speed (mul_nonneg (mul_nonneg hω.le (sub_nonneg.mpr hps)) (Real.exp_pos _).le)
      have hc := ((criticalState_flow ω).speed_continuous 1).norm
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 p) (hc.intervalIntegrable p t),
        criticalState_outward hω hp0 hturn.le, hback]
      simp only [criticalState, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_re, hturn]
      ring

private theorem ramp_peak (r : ℝ) :
    r * Real.exp (-r) ≤ Real.exp (-1) := by
  calc
    _ ≤ Real.exp (r - 1) * Real.exp (-r) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (r - 1)]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, show r - 1 + -r = -1 by ring]

/-- Treating the companion as monotone after its turn strictly undercounts
the charge, even if the terminal magnitude is evaluated exactly. -/
theorem criticalState_charge_undercount (hω : 0 < ω) (ht : 0 ≤ t) (hp : 1 < ω * t) :
    2 * ‖criticalState ω t 1‖ <
      coordinateCharge (companionGenerator ω (2 * ω) 0) (criticalState ω) 1 t := by
  rw [criticalState_companion_charge hω ht, if_neg (not_le.mpr hp)]
  apply mul_lt_mul_of_pos_left _ zero_lt_two
  change ‖((-(ω * t) * Real.exp (-(ω * t)) : ℝ) : ℂ)‖ < _
  rw [neg_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
  calc
    _ < Real.exp (ω * t - 1) * Real.exp (-(ω * t)) := by
      apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
      linarith [Real.add_one_lt_exp (sub_pos.mpr hp).ne']
    _ = _ := by rw [← Real.exp_add, show ω * t - 1 + -(ω * t) = -1 by ring]

namespace ContractiveFlow

/-- A single pair of column bounds controls the entire first quarter turn. -/
theorem abrupt_field_error (F : ContractiveFlow X) (E J : PairState →L[ℂ] X)
    {a b ω t : ℝ} (ha : ‖(J - E) !₂[1, 0]‖ ≤ a) (hb : ‖(J - E) !₂[0, 1]‖ ≤ b)
    (hgen : ∀ x, HasDerivWithinAt (fun u => F.S u (J x))
      (E (companionGenerator ω 0 0 x)) (Ici 0) 0)
    (hω : 0 < ω) (ht : 0 ≤ t) (hphase : ω * t ≤ Real.pi / 2) :
    ‖F.S t (E (abruptState ω 0)) - E (abruptState ω t)‖ ≤ 2 * (a + b) := by
  refine (F.coordinate_field_error_le E J ha hb (abruptState_flow ω) hgen ht).trans ?_
  obtain ⟨hu, hv⟩ := abruptState_charges hω ht hphase
  rw [hu, hv]
  have hb' := (norm_nonneg _).trans hb
  linarith only [mul_le_mul_of_nonneg_left (Real.sin_le_one (ω * t)) hb']

/-- At critical damping the same comparison holds for all nonnegative times.
The cost of the second column is determined by the peak at phase one. -/
theorem critical_field_error (F : ContractiveFlow X) (E J : PairState →L[ℂ] X)
    {a b ω t : ℝ} (ha : ‖(J - E) !₂[1, 0]‖ ≤ a) (hb : ‖(J - E) !₂[0, 1]‖ ≤ b)
    (hgen : ∀ x, HasDerivWithinAt (fun u => F.S u (J x))
      (E (companionGenerator ω (2 * ω) 0 x)) (Ici 0) 0)
    (hω : 0 < ω) (ht : 0 ≤ t) :
    ‖F.S t (E (criticalState ω 0)) - E (criticalState ω t)‖ ≤
      2 * (a + Real.exp (-1) * b) := by
  refine (F.coordinate_field_error_le E J ha hb (criticalState_flow ω) hgen ht).trans ?_
  rw [criticalState_visible_charge hω ht, criticalState_companion_charge hω ht]
  split
  · linarith only [mul_le_mul_of_nonneg_left (ramp_peak (ω * t)) ((norm_nonneg _).trans hb)]
  · exact le_of_eq (by ring)

end ContractiveFlow

end

end Mhd.HallReversal
