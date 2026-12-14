import Navier.Semantics.DriftDepthMonotone
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen

namespace Navier.Semantics.DriftDepthMonotone

open Real Set MeasureTheory Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-- The terminal moment deficit is the integral of the pointwise envelope deficit. -/
theorem terminal_defect_eq {h B : ℝ} {W U : ℝ → ℝ} (depth : 0 ≤ h) (budget : 0 < B)
    (contW : ContinuousOn W (Icc 0 h)) (contU : ContinuousOn U (Icc 0 h))
    (surface : W 0 = 0) (mass : ∀ y ∈ Icc 0 h, 0 ≤ W y ∧ W y < B)
    (depthW : ∀ y ∈ Ioo 0 h, HasDerivAt W (U y) y) :
    B ^ 2 * primitive (W h / B) - DriftShearBound.profileMoment h U =
      ∫ y in 0..h, U y * (B * envelope (W y / B) - y * U y) := by
  have frac : MapsTo (fun y => W y / B) (Icc 0 h) (Ico 0 1) := fun y hy =>
    ⟨div_nonneg (mass y hy).1 budget.le, (div_lt_one budget).mpr (mass y hy).2⟩
  have cenv : ContinuousOn envelope (Ico 0 1) := fun _ w =>
    (hasDerivAt_envelope w.1 w.2).continuousAt.continuousWithinAt
  have cprimitive : ContinuousOn primitive (Ico 0 1) := fun _ w =>
    (hasDerivAt_primitive w.1 w.2).continuousAt.continuousWithinAt
  have ci : ContinuousOn (fun y => B * envelope (W y / B) * U y) (Icc 0 h) :=
    (continuousOn_const.mul (cenv.comp (contW.div_const B) frac)).mul contU
  have cp : ContinuousOn (fun y => B ^ 2 * primitive (W y / B)) (Icc 0 h) :=
    continuousOn_const.mul (cprimitive.comp (contW.div_const B) frac)
  have derivative (y : ℝ) (hy : y ∈ Ioo 0 h) :
      HasDerivAt (fun z => B ^ 2 * primitive (W z / B)) (B * envelope (W y / B) * U y) y := by
    have hw := frac (Ioo_subset_Icc_self hy)
    refine (((hasDerivAt_primitive hw.1 hw.2).comp y ((depthW y hy).div_const B)).const_mul
      (B ^ 2)).congr_deriv ?_
    field_simp
  have first := ci.intervalIntegrable_of_Icc (μ := volume) depth
  have cm : ContinuousOn (fun y => y * U y ^ 2) (Icc 0 h) := continuousOn_id.mul (contU.pow 2)
  have second := cm.intervalIntegrable_of_Icc (μ := volume) depth
  have primitiveIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le depth cp derivative first
  rw [surface, zero_div, primitive_zero, mul_zero, sub_zero] at primitiveIntegral
  unfold DriftShearBound.profileMoment
  rw [← primitiveIntegral, ← intervalIntegral.integral_sub first second]
  apply intervalIntegral.integral_congr
  intro y _
  ring

/-- A positive budget and a strict surviving fraction allow the reserve to tend to zero. -/
theorem envelope_of_all_reserves {h Q : ℝ} {W U : ℝ → ℝ} (impulse : 0 < Q)
    (mass : ∀ y ∈ Icc 0 h, 0 ≤ W y ∧ W y < Q)
    (reserved : ∀ r, 0 < r → ReservedEnvelope h (Q + r) W U) :
    ReservedEnvelope h Q W U := by
  intro y hy
  have hW := mass y hy
  have cv : ContinuousAt (fun r : ℝ => (Q + r) * envelope (W y / (Q + r))) 0 := by
    have cb : ContinuousAt (fun r : ℝ => Q + r) 0 := by fun_prop
    have cf : ContinuousAt (fun r : ℝ => W y / (Q + r)) 0 :=
      continuousAt_const.div cb (by simpa using impulse.ne')
    have ce : ContinuousAt envelope ((fun r : ℝ => W y / (Q + r)) 0) := by
      simp only [add_zero]
      exact (hasDerivAt_envelope (div_nonneg hW.1 impulse.le)
        ((div_lt_one impulse).mpr hW.2)).continuousAt
    have cg := ce.comp (f := fun r : ℝ => W y / (Q + r)) (x := (0 : ℝ)) cf
    exact cb.mul cg
  have lim : Tendsto (fun r : ℝ => (Q + r) * envelope (W y / (Q + r)))
      (𝓝[>] 0) (𝓝 (Q * envelope (W y / Q))) := by
    simpa only [add_zero] using (cv.continuousWithinAt (s := Ioi (0 : ℝ))).tendsto
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r rpos
  exact reserved r rpos y hy

/-- The terminal defect on the whole depth dominates any nonnegative tail charge. -/
theorem tail_charge_le_terminal_defect {h B a γ p : ℝ} {W U : ℝ → ℝ}
    (tailStart : 0 ≤ a) (tailEnd : a ≤ h) (budget : 0 < B)
    (contW : ContinuousOn W (Icc 0 h)) (contU : ContinuousOn U (Icc 0 h))
    (surface : W 0 = 0) (mass : ∀ y ∈ Icc 0 h, 0 ≤ W y ∧ W y < B)
    (positive : ∀ y ∈ Icc 0 h, 0 ≤ U y)
    (depthW : ∀ y ∈ Ioo 0 h, HasDerivAt W (U y) y)
    (enclosed : ReservedEnvelope h B W U)
    (γ₀ : 0 ≤ γ) (tail : p ≤ ∫ y in a..h, U y)
    (tailGap : ∀ y ∈ Icc a h, γ ≤ B * envelope (W y / B) - y * U y) :
    p * γ ≤ B ^ 2 * primitive (W h / B) - DriftShearBound.profileMoment h U := by
  rw [terminal_defect_eq (tailStart.trans tailEnd) budget contW contU surface mass depthW]
  let g (y : ℝ) := U y * (B * envelope (W y / B) - y * U y)
  change p * γ ≤ ∫ y in 0..h, g y
  have fromSurface : Icc 0 a ⊆ Icc 0 h := Icc_subset_Icc_right tailEnd
  have toBed : Icc a h ⊆ Icc 0 h := Icc_subset_Icc_left tailStart
  have cg : ContinuousOn g (Icc 0 h) := by
    have maps : MapsTo (fun y => W y / B) (Icc 0 h) (Ico 0 1) := fun y hy =>
      ⟨div_nonneg (mass y hy).1 budget.le, (div_lt_one budget).mpr (mass y hy).2⟩
    have cenv : ContinuousOn envelope (Ico 0 1) := fun _ w =>
      (hasDerivAt_envelope w.1 w.2).continuousAt.continuousWithinAt
    exact contU.mul ((continuousOn_const.mul (cenv.comp (contW.div_const B) maps)).sub
      (continuousOn_id.mul contU))
  have nonneg : 0 ≤ ∫ y in 0..a, g y :=
    intervalIntegral.integral_nonneg tailStart fun y hy =>
      mul_nonneg (positive y (fromSurface hy)) (sub_nonneg.mpr (enclosed y (fromSurface hy)))
  have bed := (cg.mono toBed).intervalIntegrable_of_Icc (μ := volume) tailEnd
  have pointwise : (∫ y in a..h, γ * U y) ≤ ∫ y in a..h, g y :=
    intervalIntegral.integral_mono_on tailEnd
      ((continuousOn_const.mul (contU.mono toBed)).intervalIntegrable_of_Icc (μ := volume) tailEnd) bed fun y hy => by
        rw [mul_comm γ]
        exact mul_le_mul_of_nonneg_left (tailGap y hy) (positive y (toBed hy))
  rw [intervalIntegral.integral_const_mul] at pointwise
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((cg.mono fromSurface).intervalIntegrable_of_Icc (μ := volume) tailStart) bed]
  calc
    p * γ = γ * p := mul_comm _ _
    _ ≤ γ * (∫ y in a..h, U y) := mul_le_mul_of_nonneg_left tail γ₀
    _ ≤ ∫ y in a..h, g y := pointwise
    _ ≤ _ := le_add_of_nonneg_left nonneg

private theorem tail_mass_eq {a : ℝ} {W U : ℝ → ℝ} (start : 0 ≤ a) (stop : a ≤ 1)
    (contW : ContinuousOn W (Icc 0 1)) (contU : ContinuousOn U (Icc 0 1))
    (depthW : ∀ y ∈ Ioo 0 1, HasDerivAt W (U y) y) :
    (∫ y in a..1, U y) = W 1 - W a := by
  have sub : Icc a 1 ⊆ Icc 0 1 := Icc_subset_Icc_left start
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le stop (contW.mono sub)
    (fun y hy => depthW y ⟨start.trans_lt hy.1, hy.2⟩)
    ((contU.mono sub).intervalIntegrable_of_Icc (μ := volume) stop)

/-- The terminal linear bed barrier bounds the mass of the normalized tail. -/
theorem bed_tail_capacity {ell : ℝ} {U : ℝ → ℝ} (ell₀ : 0 ≤ ell) (ell₁ : ell ≤ 1 / 2)
    (contU : ContinuousOn U (Icc 0 1))
    (bed : ∀ y ∈ Icc (1 - ell) 1, U y ≤ 4 * (1 - y)) :
    (∫ y in (1 - ell)..1, U y) ≤ 2 * ell ^ 2 := by
  have start : 0 ≤ 1 - ell := by linarith
  have stop : 1 - ell ≤ 1 := by linarith
  have sub : Icc (1 - ell) 1 ⊆ Icc 0 1 := Icc_subset_Icc_left start
  have c : Continuous (fun y : ℝ => 4 * (1 - y)) := by fun_prop
  have integ := c.intervalIntegrable (μ := volume) (1 - ell) 1
  have exactIntegral : (∫ y in (1 - ell)..1, 4 * (1 - y)) = 2 * ell ^ 2 := by
    have g : Continuous (fun y : ℝ => -2 * (1 - y) ^ 2) := by fun_prop
    have dg (y : ℝ) : HasDerivAt (fun z : ℝ => -2 * (1 - z) ^ 2) (4 * (1 - y)) y := by
      refine ((((hasDerivAt_id' y).const_sub 1).pow 2).const_mul (-2)).congr_deriv ?_
      dsimp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le stop g.continuousOn (fun y _ => dg y) integ]
    ring
  rw [← exactIntegral]
  exact intervalIntegral.integral_mono_on stop ((contU.mono sub).intervalIntegrable_of_Icc (μ := volume) stop) integ bed

private theorem concaveOn_envelope : ConcaveOn ℝ (Ico 0 1) envelope := by
  have c : ContinuousOn envelope (Ico 0 1) := fun _ h =>
    (hasDerivAt_envelope h.1 h.2).continuousAt.continuousWithinAt
  exact concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ico _ _) c
    (fun _ h => (hasDerivAt_envelope (interior_subset h).1 (interior_subset h).2).hasDerivWithinAt)
    (fun _ h => (hasDerivAt_envelopePrime (interior_subset h).1 (interior_subset h).2).hasDerivWithinAt)
    (fun _ h => envelopeSecond_nonpos (interior_subset h).1 (interior_subset h).2)

/-- A same-profile tail lower mass buys the explicit normalized bed deficit. -/
theorem bed_tail_le_terminal_defect {ell alo ahi p : ℝ} {W U : ℝ → ℝ}
    (ell₀ : 0 ≤ ell) (ell₁ : ell ≤ 1 / 2)
    (contW : ContinuousOn W (Icc 0 1)) (contU : ContinuousOn U (Icc 0 1))
    (surface : W 0 = 0) (mass : ∀ y ∈ Icc 0 1, 0 ≤ W y ∧ W y < 1)
    (positive : ∀ y ∈ Icc 0 1, 0 ≤ U y)
    (depthW : ∀ y ∈ Ioo 0 1, HasDerivAt W (U y) y)
    (enclosed : ReservedEnvelope 1 1 W U)
    (aLo : alo ≤ W 1) (aHi : W 1 ≤ ahi) (lower : 0 ≤ alo - 2 * ell ^ 2) (upper : ahi < 1)
    (bed : ∀ y ∈ Icc (1 - ell) 1, U y ≤ 4 * (1 - y))
    (tail : p ≤ ∫ y in (1 - ell)..1, U y)
    (gap : 0 ≤ min (envelope (alo - 2 * ell ^ 2)) (envelope ahi) - 4 * ell * (1 - ell)) :
    p * (min (envelope (alo - 2 * ell ^ 2)) (envelope ahi) - 4 * ell * (1 - ell)) ≤
      primitive (W 1) - DriftShearBound.profileMoment 1 U := by
  have start : 0 ≤ 1 - ell := by linarith
  have stop : 1 - ell ≤ 1 := by linarith
  have sub : Icc (1 - ell) 1 ⊆ Icc 0 1 := Icc_subset_Icc_left start
  have c := bed_tail_capacity ell₀ ell₁ contU bed
  have gapAt (y : ℝ) (hy : y ∈ Icc (1 - ell) 1) :
      min (envelope (alo - 2 * ell ^ 2)) (envelope ahi) - 4 * ell * (1 - ell) ≤
        envelope (W y) - y * U y := by
    have ym := sub hy
    have ident := tail_mass_eq ym.1 hy.2 contW contU depthW
    have nonneg : 0 ≤ ∫ z in y..1, U z :=
      intervalIntegral.integral_nonneg hy.2 fun z hz => positive z ⟨ym.1.trans hz.1, hz.2⟩
    have less : (∫ z in y..1, U z) ≤ ∫ z in (1 - ell)..1, U z := by
      have c₁ := (contU.mono (Icc_subset_Icc start hy.2)).intervalIntegrable_of_Icc (μ := volume) hy.1
      have c₂ := (contU.mono (Icc_subset_Icc_left ym.1)).intervalIntegrable_of_Icc (μ := volume) hy.2
      rw [← intervalIntegral.integral_add_adjacent_intervals c₁ c₂]
      exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hy.1
        fun z hz => positive z ⟨start.trans hz.1, hz.2.trans hy.2⟩)
    rw [ident] at nonneg less
    have wLo : alo - 2 * ell ^ 2 ≤ W y := by linarith
    have wHi : W y ≤ ahi := by linarith
    have m₁ : alo - 2 * ell ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨lower, wLo.trans_lt (wHi.trans_lt upper)⟩
    have m₂ : ahi ∈ Ico (0 : ℝ) 1 := ⟨(mass y ym).1.trans wHi, upper⟩
    have env := concaveOn_envelope.min_le_of_mem_Icc m₁ m₂ ⟨wLo, wHi⟩
    have edge := mul_le_mul_of_nonneg_left (bed y hy) ym.1
    have product := mul_nonneg (sub_nonneg.mpr hy.1) (show 0 ≤ y - ell by linarith [hy.1])
    have bedBound : y * U y ≤ 4 * ell * (1 - ell) := by nlinarith
    exact sub_le_sub env bedBound
  simpa only [one_pow, one_mul, div_one] using
    tail_charge_le_terminal_defect start stop zero_lt_one contW contU surface mass positive depthW
      enclosed gap tail (by simpa only [one_mul, div_one] using gapAt)

end

end Navier.Semantics.DriftDepthMonotone

/-- info: 'Navier.Semantics.DriftDepthMonotone.terminal_defect_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.terminal_defect_eq

/-- info: 'Navier.Semantics.DriftDepthMonotone.envelope_of_all_reserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.envelope_of_all_reserves

/-- info: 'Navier.Semantics.DriftDepthMonotone.tail_charge_le_terminal_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.tail_charge_le_terminal_defect

/-- info: 'Navier.Semantics.DriftDepthMonotone.bed_tail_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.bed_tail_capacity

/-- info: 'Navier.Semantics.DriftDepthMonotone.bed_tail_le_terminal_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.bed_tail_le_terminal_defect
