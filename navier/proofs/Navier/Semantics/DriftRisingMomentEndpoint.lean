import Navier.Semantics.DriftSurvivingMoment

namespace Navier.Semantics.DriftRisingRamp

open Set MeasureTheory FreeSurfaceModeFamily DriftPort

set_option autoImplicit false

/-- The physical moment grows with the actual from-rest rising-ramp speed. -/
theorem profileMoment_mono_time (p : Point) {a t T : ℝ} (slope : 0 ≤ a)
    (time : 0 ≤ t) (before : t ≤ T) :
    DriftShearBound.profileMoment p.1.depth (speed p a t) ≤
      DriftShearBound.profileMoment p.1.depth (speed p a T) := by
  have integrable {s : ℝ} (hs : 0 ≤ s) :
      IntervalIntegrable (fun y => y * speed p a s y ^ 2) volume 0 p.1.depth := by
    have slice : Continuous (fun y : ℝ => (s, y)) := continuous_const.prodMk continuous_id
    have sub : MapsTo (fun y : ℝ => (s, y)) (Icc 0 p.1.depth) (Icc 0 s ×ˢ Icc 0 p.1.depth) :=
      fun _ hy => ⟨⟨hs, le_rfl⟩, hy⟩
    have cs : ContinuousOn (speed p a s) (Icc 0 p.1.depth) :=
      ContinuousOn.comp (g := fun z : ℝ × ℝ => speed p a z.1 z.2)
        (f := fun y : ℝ => (s, y)) (continuousOn_speed p a hs) slice.continuousOn sub
    have ci : ContinuousOn (fun y => y * speed p a s y ^ 2) (Icc 0 p.1.depth) :=
      continuousOn_id.mul (cs.pow 2)
    exact ci.intervalIntegrable_of_Icc p.2.depth.le
  unfold DriftShearBound.profileMoment
  exact intervalIntegral.integral_mono_on p.2.depth.le (integrable time) (integrable (time.trans before))
    fun y hy => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (speed_nonneg p slope time hy) (speed_mono_time p slope hy time before) 2) hy.1

/-- A bound for the same physical moment at the right endpoint covers the closed cell. -/
theorem profileMoment_le_on_cell_of_endpoint (p : Point) {a start stop Mb : ℝ}
    (slope : 0 ≤ a) (start_nonneg : 0 ≤ start)
    (endpoint : DriftShearBound.profileMoment p.1.depth (speed p a stop) ≤ Mb) :
    ∀ t ∈ Icc start stop, DriftShearBound.profileMoment p.1.depth (speed p a t) ≤ Mb :=
  fun _ ht => (profileMoment_mono_time p slope (start_nonneg.trans ht.1) ht.2).trans endpoint

end Navier.Semantics.DriftRisingRamp

/-- info: 'Navier.Semantics.DriftRisingRamp.profileMoment_mono_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.profileMoment_mono_time

/-- info: 'Navier.Semantics.DriftRisingRamp.profileMoment_le_on_cell_of_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.profileMoment_le_on_cell_of_endpoint
