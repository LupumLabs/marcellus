import Navier.Semantics.DriftDepthMonotoneNative
import Navier.Semantics.DriftRisingRampStage
import Mathlib.Order.Interval.Set.Union

/-! The surviving-momentum bound for the actual profile of an absorbing slab. -/

namespace Navier.Semantics.DriftDepthMonotone

open Set MeasureTheory

set_option autoImplicit false

private theorem envelope_le_self {w : ℝ} (nonneg : 0 ≤ w) (below : w < 1) :
    envelope w ≤ w := by
  have continuous : ContinuousOn envelope (Icc 0 w) := fun x hx =>
    (hasDerivAt_envelope hx.1 (hx.2.trans_lt below)).continuousAt.continuousWithinAt
  have differentiable : DifferentiableOn ℝ envelope (Ioo 0 w) := fun x hx =>
    (hasDerivAt_envelope hx.1.le (hx.2.trans below)).differentiableAt.differentiableWithinAt
  have slope := (convex_Icc (0 : ℝ) w).image_sub_le_mul_sub_of_deriv_le continuous
    (by rw [interior_Icc]; exact differentiable) (C := 1) (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hasDerivAt_envelope hx.1.le (hx.2.trans below)).deriv]
      exact envelopePrime_le x) 0 ⟨le_rfl, nonneg⟩ w ⟨nonneg, le_rfl⟩ nonneg
  simpa only [envelope_zero, sub_zero, one_mul] using slope

/-- The exact Gaussian primitive is bounded by half the square of cumulative mass. -/
theorem primitive_le_half_sq {w : ℝ} (nonneg : 0 ≤ w) (below : w < 1) :
    primitive w ≤ w ^ 2 / 2 := by
  let gap (x : ℝ) := x ^ 2 / 2 - primitive x
  have derivative (x : ℝ) (hx : x ∈ Icc 0 w) : HasDerivAt gap (x - envelope x) x := by
    refine ((((hasDerivAt_id' x).pow 2).div_const 2).sub
      (hasDerivAt_primitive hx.1 (hx.2.trans_lt below))).congr_deriv ?_
    dsimp
    ring
  have monotone : MonotoneOn gap (Icc 0 w) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => x - envelope x)
      (convex_Icc _ _) (fun x hx => (derivative x hx).continuousAt.continuousWithinAt)
    · rw [interior_Icc]
      exact fun x hx => (derivative x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun x hx => sub_nonneg.mpr (envelope_le_self hx.1.le (hx.2.trans below))
  have bound := monotone ⟨le_rfl, nonneg⟩ ⟨nonneg, le_rfl⟩ nonneg
  simpa [gap, primitive_zero, sub_nonneg] using bound

/-- A reserved envelope controls the moment by the same stage's surviving bed mass. -/
theorem SmoothStage.profileMoment_le_surviving {h a b : ℝ} {Q q : ℝ → ℝ}
    {W U Uy Uyy K Ky : ℝ → ℝ → ℝ}
    (stage : SmoothStage h a b Q W U q Uy Uyy K Ky) (depth : 0 < h)
    {t reserve : ℝ} (time : t ∈ Ioc a b) (reserve_pos : 0 < reserve)
    (reserved : ReservedEnvelope h (Q t + reserve) (W t) (U t)) :
    DriftShearBound.profileMoment h (U t) ≤ (W t h) ^ 2 / 2 := by
  have ht : t ∈ Icc a b := ⟨time.1.le, time.2⟩
  have mass y hy := stage.mass t ht y hy
  have bed := mass h ⟨depth.le, le_rfl⟩
  have positive : 0 < Q t + reserve := add_pos_of_nonneg_of_pos (bed.1.trans bed.2) reserve_pos
  have cW : ContinuousOn (W t) (Icc 0 h) :=
    stage.contW.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy => ⟨ht, hy⟩
  have cU : ContinuousOn (U t) (Icc 0 h) :=
    stage.contU.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy => ⟨ht, hy⟩
  have strict (y : ℝ) (hy : y ∈ Icc 0 h) : 0 ≤ W t y ∧ W t y < Q t + reserve :=
    ⟨(mass y hy).1, (mass y hy).2.trans_lt (lt_add_of_pos_right _ reserve_pos)⟩
  refine (profileMoment_le_reserved depth.le positive cW cU (stage.surface t ht) strict
    (stage.positiveU t ht) (stage.depthW t time) reserved).trans ?_
  calc
    _ ≤ (Q t + reserve) ^ 2 * ((W t h / (Q t + reserve)) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (primitive_le_half_sq (div_nonneg bed.1 positive.le)
        ((div_lt_one positive).2 (strict h ⟨depth.le, le_rfl⟩).2)) (sq_nonneg _)
    _ = _ := by field_simp [positive.ne']

private theorem profileMoment_eq_zero_of_rest {h : ℝ} {U : ℝ → ℝ} (depth : 0 ≤ h)
    (rest : ∀ y ∈ Icc 0 h, U y = 0) : DriftShearBound.profileMoment h U = 0 := by
  unfold DriftShearBound.profileMoment
  rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun y hy => by
    rw [uIcc_of_le depth] at hy
    simp [rest y hy]), intervalIntegral.integral_zero]

private theorem surviving_bounds_after {h : ℝ} {n : ℕ} {node : ℕ → ℝ} {Q : ℝ → ℝ}
    {W U : ℝ → ℝ → ℝ} (chain : SmoothStages h n node Q W U) (depth : 0 < h)
    (rest : ∀ y ∈ Icc 0 h, U (node 0) y = 0) {t : ℝ}
    (time : t ∈ Ioc (node 0) (node n)) :
    0 ≤ W t h ∧ DriftShearBound.profileMoment h (U t) ≤ (W t h) ^ 2 / 2 := by
  have cover := Ioc_subset_biUnion_Ioc n node time
  simp only [mem_iUnion] at cover
  obtain ⟨i, hi, ht⟩ := cover
  have index := Finset.mem_range.mp hi
  obtain ⟨_, _, _, _, _, stage⟩ := chain.stage i index
  obtain ⟨_, _, _, _, _, first⟩ := chain.stage 0 (lt_of_le_of_lt (Nat.zero_le i) index)
  have closed : t ∈ Icc (node i) (node (i + 1)) := ⟨ht.1.le, ht.2⟩
  have reserve : (0 : ℝ) < 1 := zero_lt_one
  have inherited := chain.preserve depth reserve
    (reservedEnvelope_of_rest reserve rest (first.mass _ (left_mem_Icc.mpr first.ordered.le)))
    i index t closed
  exact ⟨(stage.mass t closed h ⟨depth.le, le_rfl⟩).1,
    stage.profileMoment_le_surviving depth ht reserve inherited⟩

/-- The surviving-momentum bound holds at every time of the closed from-rest schedule. -/
theorem SmoothStages.profileMoment_le_surviving_from_rest {h : ℝ} {n : ℕ} {node : ℕ → ℝ}
    {Q : ℝ → ℝ} {W U : ℝ → ℝ → ℝ} (chain : SmoothStages h n node Q W U) (depth : 0 < h)
    (rest : ∀ y ∈ Icc 0 h, U (node 0) y = 0) :
    ∀ t ∈ Icc (node 0) (node n), DriftShearBound.profileMoment h (U t) ≤ (W t h) ^ 2 / 2 := by
  intro t ht
  rcases ht.1.eq_or_lt with start | after
  · rw [← start, profileMoment_eq_zero_of_rest depth.le rest]
    positivity
  · exact (surviving_bounds_after chain depth rest ⟨after, ht.2⟩).2

/-- A surviving-momentum upper bound and its checked word comparison cover the entire cell. -/
theorem SmoothStages.nativeMoment_le_surviving_word {h a b Ihi Mb : ℝ} {n : ℕ} {node : ℕ → ℝ}
    {Q : ℝ → ℝ} {W U u : ℝ → ℝ → ℝ} (chain : SmoothStages h n node Q W U) (depth : 0 < h)
    (rest : ∀ y ∈ Icc 0 h, U (node 0) y = 0)
    (within : Icc a b ⊆ Icc (node 0) (node n))
    (same : ∀ t ∈ Icc a b, ∀ y ∈ Icc 0 h, u t (1 - y / h) = U t y)
    (surviving : ∀ t ∈ Icc a b, W t h ≤ Ihi) (checked : Ihi ^ 2 ≤ 2 * Mb) :
    ∀ t ∈ Icc a b, DriftShearNative.nativeMoment h (u t) ≤ Mb := by
  intro t ht
  apply nativeMoment_le_of_profile depth.le (same t ht)
  have time := within ht
  rcases time.1.eq_or_lt with start | after
  · rw [← start, profileMoment_eq_zero_of_rest depth.le rest]
    linarith only [sq_nonneg Ihi, checked]
  · obtain ⟨nonnegative, moment⟩ := surviving_bounds_after chain depth rest ⟨after, time.2⟩
    refine moment.trans ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2 ?_)
    simpa only [mul_comm Mb] using (pow_le_pow_left₀ nonnegative (surviving t ht) 2).trans checked

end Navier.Semantics.DriftDepthMonotone

namespace Navier.Semantics.DriftRisingRamp

open Set MeasureTheory FreeSurfaceModeFamily DriftPort

private theorem continuousOn_depth_slice {f : ℝ → ℝ → ℝ} {h t : ℝ} (time : 0 ≤ t)
    (continuous : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) (Icc 0 t ×ˢ Icc 0 h)) :
    ContinuousOn (f t) (Icc 0 h) := by
  have sectionMap : Continuous (fun y : ℝ => (t, y)) := continuous_const.prodMk continuous_id
  have sectionMem : MapsTo (fun y : ℝ => (t, y)) (Icc 0 h) (Icc 0 t ×ˢ Icc 0 h) :=
    fun _ hy => ⟨⟨time, le_rfl⟩, hy⟩
  exact continuous.comp sectionMap.continuousOn sectionMem

/-- The ramp's bed cumulative is the integral of its actual speed at the same time. -/
theorem cumulative_bed_eq_integral (p : Point) (a : ℝ) {t : ℝ} (time : 0 ≤ t) :
    cumulative p a t p.1.depth = ∫ y in (0 : ℝ)..p.1.depth, speed p a t y := by
  rcases time.eq_or_lt with start | positive
  · subst t
    simp only [cumulative, impulse, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div,
      intervalIntegral.integral_same, sub_zero, speed_rest, intervalIntegral.integral_zero]
  have cW := continuousOn_depth_slice (f := cumulative p a) time (continuousOn_cumulative p a time)
  have cU := continuousOn_depth_slice (f := speed p a) time (continuousOn_speed p a time)
  have integrable : IntervalIntegrable (speed p a t) volume 0 p.1.depth :=
    cU.intervalIntegrable_of_Icc p.2.depth.le
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := cumulative p a t) (f' := speed p a t) p.2.depth.le cW
    (fun _ hy => hasDerivAt_cumulative_depth p a positive hy) integrable
  have surface : cumulative p a t 0 = 0 := cumulative_surface p a time
  rw [surface, sub_zero] at integral
  exact integral.symm

/-- The nonnegative step response accumulates while the ramp is rising. -/
theorem speed_mono_time (p : Point) {a y t T : ℝ} (slope : 0 ≤ a)
    (depth : y ∈ Icc 0 p.1.depth) (time : 0 ≤ t) (before : t ≤ T) :
    speed p a t y ≤ speed p a T y := by
  have integral := unitSpeed_integrable p (time.trans before) depth
  have between : t ∈ uIcc 0 T := by
    rw [uIcc_of_le (time.trans before)]
    exact ⟨time, before⟩
  obtain ⟨past, now⟩ := (IntervalIntegrable.trans_iff between).1 integral
  have nonnegative : 0 ≤ ∫ r in t..T, unitSpeed p r y :=
    intervalIntegral.integral_nonneg_of_ae_restrict before <| by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
        (unitSpeed_bounds p (time.trans_lt hr.1) depth).1
  have split := intervalIntegral.integral_add_adjacent_intervals past now
  unfold speed
  exact mul_le_mul_of_nonneg_left (by linarith only [nonnegative, split]) slope

/-- The depth integral of the same rising profile is largest at the end of a cell. -/
theorem cumulative_bed_mono_time (p : Point) {a t T : ℝ} (slope : 0 ≤ a)
    (time : 0 ≤ t) (before : t ≤ T) :
    cumulative p a t p.1.depth ≤ cumulative p a T p.1.depth := by
  rw [cumulative_bed_eq_integral p a time, cumulative_bed_eq_integral p a (time.trans before)]
  have integrable {s : ℝ} (hs : 0 ≤ s) :
      IntervalIntegrable (speed p a s) volume 0 p.1.depth :=
    (continuousOn_depth_slice hs (continuousOn_speed p a hs)).intervalIntegrable_of_Icc p.2.depth.le
  exact intervalIntegral.integral_mono_on p.2.depth.le (integrable time) (integrable (time.trans before))
    (fun _ depth => speed_mono_time p slope depth time before)

/-- An upper bound on the actual endpoint mass supplies the moment throughout the cell. -/
theorem nativeMoment_le_of_endpoint_mass (p : Point) {T last start stop Ihi Mb : ℝ}
    (duration : 0 < T) (stress : 0 ≤ last) (start_nonneg : 0 ≤ start) (stop_le : stop ≤ T)
    (endpoint : cumulative p (last / (T * p.1.density)) stop p.1.depth ≤ Ihi)
    (moment : Ihi ^ 2 ≤ 2 * Mb) :
    let a := last / (T * p.1.density)
    ∀ t ∈ Icc start stop,
      DriftShearNative.nativeMoment p.1.depth
        (fun s => speed p a t (p.1.depth * (1 - s))) ≤ Mb := by
  dsimp only
  let a := last / (T * p.1.density)
  have slope : 0 ≤ a := div_nonneg stress (mul_nonneg duration.le p.2.density.le)
  have stages := (matchesStress p duration stress).smoothStages
  refine stages.nativeMoment_le_surviving_word p.2.depth ?_ ?_ ?_ ?_ moment
  · simp only [node, if_true]
    intro y _
    exact speed_rest p a y
  · simpa only [node, if_true, Nat.one_ne_zero, if_false] using Icc_subset_Icc start_nonneg stop_le
  · intro t _ y _
    rw [sub_sub_cancel, mul_div_cancel₀ _ p.2.depth.ne']
  · intro t ht
    exact (cumulative_bed_mono_time p slope (start_nonneg.trans ht.1) ht.2).trans endpoint

private theorem shear_le (p : Point) {a t : ℝ} (slope : 0 ≤ a) (time : 0 ≤ t) (y : ℝ) :
    shear p a t y ≤ 2 * a * t / kinematic p := by
  have upper := intervalIntegral.integral_mono_on_of_le_Ioo time (unitShear_integrable p time y)
    (g := fun _ => 2 * (kinematic p)⁻¹) intervalIntegrable_const
    (fun r hr => (unitShear_bounds p hr.1 y).2)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at upper
  unfold shear
  refine (mul_le_mul_of_nonneg_left upper slope).trans_eq ?_
  rw [div_eq_mul_inv]
  ring

private theorem speed_le_linear_depth (p : Point) {a t y : ℝ} (slope : 0 ≤ a) (time : 0 ≤ t)
    (hy : y ∈ Icc 0 p.1.depth) :
    speed p a t y ≤ (2 * a * t / kinematic p) * (p.1.depth - y) := by
  rcases time.eq_or_lt with start | positive
  · subst t
    simp only [speed_rest, mul_zero, zero_div, zero_mul, le_rfl]
  let k := 2 * a * t / kinematic p
  let f := fun z : ℝ => speed p a t z + k * z
  have continuousSpeed := continuousOn_depth_slice (f := speed p a) time (continuousOn_speed p a time)
  have continuous : ContinuousOn f (Icc 0 p.1.depth) :=
    continuousSpeed.add (continuousOn_id.const_mul k)
  have derivative (z : ℝ) (hz : z ∈ Ioo 0 p.1.depth) :
      HasDerivAt f (k - shear p a t z) z :=
    ((hasDerivAt_speed_depth p a positive hz).add ((hasDerivAt_id' z).const_mul k)).congr_deriv
      (by rw [mul_one, sub_eq_add_neg, add_comm])
  have growing : MonotoneOn f (Icc 0 p.1.depth) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => k - shear p a t z)
      (convex_Icc _ _) continuous
    · rw [interior_Icc]
      exact fun z hz => (derivative z hz).hasDerivWithinAt
    · exact fun z _ => sub_nonneg.mpr (shear_le p slope time z)
  have bound := growing hy ⟨p.2.depth.le, le_rfl⟩ hy.2
  change speed p a t y + k * y ≤ speed p a t p.1.depth + k * p.1.depth at bound
  rw [speed_bed, zero_add] at bound
  change speed p a t y ≤ k * (p.1.depth - y)
  rw [mul_sub]
  exact le_sub_iff_add_le.mpr bound

/-- A rational expression bounds the surviving mass of the rising ramp at any nonnegative time. -/
theorem cumulative_bed_le (p : Point) {a t : ℝ} (slope : 0 ≤ a) (time : 0 ≤ t) :
    cumulative p a t p.1.depth ≤ a * t * p.1.depth ^ 2 / kinematic p := by
  rw [cumulative_bed_eq_integral p a time]
  let k := 2 * a * t / kinematic p
  have cU := continuousOn_depth_slice (f := speed p a) time (continuousOn_speed p a time)
  have affine : Continuous (fun y : ℝ => k * (p.1.depth - y)) := by fun_prop
  have intU : IntervalIntegrable (speed p a t) volume 0 p.1.depth :=
    cU.intervalIntegrable_of_Icc p.2.depth.le
  have intAffine : IntervalIntegrable (fun y : ℝ => k * (p.1.depth - y)) volume 0 p.1.depth :=
    affine.intervalIntegrable _ _
  have upper := intervalIntegral.integral_mono_on p.2.depth.le intU intAffine
    (fun _ hy => speed_le_linear_depth p slope time hy)
  refine upper.trans_eq ?_
  have intId : IntervalIntegrable (fun y : ℝ => y) volume 0 p.1.depth := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const intId,
    intervalIntegral.integral_const, integral_id]
  simp only [sub_zero, smul_eq_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  unfold k
  ring

/-- The same upper at a window's right endpoint bounds every contained ramp time. -/
theorem cumulative_bed_le_of_le (p : Point) {a t T : ℝ} (slope : 0 ≤ a) (time : 0 ≤ t)
    (before : t ≤ T) : cumulative p a t p.1.depth ≤ a * T * p.1.depth ^ 2 / kinematic p :=
  (cumulative_bed_le p slope time).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left before slope) (sq_nonneg _))
    (div_nonneg p.2.viscosity.le p.2.density.le))

/-- A full-window comparison on physical stress and viscosity supplies every contained cell. -/
theorem nativeMoment_le_rising_words (p : Point) {T last Ihi Mb : ℝ}
    (duration : 0 < T) (stress : 0 ≤ last)
    (surviving : last * p.1.depth ^ 2 ≤ p.1.viscosity * Ihi) (moment : Ihi ^ 2 ≤ 2 * Mb) :
    let a := last / (T * p.1.density)
    ∀ t ∈ Icc 0 T,
      DriftShearNative.nativeMoment p.1.depth
        (fun s => speed p a t (p.1.depth * (1 - s))) ≤ Mb := by
  dsimp only
  let a := last / (T * p.1.density)
  have slope : 0 ≤ a := div_nonneg stress (mul_nonneg duration.le p.2.density.le)
  have same : a * T * p.1.depth ^ 2 / kinematic p = last * p.1.depth ^ 2 / p.1.viscosity := by
    unfold a kinematic
    field_simp [duration.ne', p.2.density.ne', p.2.viscosity.ne']
  have endpoint := cumulative_bed_le p slope duration.le
  rw [same] at endpoint
  refine nativeMoment_le_of_endpoint_mass p duration stress le_rfl le_rfl (endpoint.trans ?_) moment
  exact (div_le_iff₀ p.2.viscosity).2 (by simpa only [mul_comm Ihi] using surviving)

end Navier.Semantics.DriftRisingRamp

/-- info: 'Navier.Semantics.DriftDepthMonotone.primitive_le_half_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.primitive_le_half_sq

/-- info: 'Navier.Semantics.DriftDepthMonotone.SmoothStage.profileMoment_le_surviving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.SmoothStage.profileMoment_le_surviving

/-- info: 'Navier.Semantics.DriftDepthMonotone.SmoothStages.profileMoment_le_surviving_from_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.SmoothStages.profileMoment_le_surviving_from_rest

/-- info: 'Navier.Semantics.DriftDepthMonotone.SmoothStages.nativeMoment_le_surviving_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.SmoothStages.nativeMoment_le_surviving_word

/-- info: 'Navier.Semantics.DriftRisingRamp.cumulative_bed_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.cumulative_bed_eq_integral

/-- info: 'Navier.Semantics.DriftRisingRamp.cumulative_bed_mono_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.cumulative_bed_mono_time

/-- info: 'Navier.Semantics.DriftRisingRamp.nativeMoment_le_of_endpoint_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.nativeMoment_le_of_endpoint_mass

/-- info: 'Navier.Semantics.DriftRisingRamp.cumulative_bed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.cumulative_bed_le

/-- info: 'Navier.Semantics.DriftRisingRamp.cumulative_bed_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.cumulative_bed_le_of_le

/-- info: 'Navier.Semantics.DriftRisingRamp.nativeMoment_le_rising_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.nativeMoment_le_rising_words
