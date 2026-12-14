import Navier.Semantics.DriftNearUniformMoment

/-! Physical depth is measured inward from the forced surface. A constant
reference diffusivity sets the clock, and the velocity is multiplied by
depth so its cumulative mass and its first weighted quadratic moment are
preserved. -/

namespace Navier.Semantics.DriftNearUniformPhysical

open Set MeasureTheory
open DriftShearBound (profileMoment)
open DriftNearUniformSurvival (SmoothCumulativeSubsolution rising_ramp_survival_le)
open DriftNearUniformMoment (profileMoment_le_half_survival_sq)

set_option autoImplicit false

noncomputable section

/-- The physical mass above inward depth `y` at the same physical time. -/
def cumulative (U : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ := ∫ z in (0 : ℝ)..y, U t z

/-- Physical time is `clockScale h k₀ * s` in the normalized clock. -/
def clockScale (h k₀ : ℝ) : ℝ := h ^ 2 / k₀

/-- Smooth contact with the original conservative diffusion law. The time
derivative of the actual cumulative mass is the difference of the interior
and surface conormals. The latter equals minus the imposed flux. -/
structure SmoothPhysicalCumulative (h T : ℝ) (U Uy Wt K : ℝ → ℝ → ℝ) (q : ℝ → ℝ) : Prop where
  continuous : ContinuousOn (fun p : ℝ × ℝ => cumulative U p.1 p.2) (Icc 0 T ×ˢ Icc 0 h)
  velocity : ∀ t ∈ Icc 0 T, ContinuousOn (U t) (Icc 0 h)
  initial : ∀ y ∈ Icc 0 h, U 0 y = 0
  bed : ∀ t ∈ Ioc 0 T, U t h = 0
  timeDeriv : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h,
    HasDerivWithinAt (fun r => cumulative U r y) (Wt t y) (Icc 0 t) t
  depthDeriv : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (U t) (Uy t y) y
  surface : ∀ t ∈ Ioc 0 T,
    HasDerivWithinAt (U t) (Uy t 0) (Icc 0 h) 0 ∧ K t 0 * Uy t 0 = -q t
  conservative : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h,
    Wt t y = K t y * Uy t y - K t 0 * Uy t 0

private theorem clockScale_pos {h k₀ : ℝ} (depth : 0 < h) (diffusivity : 0 < k₀) :
    0 < clockScale h k₀ := div_pos (pow_pos depth 2) diffusivity

private theorem scale_derivative (c x : ℝ) : HasDerivAt (fun y => c * y) c x := by
  simpa only [id_eq, mul_one] using (hasDerivAt_id' x).const_mul c

private theorem scaled_Icc {c x b : ℝ} (positive : 0 ≤ c) (inside : x ∈ Icc 0 b) :
    c * x ∈ Icc 0 (c * b) :=
  ⟨mul_nonneg positive inside.1, mul_le_mul_of_nonneg_left inside.2 positive⟩

private theorem physical_time_mem {c T s : ℝ} (positive : 0 < c) (inside : s ∈ Icc 0 (T / c)) :
    c * s ∈ Icc 0 T := by
  simpa only [mul_div_cancel₀ _ positive.ne'] using scaled_Icc positive.le inside

/-- The normalized cumulative function is the integral of the normalized
velocity over the exact same depth prefix. -/
theorem cumulative_depth_scale (h : ℝ) (U : ℝ → ℝ → ℝ) (t x : ℝ) :
    cumulative U t (h * x) = ∫ z in (0 : ℝ)..x, h * U t (h * z) := by
  rw [cumulative, intervalIntegral.integral_const_mul]
  simpa only [mul_zero, smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_left (U t) h (a := 0) (b := x)).symm

/-- The moment of the normalized velocity `h * U (h * x)` is the original
physical depth moment. -/
theorem profileMoment_depth_scale (h : ℝ) (U : ℝ → ℝ) :
    profileMoment h U = profileMoment 1 (fun x => h * U (h * x)) := by
  have scaled := intervalIntegral.smul_integral_comp_mul_left (fun y => y * U y ^ 2) h
    (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at scaled
  unfold profileMoment
  rw [← scaled, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ => by ring

/-- The physical cumulative solution supplies the subsolution in the unit
slab. The normalized forcing is `(h²/k₀) * q ((h²/k₀)*s)`. -/
theorem to_normalized {h T k₀ : ℝ} {U Uy Wt K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (profile : SmoothPhysicalCumulative h T U Uy Wt K q)
    (depth : 0 < h) (diffusivity : 0 < k₀) :
    let c := clockScale h k₀
    SmoothCumulativeSubsolution (T / c)
      (fun s x => cumulative U (c * s) (h * x))
      (fun s x => c * Wt (c * s) (h * x))
      (fun s x => h * U (c * s) (h * x))
      (fun s x => h ^ 2 * Uy (c * s) (h * x))
      (fun s => c * q (c * s)) (fun s x => K (c * s) (h * x) / k₀) := by
  let c := clockScale h k₀
  have clockPos : 0 < c := clockScale_pos depth diffusivity
  have tClosed {s : ℝ} (hs : s ∈ Icc 0 (T / c)) : c * s ∈ Icc 0 T :=
    physical_time_mem clockPos hs
  have tPositive {s : ℝ} (hs : s ∈ Ioc 0 (T / c)) : c * s ∈ Ioc 0 T :=
    ⟨mul_pos clockPos hs.1, (tClosed ⟨hs.1.le, hs.2⟩).2⟩
  have xClosed {x : ℝ} (hx : x ∈ Icc 0 1) : h * x ∈ Icc 0 h := by
    simpa only [mul_one] using scaled_Icc depth.le hx
  have xInterior {x : ℝ} (hx : x ∈ Ioo 0 1) : h * x ∈ Ioo 0 h :=
    ⟨mul_pos depth hx.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 depth⟩
  change SmoothCumulativeSubsolution (T / c) _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact profile.continuous.comp
      ((continuous_fst.const_mul c).prodMk (continuous_snd.const_mul h)).continuousOn
      (fun _ hp => ⟨tClosed hp.1, xClosed hp.2⟩)
  · intro x hx
    rw [mul_zero, cumulative, intervalIntegral.integral_congr (g := fun _ => 0)]
    · exact intervalIntegral.integral_zero
    · intro z hz
      rw [uIcc_of_le (xClosed hx).1] at hz
      exact profile.initial z ⟨hz.1, hz.2.trans (xClosed hx).2⟩
  · intro s _
    simp [cumulative]
  · intro s hs
    have ht := tPositive hs
    have continuous := profile.velocity (c * s) ⟨ht.1.le, ht.2⟩
    have atBed : h ∈ Icc 0 h := ⟨depth.le, le_rfl⟩
    have : Fact (h ∈ Icc 0 h) := ⟨atBed⟩
    have deriv : HasDerivWithinAt (fun y => cumulative U (c * s) y) (U (c * s) h) (Icc 0 h) h :=
      intervalIntegral.integral_hasDerivWithinAt_right (continuous.intervalIntegrable_of_Icc depth.le)
        (continuous.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc h) (continuous h atBed)
    simpa only [Function.comp_def, profile.bed _ ht, zero_mul] using
      deriv.comp_of_eq 1 (scale_derivative h 1).hasDerivWithinAt (fun _ => xClosed) (by rw [mul_one])
  · intro s hs x hx
    have deriv := profile.timeDeriv (c * s) (tPositive hs) (h * x) (xInterior hx)
    simpa only [Function.comp_def, mul_comm] using
      deriv.comp s (scale_derivative c s).hasDerivWithinAt (fun _ => scaled_Icc clockPos.le)
  · intro s hs x hx
    have ht := tPositive hs
    have hy := xInterior hx
    have continuous := profile.velocity (c * s) ⟨ht.1.le, ht.2⟩
    have integrable := (continuous.mono (Icc_subset_Icc_right hy.2.le)).intervalIntegrable_of_Icc
      (μ := volume) hy.1.le
    have deriv : HasDerivAt (fun y => cumulative U (c * s) y) (U (c * s) (h * x)) (h * x) :=
      intervalIntegral.integral_hasDerivAt_right integrable
        ((continuous.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ hy)
        (continuous.continuousAt (Icc_mem_nhds hy.1 hy.2))
    simpa only [Function.comp_def, mul_comm] using deriv.comp x (scale_derivative h x)
  · intro s hs x hx
    have deriv := profile.depthDeriv (c * s) (tPositive hs) (h * x) (xInterior hx)
    have composed := (deriv.comp x (scale_derivative h x)).const_mul h
    exact composed.congr_deriv (by ring)
  · intro s hs x hx
    have ht := tPositive hs
    change c * Wt (c * s) (h * x) ≤
      c * q (c * s) + K (c * s) (h * x) / k₀ * (h ^ 2 * Uy (c * s) (h * x))
    rw [profile.conservative _ ht _ (xInterior hx), (profile.surface _ ht).2]
    apply le_of_eq
    unfold c clockScale
    ring

/-- The original physical ramp gives a same-history survival cap throughout
the closed time interval. Only the lower coefficient band enters the
comparison. -/
theorem physical_ramp_survival_le {h T k₀ ε qEnd : ℝ} {U Uy Wt K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (profile : SmoothPhysicalCumulative h T U Uy Wt K q)
    (depth : 0 < h) (horizon : 0 < T) (diffusivity : 0 < k₀)
    (epsUpper : ε < 1) (terminalFlux : 0 ≤ qEnd)
    (ramp : ∀ t ∈ Icc 0 T, q t = qEnd * t / T)
    (elliptic : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, (1 - ε) * k₀ ≤ K t y) :
    ∀ t ∈ Icc 0 T, cumulative U t h ≤ qEnd * h ^ 2 / (2 * (1 - ε) * k₀) := by
  let c := clockScale h k₀
  have clockPos : 0 < c := clockScale_pos depth diffusivity
  have normalizedHorizon : 0 < T / c := div_pos horizon clockPos
  have normalizedFlux : 0 ≤ c * qEnd := mul_nonneg clockPos.le terminalFlux
  have positive : 0 < 1 - ε := sub_pos.mpr epsUpper
  let W (s x : ℝ) := cumulative U (c * s) (h * x)
  let a (s x : ℝ) := K (c * s) (h * x) / k₀
  have original := to_normalized (k₀ := k₀) profile depth diffusivity
  have normalized : SmoothCumulativeSubsolution (T / c) W
      (fun s x => c * Wt (c * s) (h * x))
      (fun s x => h * U (c * s) (h * x))
      (fun s x => h ^ 2 * Uy (c * s) (h * x))
      (fun s => (c * qEnd) * s / (T / c)) a := by
    refine ⟨original.continuous, original.initial, original.surface, original.bed,
      original.timeDeriv, original.depthDeriv, original.depthSecond, ?_⟩
    intro s hs x hx
    have flux : c * q (c * s) = (c * qEnd) * s / (T / c) := by
      rw [ramp _ (physical_time_mem clockPos ⟨hs.1.le,hs.2⟩), div_div_eq_mul_div]
      ring
    have interior := original.interior s hs x hx
    change c * Wt (c * s) (h * x) ≤ c * q (c * s) + a s x * (h ^ 2 * Uy (c * s) (h * x)) at interior
    rw [flux] at interior
    exact interior
  have coefficient (s : ℝ) (hs : s ∈ Ioc 0 (T / c)) (x : ℝ) (hx : x ∈ Ioo 0 1) :
      1 - ε ≤ a s x := by
    have t := physical_time_mem clockPos ⟨hs.1.le, hs.2⟩
    exact (le_div_iff₀ diffusivity).mpr
      (elliptic (c * s) ⟨mul_pos clockPos hs.1, t.2⟩ (h * x)
        ⟨mul_pos depth hx.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 depth⟩)
  intro t ht
  have time : t / c ∈ Icc 0 (T / c) :=
    ⟨div_nonneg ht.1 clockPos.le, div_le_div_of_nonneg_right ht.2 clockPos.le⟩
  have converted := rising_ramp_survival_le normalized normalizedHorizon normalizedFlux positive
    coefficient (t / c) time
  have bed : W (t / c) 1 = cumulative U t h := by
    simp only [W, mul_div_cancel₀ _ clockPos.ne', mul_one]
  calc
    cumulative U t h ≤ (c * qEnd) * (t / c) / (2 * (1 - ε) * (T / c)) := bed ▸ converted
    _ ≤ (c * qEnd) * (T / c) / (2 * (1 - ε) * (T / c)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left time.2 normalizedFlux) (by positivity)
    _ = qEnd * h ^ 2 / (2 * (1 - ε) * k₀) := by
      rw [mul_div_mul_right _ _ normalizedHorizon.ne']
      unfold c clockScale
      field_simp

/-- With depth antitonicity and nonnegativity the cap controls the moment of
the original velocity on every physical prefix. -/
theorem physical_ramp_moment_le {h T k₀ ε qEnd : ℝ} {U Uy Wt K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (profile : SmoothPhysicalCumulative h T U Uy Wt K q)
    (depth : 0 < h) (horizon : 0 < T) (diffusivity : 0 < k₀)
    (epsUpper : ε < 1) (terminalFlux : 0 ≤ qEnd)
    (ramp : ∀ t ∈ Icc 0 T, q t = qEnd * t / T)
    (elliptic : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, (1 - ε) * k₀ ≤ K t y)
    (nonnegative : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 h, 0 ≤ U t y)
    (antitone : ∀ t ∈ Icc 0 T, AntitoneOn (U t) (Icc 0 h)) :
    ∀ t ∈ Icc 0 T, cumulative U t h ≤ qEnd * h ^ 2 / (2 * (1 - ε) * k₀) ∧
      profileMoment h (U t) ≤ (qEnd * h ^ 2 / (2 * (1 - ε) * k₀)) ^ 2 / 2 := by
  intro t ht
  have survival := physical_ramp_survival_le profile depth horizon diffusivity epsUpper
    terminalFlux ramp elliptic t ht
  have nonneg : 0 ≤ cumulative U t h := intervalIntegral.integral_nonneg depth.le (nonnegative t ht)
  have moment := profileMoment_le_half_survival_sq depth.le (profile.velocity t ht)
    (nonnegative t ht) (antitone t ht)
  exact ⟨survival, moment.trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ nonneg survival 2) (by norm_num))⟩

/-- Depth two, reference diffusivity eight, physical duration `71/64` and
terminal flux two give the report's unit-depth one-percent case. -/
theorem scaled_one_percent_ramp_whole_window {U Uy Wt K : ℝ → ℝ → ℝ}
    (profile : SmoothPhysicalCumulative 2 (71 / 64) U Uy Wt K (fun t => 2 * t / (71 / 64)))
    (elliptic : ∀ t ∈ Ioc 0 (71 / 64), ∀ y ∈ Ioo 0 2, 198 / 25 ≤ K t y)
    (nonnegative : ∀ t ∈ Icc 0 (71 / 64), ∀ y ∈ Icc 0 2, 0 ≤ U t y)
    (antitone : ∀ t ∈ Icc 0 (71 / 64), AntitoneOn (U t) (Icc 0 2)) :
    ∀ t ∈ Icc 0 (71 / 64), cumulative U t 2 ≤ 50 / 99 ∧
      profileMoment 2 (U t) ≤ 1250 / 9801 ∧ profileMoment 2 (U t) < 23 / 64 := by
  intro t ht
  have lower : ∀ r ∈ Ioc 0 (71 / 64), ∀ y ∈ Ioo 0 2, (1 - 1 / 100) * 8 ≤ K r y := by
    intro r hr y hy
    norm_num
    exact elliptic r hr y hy
  obtain ⟨survival, moment⟩ := physical_ramp_moment_le (k₀ := 8) (ε := 1 / 100) (qEnd := 2)
    profile (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => rfl) lower nonnegative antitone t ht
  norm_num at survival moment
  exact ⟨survival, moment, moment.trans_lt (by norm_num)⟩

end
end Navier.Semantics.DriftNearUniformPhysical

/-- info: 'Navier.Semantics.DriftNearUniformPhysical.cumulative_depth_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformPhysical.cumulative_depth_scale

/-- info: 'Navier.Semantics.DriftNearUniformPhysical.profileMoment_depth_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformPhysical.profileMoment_depth_scale

/-- info: 'Navier.Semantics.DriftNearUniformPhysical.to_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformPhysical.to_normalized

/-- info: 'Navier.Semantics.DriftNearUniformPhysical.physical_ramp_survival_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformPhysical.physical_ramp_survival_le

/-- info: 'Navier.Semantics.DriftNearUniformPhysical.physical_ramp_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformPhysical.physical_ramp_moment_le

/-- info: 'Navier.Semantics.DriftNearUniformPhysical.scaled_one_percent_ramp_whole_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformPhysical.scaled_one_percent_ramp_whole_window
