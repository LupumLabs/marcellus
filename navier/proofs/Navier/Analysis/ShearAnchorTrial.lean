import Navier.Analysis.ShearApproximate
import Navier.Analysis.ShearSelectedValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
#. One feasible launch at two observation times

The anchor comparison prices every weak path after phase alignment. The
earlier reading uses the real part of the same feasible path, with no
phase choice. All derivative data are confined to the closed trial interval.
-/

namespace Navier.Shear.Nonlinear

open MeasureTheory Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

/-- A positive lower bound on the shifted radial component turns the
tangent defect into a quadratic allowance in normalized amplitude. -/
theorem tilt_defect_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p h v : H} {ε Q d r : ℝ} (unit : ‖h‖ = 1) (radius : 0 < ε) (stress : 0 ≤ Q)
    (ball : ‖v‖ ≤ ε) (pos : 0 < d) (floor : d ≤ ⟪p, h⟫_ℝ - 2 * ε * Q)
    (small : ‖defect p h‖ ≤ r) :
    ⟪p, v - ε • h⟫_ℝ + Q * ‖v - ε • h‖ ^ 2 ≤ ε * (r^2 / (2 * d)) := by
  have hk : ‖ε⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ radius, mul_one]
    exact ball
  have support := tilt_support (p := p) unit radius.le stress hk
  rw [smul_inv_smul₀ radius.ne'] at support
  refine support.trans (mul_le_mul_of_nonneg_left ?_ radius.le)
  let a := tilt p h ε Q
  have proj : ⟪a, h⟫_ℝ ≤ ‖a‖ := by simpa only [unit, mul_one] using real_inner_le_norm a h
  have lo : d ≤ ⟪a, h⟫_ℝ := by simpa only [a, tilt_inner unit] using floor
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (‖a‖ - ⟪a, h⟫_ℝ) * (‖a‖ + ⟪a, h⟫_ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith only [lo, proj]) (sub_nonneg.mpr proj)
    _ = ‖defect p h‖ ^ 2 := tilt_surplus unit
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) small 2

/-- The derivative and its derivative are taken within the trial slab,
so the endpoint slope is a left derivative. -/
structure TrialDerivatives (f D : ℝ → ℝ) (T : ℝ) : Prop where
  first : ∀ s ∈ Icc (T - 0.000004) T, HasDerivWithinAt f (D s) (Icc (T - 0.000004) T) s
  slope : D T ≤ -0.00007
  second : ∀ s ∈ Icc (T - 0.000004) T, ∃ c : ℝ,
    HasDerivWithinAt D c (Icc (T - 0.000004) T) s ∧ |c| ≤ 20

/-- Apply the mean value theorem to the slope and then to the reading
after subtracting the quadratic lower support. -/
theorem TrialDerivatives.gain {f D : ℝ → ℝ} {T : ℝ} (h : TrialDerivatives f D T) :
    f T + 0.00000000012 ≤ f (T - 0.000004) := by
  let l := T - 0.000004
  have lt : l < T := by unfold l; linarith
  have cd : ContinuousOn D (Icc l T) := fun s hs =>
    (h.second s hs).choose_spec.1.continuousWithinAt
  have slope (s : ℝ) (hs : s ∈ Ioo l T) : D s + 0.00007 + 20 * (s - T) ≤ 0 := by
    have sub : Icc s T ⊆ Icc l T := Icc_subset_Icc_left hs.1.le
    have diff (z : ℝ) (hz : z ∈ Ioo s T) : DifferentiableAt ℝ D z := by
      obtain ⟨c, hc, _⟩ := h.second z (sub (Ioo_subset_Icc_self hz))
      exact (hc.hasDerivAt (Icc_mem_nhds (hs.1.trans hz.1) hz.2)).differentiableAt
    obtain ⟨z, hz, eq⟩ := exists_deriv_eq_slope D hs.2 (cd.mono sub)
      (fun z hz => (diff z hz).differentiableWithinAt)
    obtain ⟨c, hc, bound⟩ := h.second z (sub (Ioo_subset_Icc_self hz))
    rw [(hc.hasDerivAt (Icc_mem_nhds (hs.1.trans hz.1) hz.2)).deriv,
      eq_div_iff (sub_pos.mpr hs.2).ne'] at eq
    linarith only [eq, h.slope, mul_le_mul_of_nonneg_right (abs_le.mp bound).1
      (sub_pos.mpr hs.2).le]
  let g := fun s => f s + 0.00007 * (s - T) + 10 * (s - T)^2
  have cf : ContinuousOn f (Icc l T) := fun s hs => (h.first s hs).continuousWithinAt
  have cg : ContinuousOn g (Icc l T) := by unfold g; fun_prop
  have dg (s : ℝ) (hs : s ∈ Ioo l T) :
      HasDerivAt g (D s + 0.00007 + 20 * (s - T)) s := by
    have d := (hasDerivAt_id' s).sub_const T
    have df := (h.first s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    convert! (df.add (d.const_mul 0.00007)).add ((d.pow 2).const_mul 10) using 1
    ring
  obtain ⟨s, hs, eq⟩ := exists_hasDerivAt_eq_slope g _ lt cg dg
  rw [eq_div_iff (sub_pos.mpr lt).ne'] at eq
  have bound := mul_nonpos_of_nonpos_of_nonneg (slope s hs) (sub_pos.mpr lt).le
  rw [eq] at bound
  unfold g l at bound
  linarith only [bound]

namespace Fourier

variable {W : ℝ → FullEnergy} {T t ε : ℝ}

/-- Shortening the observation slab preserves the weak equation and the
energy inequality. No choice of a continuation at the earlier time is needed. -/
theorem restrict_competitor (hW : W ∈ competitors forms T ε) (ht : t ∈ Icc 0 T) :
    W ∈ competitors forms t ε := by
  obtain ⟨ball, u, h⟩ := hW
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have slab : uIcc 0 t ⊆ uIcc 0 T := by
    rwa [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
  have mono := Measure.restrict_mono (μ := volume) (ν := volume) sub le_rfl
  obtain ⟨M, hM⟩ := h.bounded
  exact ⟨ball, u, {
    weak := fun x => (h.weak x).mono sub
    bounded := ⟨M, fun s hs => hM s (sub hs)⟩
    traces := ae_mono mono h.traces
    energy := h.energy.mono_set slab
    fixed := fun x => ⟨(h.fixed x).1.mono_set slab, ae_mono mono (h.fixed x).2⟩
    inequality := ae_mono mono h.inequality }⟩

/-- A coarse uniform majorant suffices for the lower comparison with
the real supremum. Individual boundedness of each path would not suffice. -/
theorem reading_bddAbove (ht : 0 ≤ t) (ε : ℝ) :
    BddAbove (energies (competitors forms t ε) reading t) := by
  refine ⟨‖(Real.sqrt 2 : ℂ)‖^2 * (Real.exp (10 * t) * ε^2), ?_⟩
  rintro _ ⟨v, ⟨ball, u, h⟩, rfl⟩
  have bound : ‖v t‖ ^ 2 ≤ Real.exp (10 * t) * ‖v 0‖ ^ 2 := by
    refine weak_gronwall (e := v) (by norm_num : (0 : ℝ) ≤ 10) le_rfl h.weak
      (h.energy.const_mul 2) h.inequality ?_ (right_mem_Icc.mpr ht)
    filter_upwards [h.traces] with s hs
    rw [← hs]
    linarith only [linear_bound (u s)]
  have coord : ‖v t (0,1,1) 0‖ ≤ ‖v t‖ :=
    (PiLp.norm_apply_le _ _).trans (lp.norm_apply_le_norm (by norm_num) _ _)
  simp only [reading, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) coord 2).trans
    (bound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ball 2)
      (Real.exp_pos _).le))) (sq_nonneg _)

/-- Normalized squared real reading for the fixed physical path at one percent. -/
def trialReading (W : ℝ → FullEnergy) (s : ℝ) := ((reading (W s)).re / 0.01)^2

/-- No phase condition at the earlier time. -/
theorem trialReading_le (hW : W ∈ competitors forms T 0.01) (ht : t ∈ Icc 0 T) :
    trialReading W t ≤ normalized (t, 0.01) := by
  have mem : ‖reading (W t)‖^2 ∈ energies (competitors forms t 0.01) reading t :=
    ⟨W, restrict_competitor hW ht, rfl⟩
  have le : (reading (W t)).re ^ 2 ≤ optimum t 0.01 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans
      (le_csSup (reading_bddAbove ht.1 _) mem)
  rw [← normalized_physical _ (by norm_num : (0 : ℝ) < 0.01)] at le
  rw [trialReading, div_pow, div_le_iff₀ (by norm_num), mul_comm]
  exact le

/-- Measured launch and adjoint data for a single physical path. -/
structure AnchorLaunch (W : ℝ → FullEnergy) (T : ℝ) (h p : FullEnergy) (r : ℝ) : Prop where
  launch : W 0 = (0.01 : ℝ) • h
  unit : ‖h‖ = 1
  radial : 1.5 ≤ ⟪p, h⟫_ℝ
  tangent : ‖defect p h‖ ≤ r
  amplitude : (reading (W T)).re / 0.01 ∈ Icc (0 : ℝ) 1.537

/-- Normalized squared reading lost to the tangent defect at price 33. -/
def anchorLoss (r : ℝ) : ℝ :=
  let a := r^2 / (2 * (1.5 - 2 * 0.01 * 33))
  2 * 1.537 * a + a^2

private theorem square_allowance {x a allowance : ℝ} (pos : 0 ≤ allowance)
    (hx : 0 ≤ x) (ha : a ≤ 1.537)
    (upper : x ≤ 0.01 * (a + allowance)) :
    x^2 ≤ 0.01^2 * (a^2 + (2 * 1.537 * allowance + allowance^2)) := by
  linarith only [pow_le_pow_left₀ hx upper 2, mul_le_mul_of_nonneg_right ha pos]

variable {h p : FullEnergy} {r : ℝ}

/-- Only the anchor needs a one-sided stress comparison. -/
theorem AnchorLaunch.upper (data : AnchorLaunch W T h p r) (hT : 0 < T)
    (hW : W ∈ competitors forms T 0.01)
    (compare : ∀ v ∈ competitors forms T 0.01, (reading (v T)).re - (reading (W T)).re ≤
      ⟪p, v 0 - W 0⟫_ℝ + 33 * ‖v 0 - W 0‖^2) :
    normalized (T, 0.01) ≤ trialReading W T + anchorLoss r := by
  have bound : optimum T 0.01 ≤
      0.01^2 * (trialReading W T + anchorLoss r) := by
    refine csSup_le ⟨_, W, hW, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, phase⟩ := align v hv
    have last := right_mem_Icc.mpr hT.le
    rw [sensor_eq_reading hT hv last, sensor_eq_reading hT hu last] at phase
    have stress := compare u hu
    rw [← phase, data.launch] at stress
    have cost := tilt_defect_bound data.unit (by norm_num : (0 : ℝ) < 0.01)
      (by norm_num : (0 : ℝ) ≤ 33) hu.1
      (by norm_num : (0 : ℝ) < 1.5 - 2 * 0.01 * 33)
      (sub_le_sub data.radial le_rfl) data.tangent
    unfold anchorLoss
    apply square_allowance (div_nonneg (sq_nonneg _) (by norm_num)) (norm_nonneg _) data.amplitude.2
    rw [mul_add, mul_div_cancel₀ _ (by norm_num)]
    exact sub_le_iff_le_add'.mp (stress.trans cost)
  rw [← normalized_physical _ (by norm_num : (0 : ℝ) < 0.01)] at bound
  linarith only [bound]

/-- The normalized improvement compares two suprema over their respective
weak classes. Neither an optimizer nor its derivative is required. -/
theorem AnchorLaunch.earlier (data : AnchorLaunch W T h p r) (hT : 0.000004 ≤ T)
    (hW : W ∈ competitors forms T 0.01)
    (compare : ∀ v ∈ competitors forms T 0.01, (reading (v T)).re - (reading (W T)).re ≤
      ⟪p, v 0 - W 0⟫_ℝ + 33 * ‖v 0 - W 0‖^2)
    {D : ℝ → ℝ} (trial : TrialDerivatives (trialReading W) D T) :
    normalized (T, 0.01) + (1.2e-10 - anchorLoss r) ≤
      normalized (T - 0.000004, 0.01) := by
  have upper := data.upper (by linarith only [hT]) hW compare
  have lower := trialReading_le hW (t := T - 0.000004) ⟨sub_nonneg.mpr hT, by linarith⟩
  linarith only [upper, trial.gain, lower]

end Fourier
end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.tilt_defect_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.tilt_defect_bound

/-- info: 'Navier.Shear.Nonlinear.TrialDerivatives.gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.TrialDerivatives.gain

/-- info: 'Navier.Shear.Nonlinear.Fourier.restrict_competitor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.restrict_competitor

/-- info: 'Navier.Shear.Nonlinear.Fourier.reading_bddAbove' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.reading_bddAbove

/-- info: 'Navier.Shear.Nonlinear.Fourier.trialReading_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.trialReading_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.AnchorLaunch.upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.AnchorLaunch.upper

/-- info: 'Navier.Shear.Nonlinear.Fourier.AnchorLaunch.earlier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.AnchorLaunch.earlier
