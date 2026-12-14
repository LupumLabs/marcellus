import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.PhaseLift
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-! Positive polynomial clocks for an ordered list of panels on a straight RT₀ transfer. -/

open MeasureTheory Set
open scoped BigOperators Polynomial Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ChordTiming

noncomputable section

/-- Real interpretation of a submitted rational polynomial. -/
def value (p : ℚ[X]) : ℝ → ℝ := (p.map (Rat.castHom ℝ)).eval

/-- Both the geometric route coordinate and the proposed square-root density
majorant are expressed in the local unit parameter. -/
structure Panel where
  route : ℚ[X]
  majorant : ℚ[X]

namespace Panel

def density (p : Panel) (W : ℝ → ℝ) (s : ℝ) : ℝ :=
  W (value p.route s) * (deriv (value p.route) s) ^ 2

/-- Scalar clock admission. Closed-interval positivity keeps the time change
nonsingular, and the area bound uses the open interval. Physical cell pricing
uses the mass and vacuum checks in `RT0Admitted`. -/
structure Admitted (p : Panel) (W : ℝ → ℝ) : Prop where
  positive : ∀ s ∈ Icc 0 1, 0 < value p.majorant s
  nonneg : ∀ s ∈ Ioo 0 1, 0 ≤ p.density W s
  bound : ∀ s ∈ Ioo 0 1, p.density W s ≤ value p.majorant s ^ 2

/-- Certified length contribution of the panel. -/
def upper (p : Panel) : ℝ := ∫ s in (0 : ℝ)..1, value p.majorant s

/-- Time relative to the beginning of the chord. The offset is the sum of
majorant integrals on preceding panels, before normalization. -/
def clock (p : Panel) (T I previous s : ℝ) : ℝ :=
  (T / I) * (previous + ∫ v in (0 : ℝ)..s, value p.majorant v)

def rate (p : Panel) (T I s : ℝ) : ℝ := (T / I) * value p.majorant s

theorem value_continuous (q : ℚ[X]) : Continuous (value q) := (q.map (Rat.castHom ℝ)).continuous

theorem upper_pos {p : Panel} {W : ℝ → ℝ} (h : p.Admitted W) : 0 < p.upper :=
  intervalIntegral.intervalIntegral_pos_of_pos_on ((value_continuous _).intervalIntegrable ..)
    (fun s hs => h.positive s ⟨hs.1.le, hs.2.le⟩) zero_lt_one

theorem clock_hasDerivAt (p : Panel) (T I previous s : ℝ) :
    HasDerivAt (p.clock T I previous) (p.rate T I s) s := by
  have hc := value_continuous p.majorant
  exact ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add previous).const_mul _

theorem clock_endpoints (p : Panel) (T I previous : ℝ) :
    p.clock T I previous 0 = (T / I) * previous ∧
    p.clock T I previous 1 = (T / I) * (previous + p.upper) := by
  simp [clock, upper]

theorem rate_pos {p : Panel} {W : ℝ → ℝ} (h : p.Admitted W) {T I s : ℝ}
    (hT : 0 < T) (hI : 0 < I) (hs : s ∈ Icc 0 1) : 0 < p.rate T I s :=
  mul_pos (div_pos hT hI) (h.positive s hs)

theorem clock_strictMonoOn {p : Panel} {W : ℝ → ℝ} (h : p.Admitted W) {T I : ℝ}
    (hT : 0 < T) (hI : 0 < I) (previous : ℝ) : StrictMonoOn (p.clock T I previous) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun s _ => (p.clock_hasDerivAt T I previous s).continuousAt.continuousWithinAt)
  intro s hs
  rw [(p.clock_hasDerivAt T I previous s).deriv]
  exact rate_pos h hT hI (interior_subset hs)

private theorem measurable_density (p : Panel) {W : ℝ → ℝ} (hW : Measurable W) : Measurable (p.density W) := by
  have slope : deriv (value p.route) = fun s => (p.route.map (Rat.castHom ℝ)).derivative.eval s :=
    funext fun s => ((p.route.map (Rat.castHom ℝ)).hasDerivAt s).deriv
  unfold density
  rw [slope]
  exact (hW.comp (value_continuous _).measurable).mul
    ((p.route.map (Rat.castHom ℝ)).derivative.continuous.measurable.pow_const 2)

theorem ratio_integrable {p : Panel} {W : ℝ → ℝ} (h : p.Admitted W) (hW : Measurable W) :
    IntervalIntegrable (fun s => p.density W s / value p.majorant s) volume 0 1 := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
  have hi : IntegrableOn (value p.majorant) (Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      ((value_continuous p.majorant).intervalIntegrable ..)
  apply hi.mono' ((p.measurable_density hW).div (value_continuous _).measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
  have hp := h.positive s ⟨hs.1.le, hs.2.le⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (h.nonneg s hs) hp.le)]
  exact (div_le_iff₀ hp).2 (by simpa only [pow_two] using h.bound s hs)

/-- Pointwise squared domination proves the integral used by the clock
itself. This remains valid with arbitrary values at two dry endpoints. -/
theorem ratio_integral_le {p : Panel} {W : ℝ → ℝ} (h : p.Admitted W) (hW : Measurable W) :
    (∫ s in (0 : ℝ)..1, p.density W s / value p.majorant s) ≤ p.upper := by
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (ratio_integrable h hW)
    ((value_continuous _).intervalIntegrable ..)
  intro s hs
  exact (div_le_iff₀ (h.positive s ⟨hs.1.le, hs.2.le⟩)).2 (by simpa only [pow_two] using h.bound s hs)

/-- Parameter integral for the scalar weight `W`, including the time Jacobian. -/
def parameterAction (p : Panel) (W : ℝ → ℝ) (T I : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, p.density W s / p.rate T I s

theorem parameterAction_eq (p : Panel) (W : ℝ → ℝ) (T I : ℝ) :
    p.parameterAction W T I = (I / T) * ∫ s in (0 : ℝ)..1, p.density W s / value p.majorant s := by
  unfold parameterAction rate
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem parameterAction_le {p : Panel} {W : ℝ → ℝ} (h : p.Admitted W) (hW : Measurable W)
    {T I : ℝ} (hT : 0 < T) (hI : 0 < I) : p.parameterAction W T I ≤ (I / T) * p.upper := by
  rw [parameterAction_eq]
  exact mul_le_mul_of_nonneg_left (ratio_integral_le h hW) (div_pos hI hT).le

/-- Exact rational integral computed from the coefficients of the majorant. -/
def rationalUpper (p : Panel) : ℚ :=
  ∑ k ∈ p.majorant.support, p.majorant.coeff k / (k + 1 : ℕ)

theorem upper_eq_rational (p : Panel) : p.upper = (p.rationalUpper : ℝ) := by
  have valSum (s : ℝ) : value p.majorant s =
      ∑ k ∈ p.majorant.support, (p.majorant.coeff k : ℝ) * s ^ k := by
    rw [value, Polynomial.eval_map, Polynomial.eval₂_eq_sum]
    rfl
  unfold upper
  simp_rw [valSum]
  rw [intervalIntegral.integral_finsetSum (s := p.majorant.support)
    (f := fun k (s : ℝ) => (p.majorant.coeff k : ℝ) * s ^ k) (fun k _ =>
    (continuous_const.mul (continuous_id.pow k)).intervalIntegrable ..)]
  simp [intervalIntegral.integral_const_mul, integral_pow, rationalUpper, div_eq_mul_inv]

/-- The semantic inverse selects the unique parameter on the closed panel.
The clock and the integral price can be checked from polynomial coefficients. -/
def parameterAt (p : Panel) (T I previous : ℝ) : ℝ → ℝ :=
  Function.invFunOn (p.clock T I previous) (Icc 0 1)

def physicalRoute (p : Panel) (T I previous : ℝ) : ℝ → ℝ :=
  value p.route ∘ p.parameterAt T I previous

theorem clock_image {p : Panel} {W : ℝ → ℝ} (h : p.Admitted W) {T I : ℝ}
    (hT : 0 < T) (hI : 0 < I) (previous : ℝ) :
    p.clock T I previous '' Icc 0 1 = Icc (p.clock T I previous 0) (p.clock T I previous 1) :=
  ContinuousOn.image_Icc_of_monotoneOn zero_le_one
    (fun s _ => (p.clock_hasDerivAt T I previous s).continuousAt.continuousWithinAt)
    (clock_strictMonoOn h hT hI previous).monotoneOn

theorem parameterAt_clock {p : Panel} {W : ℝ → ℝ} (h : p.Admitted W) {T I : ℝ}
    (hT : 0 < T) (hI : 0 < I) (previous : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    p.parameterAt T I previous (p.clock T I previous s) = s :=
  (clock_strictMonoOn h hT hI previous).injOn.leftInvOn_invFunOn hs

theorem parameterAt_spec {p : Panel} {W : ℝ → ℝ} (h : p.Admitted W) {T I : ℝ}
    (hT : 0 < T) (hI : 0 < I) (previous : ℝ) {t : ℝ}
    (ht : t ∈ Icc (p.clock T I previous 0) (p.clock T I previous 1)) :
    p.parameterAt T I previous t ∈ Icc 0 1 ∧ p.clock T I previous (p.parameterAt T I previous t) = t :=
  Function.invFunOn_pos (show t ∈ p.clock T I previous '' Icc 0 1 by
    rwa [clock_image h hT hI previous])

/-- A strictly positive polynomial on the closed panel has a positive minimum.
The inverse clock is Lipschitz up to both endpoints. -/
theorem parameterAt_lipschitz {p : Panel} {W : ℝ → ℝ} (h : p.Admitted W) {T I : ℝ}
    (hT : 0 < T) (hI : 0 < I) (previous : ℝ) :
    ∃ K, LipschitzOnWith K (p.parameterAt T I previous)
      (Icc (p.clock T I previous 0) (p.clock T I previous 1)) := by
  let f := p.clock T I previous
  have continuousRate : Continuous (p.rate T I) := continuous_const.mul (value_continuous _)
  obtain ⟨m, hm, minimal⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) continuousRate.continuousOn
  let c := p.rate T I m
  have hc : 0 < c := rate_pos h hT hI hm
  have mono := (clock_strictMonoOn h hT hI previous).monotoneOn
  have ordered (x : ℝ) (hx : x ∈ Icc 0 1) (y : ℝ) (hy : y ∈ Icc 0 1) (hxy : x ≤ y) :
      dist x y ≤ c⁻¹ * dist (f x) (f y) := by
    have lower := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv
      (fun z _ => (p.clock_hasDerivAt T I previous z).continuousAt.continuousWithinAt)
      (fun z _ => (p.clock_hasDerivAt T I previous z).differentiableAt.differentiableWithinAt)
      (C := c) (fun z hz => by
        rw [(p.clock_hasDerivAt T I previous z).deriv]
        exact isMinOn_iff.mp minimal z (interior_subset hz)) x hx y hy hxy
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy),
      abs_of_nonpos (sub_nonpos.mpr (mono hx hy hxy)), neg_sub, neg_sub]
    calc
      y - x ≤ (f y - f x) / c := (le_div_iff₀ hc).2 (by simpa only [mul_comm c] using lower)
      _ = c⁻¹ * (f y - f x) := by ring
  refine ⟨⟨c⁻¹, inv_nonneg.mpr hc.le⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro t ht u hu
  change dist (p.parameterAt T I previous t) (p.parameterAt T I previous u) ≤ c⁻¹ * dist t u
  obtain ⟨hx, tx⟩ := parameterAt_spec h hT hI previous ht
  obtain ⟨hy, uy⟩ := parameterAt_spec h hT hI previous hu
  rcases le_total (p.parameterAt T I previous t) (p.parameterAt T I previous u) with hxy | hyx
  · simpa only [f, tx, uy] using ordered _ hx _ hy hxy
  · simpa only [f, tx, uy, dist_comm u t, dist_comm (p.parameterAt T I previous u)]
      using ordered _ hy _ hx hyx

/-- The decoded route is absolutely continuous over the closed physical panel. -/
theorem physicalRoute_absolutelyContinuous {p : Panel} {W : ℝ → ℝ} (h : p.Admitted W) {T I : ℝ}
    (hT : 0 < T) (hI : 0 < I) (previous : ℝ) :
    AbsolutelyContinuousOnInterval (p.physicalRoute T I previous)
      (p.clock T I previous 0) (p.clock T I previous 1) := by
  obtain ⟨K, hk⟩ := parameterAt_lipschitz h hT hI previous
  have smooth : ContDiff ℝ 1 (value p.route) := by
    have same : value p.route = fun x : ℝ => Polynomial.aeval x p.route := by
      funext x
      rw [value, Polynomial.eval_map, Polynomial.aeval_def]
      rfl
    rw [same]
    exact p.route.contDiff_aeval 1
  obtain ⟨L, hl⟩ := smooth.contDiffOn.exists_lipschitzOnWith (n := 1) (by decide)
    (convex_Icc (0 : ℝ) 1) isCompact_Icc
  have order := (clock_strictMonoOn h hT hI previous).monotoneOn
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := L * K)
  rw [uIcc_of_le order]
  exact hl.comp hk fun _ ht => (parameterAt_spec h hT hI previous ht).1

/-- On the physical interior the decoded route derivative is its parameter
derivative divided by the time derivative. -/
theorem physicalRoute_hasDerivAt {p : Panel} {W : ℝ → ℝ} (h : p.Admitted W) {T I : ℝ}
    (hT : 0 < T) (hI : 0 < I) (previous : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt (p.physicalRoute T I previous) (deriv (value p.route) s / p.rate T I s)
      (p.clock T I previous s) := by
  let f := p.clock T I previous
  let k := p.parameterAt T I previous
  let times := Icc (f 0) (f 1)
  have hs' : s ∈ Icc 0 1 := ⟨hs.1.le, hs.2.le⟩
  have mono : StrictMonoOn f (Icc 0 1) := clock_strictMonoOn h hT hI previous
  have left' {x : ℝ} (hx : x ∈ Icc 0 1) : k (f x) = x := parameterAt_clock h hT hI previous hx
  have right' {t : ℝ} (ht : t ∈ times) : k t ∈ Icc 0 1 ∧ f (k t) = t :=
    parameterAt_spec h hT hI previous ht
  have timeNhds : times ∈ 𝓝 (f s) := Icc_mem_nhds
    (mono (left_mem_Icc.mpr zero_le_one) hs' hs.1) (mono hs' (right_mem_Icc.mpr zero_le_one) hs.2)
  obtain ⟨_, lipschitz⟩ := parameterAt_lipschitz h hT hI previous
  have invContinuous : ContinuousAt k (f s) :=
    (lipschitz.continuousOn _ (mem_of_mem_nhds timeNhds)).continuousAt timeNhds
  have invDeriv : HasDerivAt k (p.rate T I s)⁻¹ (f s) :=
    HasDerivAt.of_local_left_inverse invContinuous
      (by rw [left' hs']; exact p.clock_hasDerivAt T I previous s)
      (rate_pos h hT hI hs').ne' (Filter.mem_of_superset timeNhds fun t ht => (right' ht).2)
  have routeDeriv : HasDerivAt (value p.route) (deriv (value p.route) s) (k (f s)) := by
    rw [left' hs']
    exact ((p.route.map (Rat.castHom ℝ)).hasDerivAt s).differentiableAt.hasDerivAt
  simpa only [physicalRoute, div_eq_mul_inv] using routeDeriv.comp_of_eq (f s) invDeriv rfl

/-- Scalar action density for `W` and the decoded route in physical time. -/
def physicalDensity (p : Panel) (W : ℝ → ℝ) (T I previous t : ℝ) : ℝ :=
  W (p.physicalRoute T I previous t) * (deriv (p.physicalRoute T I previous) t) ^ 2

/-- Substitution gives the physical-time integral for the scalar weight
`W`. The RT₀ field interpretation is supplied by `rt0_panel_action`. -/
theorem physical_action {p : Panel} {W : ℝ → ℝ} (h : p.Admitted W) (hW : Measurable W) {T I : ℝ}
    (hT : 0 < T) (hI : 0 < I) (previous : ℝ) :
    let f := p.clock T I previous
    let energy := p.physicalDensity W T I previous
    IntervalIntegrable energy volume (f 0) (f 1) ∧
      (∫ t in f 0..f 1, energy t) = p.parameterAction W T I := by
  dsimp only
  let f := p.clock T I previous
  let energy := p.physicalDensity W T I previous
  have hc : ContinuousOn f (uIcc 0 1) := fun s _ =>
    (p.clock_hasDerivAt T I previous s).continuousAt.continuousWithinAt
  have hd (s : ℝ) (_ : s ∈ Ioo (min 0 1) (max 0 1)) : HasDerivAt f (p.rate T I s) s :=
    p.clock_hasDerivAt T I previous s
  have hn (s : ℝ) (hs : s ∈ Ioo (min 0 1) (max 0 1)) : 0 ≤ p.rate T I s := by
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hs
    exact (rate_pos h hT hI ⟨hs.1.le, hs.2.le⟩).le
  have eqOn (s : ℝ) (hs : s ∈ Ioo 0 1) :
      (energy ∘ f) s * p.rate T I s = p.density W s / p.rate T I s := by
    have hs' : s ∈ Icc 0 1 := ⟨hs.1.le, hs.2.le⟩
    change (W (p.physicalRoute T I previous (f s)) * deriv (p.physicalRoute T I previous) (f s) ^ 2)
      * p.rate T I s = _
    rw [(physicalRoute_hasDerivAt h hT hI previous hs).deriv]
    simp only [physicalRoute, Function.comp_apply, f, parameterAt_clock h hT hI previous hs']
    unfold density
    field_simp [(rate_pos h hT hI hs').ne']
  have ratioEq (s : ℝ) : p.density W s / p.rate T I s =
      (I / T) * (p.density W s / value p.majorant s) := by
    simp only [rate, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have integrable : IntervalIntegrable (fun s => p.density W s / p.rate T I s) volume 0 1 := by
    simp_rw [ratioEq]
    exact (ratio_integrable h hW).const_mul _
  constructor
  · apply (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hc hd hn).1
    exact integrable.congr_uIoo (by
      rw [uIoo_of_le zero_le_one]
      exact fun s hs => (eqOn s hs).symm)
  · exact (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := energy) hc hd hn).symm.trans
      (intervalIntegral.integral_congr_Ioo_of_le zero_le_one eqOn)

/-- Strict pre-contact and the hit at the last point transfer to physical
time, including the left endpoint and excluding the contact instant. -/
theorem first_contact {p : Panel} {W : ℝ → ℝ} (h : p.Admitted W) {T I : ℝ}
    (hT : 0 < T) (hI : 0 < I) (previous : ℝ) (guard : ℝ → ℝ) (threshold : ℝ)
    (before : ∀ s ∈ Ico 0 1, guard (value p.route s) < threshold)
    (hit : guard (value p.route 1) = threshold) :
    (∀ t ∈ Ico (p.clock T I previous 0) (p.clock T I previous 1),
      guard (p.physicalRoute T I previous t) < threshold) ∧
    guard (p.physicalRoute T I previous (p.clock T I previous 1)) = threshold := by
  constructor
  · intro t ht
    obtain ⟨hs, exactTime⟩ := parameterAt_spec h hT hI previous ⟨ht.1, ht.2.le⟩
    apply before _ ⟨hs.1, ?_⟩
    apply lt_of_le_of_ne hs.2
    intro atEnd
    rw [atEnd] at exactTime
    exact ht.2.ne' exactTime
  · simpa only [physicalRoute, Function.comp_apply, parameterAt_clock h hT hI previous
      (right_mem_Icc.mpr zero_le_one)] using hit

/-- On an increasing geometric panel, an increasing affine guard reaches its
threshold strictly for the first time at the last point if it equals the threshold there. -/
theorem affine_guard_first_contact {p : Panel} {W : ℝ → ℝ} (h : p.Admitted W) {T I : ℝ}
    (hT : 0 < T) (hI : 0 < I) (previous start increment threshold : ℝ) (hinc : 0 < increment)
    (forward : StrictMonoOn (value p.route) (Icc 0 1))
    (hit : start + increment * value p.route 1 = threshold) :
    (∀ t ∈ Ico (p.clock T I previous 0) (p.clock T I previous 1),
      start + increment * p.physicalRoute T I previous t < threshold) ∧
    start + increment * p.physicalRoute T I previous (p.clock T I previous 1) = threshold := by
  apply first_contact h hT hI previous (fun r => start + increment * r) threshold _ hit
  intro s hs
  rw [← hit]
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (forward ⟨hs.1, hs.2.le⟩ (right_mem_Icc.mpr zero_le_one) hs.2) hinc) start

/-- A certified nonnegative geometric rate remains nonnegative when scaled
to physical time. It can multiply every face of the same signed transfer. -/
theorem physicalRate_nonneg {p : Panel} {W : ℝ → ℝ} (h : p.Admitted W) {T I : ℝ}
    (hT : 0 < T) (hI : 0 < I) (previous : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (forward : 0 ≤ deriv (value p.route) s) :
    0 ≤ deriv (p.physicalRoute T I previous) (p.clock T I previous s) := by
  rw [(physicalRoute_hasDerivAt h hT hI previous hs).deriv]
  exact div_nonneg forward (rate_pos h hT hI ⟨hs.1.le, hs.2.le⟩).le

end Panel

/-- The shared normalization along the whole chord. -/
def total {n : ℕ} (panels : Fin n → Panel) : ℝ := ∑ i, (panels i).upper

/-- The certified price for a rational duration requires only coefficient
sums, arithmetic on rationals, and the already checked panel inequalities. -/
theorem price_eq_rational {n : ℕ} (panels : Fin n → Panel) (T : ℚ) :
    (total panels) ^ 2 / (T : ℝ) = (((∑ i, (panels i).rationalUpper) ^ 2 / T : ℚ) : ℝ) := by
  simp [total, Panel.upper_eq_rational]

theorem total_pos {n : ℕ} (hn : 0 < n) {panels : Fin n → Panel} {W : ℝ → ℝ}
    (admitted : ∀ i, (panels i).Admitted W) : 0 < total panels := by
  exact Finset.sum_pos (fun i _ => Panel.upper_pos (admitted i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- Every panel uses the same time budget and normalization. Their actions
therefore sum to at most the square of the total majorant integral divided by
the chord duration. -/
theorem parameterAction_sum_le {n : ℕ} (hn : 0 < n) (panels : Fin n → Panel) {W : ℝ → ℝ}
    (admitted : ∀ i, (panels i).Admitted W) (hW : Measurable W) {T : ℝ} (hT : 0 < T) :
    (∑ i, (panels i).parameterAction W T (total panels)) ≤ (total panels) ^ 2 / T := by
  calc
    _ ≤ ∑ i, (total panels / T) * (panels i).upper :=
      Finset.sum_le_sum fun i _ => Panel.parameterAction_le (admitted i) hW hT (total_pos hn admitted)
    _ = _ := by rw [← Finset.mul_sum]; change total panels / T * total panels = _; ring

/-- Sum of unnormalized length contributions strictly before index `k`. -/
def previous {n : ℕ} (panels : Fin n → Panel) (k : ℕ) : ℝ :=
  ∑ i, if i.val < k then (panels i).upper else 0

theorem previous_zero {n : ℕ} (panels : Fin n → Panel) : previous panels 0 = 0 := by simp [previous]

theorem previous_end {n : ℕ} (panels : Fin n → Panel) : previous panels n = total panels := by
  simp [previous, total]

theorem previous_succ {n : ℕ} (panels : Fin n → Panel) (i : Fin n) :
    previous panels (i.val + 1) = previous panels i.val + (panels i).upper := by
  have each (j : Fin n) : (if j.val < i.val + 1 then (panels j).upper else 0) =
      (if j.val < i.val then (panels j).upper else 0) + (if j = i then (panels i).upper else 0) := by
    by_cases he : j = i
    · subst j
      simp
    · have ne : j.val ≠ i.val := fun eq => he (Fin.ext eq)
      have ord : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simp [he, ord]
  simp only [previous, each, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

def seam {n : ℕ} (panels : Fin n → Panel) (T : ℝ) (k : ℕ) : ℝ :=
  (T / total panels) * previous panels k

theorem seam_endpoints {n : ℕ} (hn : 0 < n) (panels : Fin n → Panel) {W : ℝ → ℝ}
    (admitted : ∀ i, (panels i).Admitted W) (T : ℝ) :
    seam panels T 0 = 0 ∧ seam panels T n = T := by
  simp [seam, previous_zero, previous_end, (total_pos hn admitted).ne']

theorem panel_seams {n : ℕ} (panels : Fin n → Panel) (T : ℝ) (i : Fin n) :
    let t := (panels i).clock T (total panels) (previous panels i.val)
    t 0 = seam panels T i.val ∧ t 1 = seam panels T (i.val + 1) := by
  simpa only [seam, previous_succ] using (panels i).clock_endpoints T (total panels) (previous panels i.val)

/-- Equality of two neighboring geometric endpoints gives equality of their
decoded cumulative route coordinate at the shared physical time. -/
theorem physicalRoute_join {n : ℕ} (hn : 0 < n) (panels : Fin n → Panel) {W : ℝ → ℝ}
    (admitted : ∀ i, (panels i).Admitted W) {T : ℝ} (hT : 0 < T)
    (i j : Fin n) (next : i.val + 1 = j.val)
    (joined : value (panels i).route 1 = value (panels j).route 0) :
    (panels i).physicalRoute T (total panels) (previous panels i.val) (seam panels T j.val) =
      (panels j).physicalRoute T (total panels) (previous panels j.val) (seam panels T j.val) := by
  have left' := (panel_seams panels T i).2.trans (congrArg (seam panels T) next)
  have right' := (panel_seams panels T j).1
  calc
    _ = value (panels i).route 1 := by
      rw [← left', Panel.physicalRoute, Function.comp_apply,
        Panel.parameterAt_clock (admitted i) hT (total_pos hn admitted) _ (right_mem_Icc.mpr zero_le_one)]
    _ = _ := joined
    _ = _ := by
      rw [← right', Panel.physicalRoute, Function.comp_apply,
        Panel.parameterAt_clock (admitted j) hT (total_pos hn admitted) _ (left_mem_Icc.mpr zero_le_one)]

/-- Scalar timing estimate for a supplied weight. The integrals use the
actual derivatives of the decoded routes on their physical time intervals. -/
theorem physical_action_sum {n : ℕ} (hn : 0 < n) (panels : Fin n → Panel) {W : ℝ → ℝ}
    (admitted : ∀ i, (panels i).Admitted W) (hW : Measurable W) {T : ℝ} (hT : 0 < T) :
    let energy := fun i : Fin n => (panels i).physicalDensity W T (total panels) (previous panels i.val)
    (∀ i : Fin n, IntervalIntegrable (energy i) volume (seam panels T i.val) (seam panels T (i.val + 1))) ∧
    (∑ i : Fin n, ∫ t in seam panels T i.val..seam panels T (i.val + 1), energy i t)
      ≤ (total panels) ^ 2 / T := by
  dsimp only
  have panel (i : Fin n) := Panel.physical_action (admitted i) hW hT (total_pos hn admitted) (previous panels i.val)
  simp only [(panel_seams panels T _).1, (panel_seams panels T _).2] at panel
  constructor
  · exact fun i => (panel i).1
  · simpa only [fun i => (panel i).2] using (parameterAction_sum_le hn panels admitted hW hT)

open Navier.HangingFaceFlux Navier.HangingFaceFlux.RepairContract
open FrozenTrace (Square)
open OldOptimum (Faces)
open RectangularSweep.RT0Representation (faceSmul)

/-- Density of the route's squared speed for the supplied fixed transfer
field. A wet-or-zero condition is required when interpreting the quotients as
physical kinetic energy. -/
def rt0Weight {J : Type*} [Fintype J] (cells : J → Square) (faces : J → Faces)
    (a b : J → ℝ) (r : ℝ) : ℝ :=
  ∑ j, PhaseLift.cellQuadratic (cells j) (faces j) / ((1 - r) * a j + r * b j)

theorem rt0Weight_measurable {J : Type*} [Fintype J] (cells : J → Square) (faces : J → Faces)
    (a b : J → ℝ) : Measurable (rt0Weight cells faces a b) := by
  unfold rt0Weight
  fun_prop

/-- The uniform amount per unit area in a single cell. -/
def uniformDensity (cell : Square) (amount : ℝ) (_ : ℂ) : ℝ := amount / cell.side ^ 2

def uniformVelocity (cell : Square) (faces : Faces) (amount : ℝ) (z : ℂ) : ℂ :=
  (uniformDensity cell amount z)⁻¹ • faces.onSquare cell z

/-- The decoded velocity realizes the instantaneous face field on a wet cell.
A dry cell is admitted when its instantaneous face field vanishes. -/
theorem realizes_uniform (cell : Square) (faces : Faces) (amount : ℝ) (hm : 0 ≤ amount)
    (wet : 0 < amount ∨ faces = ⟨0, 0, 0, 0⟩) :
    RealizesCell cell faces amount (uniformDensity cell amount) (uniformVelocity cell faces amount) where
  integrable := cell.integrable_cell continuousOn_const
  nonneg := .of_forall fun _ => div_nonneg hm (sq_nonneg _)
  total := by
    have area := integral_const_mul (μ := volume.restrict cell.cell) (amount / cell.side ^ 2)
      (fun _ : ℂ => (1 : ℝ))
    simp only [mul_one, cell.integral_one] at area
    change (∫ _ : ℂ in cell.cell, amount / cell.side ^ 2) = amount
    rw [area]
    field_simp [cell.side_pos.ne']
  momentum := .of_forall fun z => by
    rcases wet with wet | rfl
    · simp only [uniformVelocity, uniformDensity, smul_smul,
        mul_inv_cancel₀ (div_pos wet (sq_pos_of_pos cell.side_pos)).ne', one_smul]
    · simp [uniformVelocity, Faces.onSquare, Faces.parent, PhysicalRT0.ParentRT0.eval,
        show (⟨0, 0⟩ : ℂ) = 0 from rfl]

/-- The true spatial action of the stated uniform density and velocity.
`realizes_uniform` carries the separate mass and vacuum premises. -/
theorem uniform_spatial_action (cell : Square) (faces : Faces) (amount : ℝ) :
    (∫ z in cell.cell, uniformDensity cell amount z * ‖uniformVelocity cell faces amount z‖ ^ 2) =
      PhaseLift.cellQuadratic cell faces / amount := by
  simp only [uniformDensity, uniformVelocity, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  simp_rw [← mul_assoc]
  rw [integral_const_mul, PhaseLift.cellQuadratic_eq_integral]
  by_cases hm : amount = 0
  · simp [hm]
  · field_simp [hm, cell.side_pos.ne']

theorem cellQuadratic_smul (cell : Square) (faces : Faces) (scale : ℝ) :
    PhaseLift.cellQuadratic cell (faceSmul scale faces) =
      PhaseLift.cellQuadratic cell faces * scale ^ 2 := by
  unfold PhaseLift.cellQuadratic Faces.meanSq faceSmul
  ring

/-- At every physical-time point, a single rate scales all the submitted
cell fields. Any active cell must be wet, and the action is the sum of the
actual spatial kinetic energies of those realized fields. -/
theorem rt0_slice {J : Type*} [Fintype J] (cells : J → Square) (faces : J → Faces)
    (a b : J → ℝ) (r v : ℝ)
    (nonneg : ∀ j, 0 ≤ (1 - r) * a j + r * b j)
    (wet : ∀ j, 0 < (1 - r) * a j + r * b j ∨ faceSmul v (faces j) = ⟨0, 0, 0, 0⟩) :
    let m := fun j => (1 - r) * a j + r * b j
    let q := fun j => faceSmul v (faces j)
    (∀ j, RealizesCell (cells j) (q j) (m j) (uniformDensity (cells j) (m j))
      (uniformVelocity (cells j) (q j) (m j))) ∧
    (∑ j, ∫ z in (cells j).cell, uniformDensity (cells j) (m j) z *
      ‖uniformVelocity (cells j) (q j) (m j) z‖ ^ 2) = rt0Weight cells faces a b r * v ^ 2 := by
  dsimp only
  refine ⟨fun j => realizes_uniform _ _ _ (nonneg j) (wet j), ?_⟩
  rw [rt0Weight, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [uniform_spatial_action, cellQuadratic_smul]
  ring

/-- Interpolated amount of a cell at the common route coordinate. -/
def routeMass (a b r : ℝ) : ℝ := (1 - r) * a + r * b

/-- Admission for physical RT₀ pricing. At zero mass the instantaneous
parameter-space face vector must vanish. The positive clock derivative
preserves this equality after retiming. -/
structure RT0Admitted {J : Type*} [Fintype J] (p : Panel) (cells : J → Square) (faces : J → Faces)
    (a b : J → ℝ) : Prop where
  timing : p.Admitted (rt0Weight cells faces a b)
  mass_nonneg : ∀ s ∈ Ioo 0 1, ∀ j, 0 ≤ routeMass (a j) (b j) (value p.route s)
  vacuum : ∀ s ∈ Ioo 0 1, ∀ j, routeMass (a j) (b j) (value p.route s) = 0 →
    faceSmul (deriv (value p.route) s) (faces j) = ⟨0, 0, 0, 0⟩

/-- A sufficient test from the endpoint amounts. An interior route coordinate
is wet in every cell with positive total endpoint mass. Permanently dry cells
must carry zero submitted faces. -/
theorem rt0Admitted_of_endpoints {J : Type*} [Fintype J] {p : Panel}
    (cells : J → Square) (faces : J → Faces) (a b : J → ℝ) (timing : p.Admitted (rt0Weight cells faces a b))
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (wet : ∀ j, 0 < a j + b j ∨ faces j = ⟨0, 0, 0, 0⟩)
    (inside : ∀ s ∈ Ioo 0 1, value p.route s ∈ Ioo 0 1) : RT0Admitted p cells faces a b where
  timing := timing
  mass_nonneg s hs j := add_nonneg (mul_nonneg (sub_nonneg.mpr (inside s hs).2.le) (ha j))
    (mul_nonneg (inside s hs).1.le (hb j))
  vacuum s hs j dry := by
    rcases wet j with pos | zero
    · obtain ⟨left, right⟩ := inside s hs
      have terms := add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr right.le) (ha j))
        (mul_nonneg left.le (hb j))
      obtain ⟨h₁, h₂⟩ := terms.mp dry
      have za := (mul_eq_zero.mp h₁).resolve_left (sub_pos.mpr right).ne'
      have zb := (mul_eq_zero.mp h₂).resolve_left left.ne'
      rw [za, zb] at pos
      linarith
    · simp [zero, faceSmul]

/-- The local density and velocity use the same decoded coordinate and actual
physical derivative as the prescribed four instantaneous face values. -/
def RealizesRouteAt (cell : Square) (faces : Faces) (a b : ℝ) (r : ℝ → ℝ) (t : ℝ) : Prop :=
  let m := routeMass a b (r t)
  let q := faceSmul (deriv r t) faces
  RealizesCell cell q m (uniformDensity cell m) (uniformVelocity cell q m)

/-- Actual space-time kinetic density of one uniform cell on the decoded route. -/
def routeEnergy (cell : Square) (faces : Faces) (a b : ℝ) (r : ℝ → ℝ) : ℝ × ℂ → ℝ :=
  FiniteAction.actionDensity (fun t => uniformDensity cell (routeMass a b (r t)))
    (fun t => uniformVelocity cell (faceSmul (deriv r t) faces) (routeMass a b (r t)))

private theorem reconstruction_continuous (cell : Square) (faces : Faces) : Continuous (faces.onSquare cell) := by
  change Continuous (fun z => Complex.equivRealProdCLM.symm (_, _))
  simp only [Faces.parent]
  fun_prop

private theorem reconstruction_scale (cell : Square) (faces : Faces) (v : ℝ) (z : ℂ) :
    (faceSmul v faces).onSquare cell z = v • faces.onSquare cell z := by
  apply Complex.ext <;>
    simp [faceSmul, Faces.onSquare, Faces.parent, PhysicalRT0.ParentRT0.eval, Complex.real_smul] <;> ring

private theorem routeEnergy_spatial (cell : Square) (faces : Faces) (a b : ℝ) (r : ℝ → ℝ) (t : ℝ) :
    Integrable (fun z => routeEnergy cell faces a b r (t, z)) (volume.restrict cell.cell) := by
  let ρ := routeMass a b (r t) / cell.side ^ 2
  apply cell.integrable_cell
  change ContinuousOn (fun z : ℂ => ρ * ‖ρ⁻¹ • (faceSmul (deriv r t) faces).onSquare cell z‖ ^ 2) cell.closed
  exact ((continuous_const (y := ρ)).mul (((continuous_const (y := ρ⁻¹)).smul
    (reconstruction_continuous cell (faceSmul (deriv r t) faces))).norm.pow 2)).continuousOn

theorem routeFields_measurable {μ : Measure ℝ} (cell : Square) (faces : Faces) (a b : ℝ)
    (r : ℝ → ℝ) (hr : AEMeasurable r μ) :
    let space := μ.prod (volume.restrict cell.cell)
    AEStronglyMeasurable (fun tz : ℝ × ℂ => uniformDensity cell (routeMass a b (r tz.1)) tz.2) space ∧
      AEStronglyMeasurable (fun tz : ℝ × ℂ => uniformVelocity cell (faceSmul (deriv r tz.1) faces)
        (routeMass a b (r tz.1)) tz.2) space := by
  have hm : AEMeasurable (fun t => routeMass a b (r t)) μ :=
    ((aemeasurable_const.sub hr).mul aemeasurable_const).add (hr.mul aemeasurable_const)
  have hd : AEMeasurable (fun t => routeMass a b (r t) / cell.side ^ 2) μ := hm.div aemeasurable_const
  constructor
  · exact hd.comp_fst.aestronglyMeasurable
  · simp only [uniformVelocity, uniformDensity, reconstruction_scale]
    exact (hd.inv.comp_fst.smul ((measurable_deriv r).aemeasurable.comp_fst.smul
      (reconstruction_continuous cell faces).measurable.aemeasurable.comp_snd)).aestronglyMeasurable

private theorem rt0_time_admission {J : Type*} [Fintype J] {p : Panel} {cells : J → Square}
    {faces : J → Faces} {a b : J → ℝ} (h : RT0Admitted p cells faces a b) {T I : ℝ}
    (hT : 0 < T) (hI : 0 < I) (previous : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (p.clock T I previous 0) (p.clock T I previous 1)) :
    let r := p.physicalRoute T I previous
    (∀ j, 0 ≤ routeMass (a j) (b j) (r t)) ∧
    (∀ j, 0 < routeMass (a j) (b j) (r t) ∨ faceSmul (deriv r t) (faces j) = ⟨0, 0, 0, 0⟩) := by
  let s := p.parameterAt T I previous t
  obtain ⟨closed, exactTime⟩ := Panel.parameterAt_spec h.timing hT hI previous ⟨ht.1.le, ht.2.le⟩
  have mono := Panel.clock_strictMonoOn h.timing hT hI previous
  have hs : s ∈ Ioo 0 1 :=
    ⟨(mono.lt_iff_lt (left_mem_Icc.mpr zero_le_one) closed).mp (exactTime.symm ▸ ht.1),
     (mono.lt_iff_lt closed (right_mem_Icc.mpr zero_le_one)).mp (exactTime.symm ▸ ht.2)⟩
  refine ⟨fun j => h.mass_nonneg s hs j, fun j => ?_⟩
  rcases (h.mass_nonneg s hs j).lt_or_eq with wet | dry
  · exact .inl wet
  · right
    have zero := h.vacuum s hs j dry.symm
    have derivative := (Panel.physicalRoute_hasDerivAt h.timing hT hI previous hs).deriv
    rw [show p.clock T I previous s = t from exactTime] at derivative
    rw [derivative]
    have scale (v d : ℝ) (q : Faces) : faceSmul (v / d) q = faceSmul d⁻¹ (faceSmul v q) := by
      ext <;> simp only [faceSmul] <;> ring
    rw [scale, zero]
    simp [faceSmul]

/-- Per-panel RT₀ soundness. All reconstructed cell fields realize their
prescribed momenta throughout the open physical panel. Their actual kinetic
densities are integrable on time × cell, and the sum of those product-space
integrals is exactly the scalar parameter integral used to price the panel. -/
theorem rt0_panel_action {J : Type*} [Fintype J] {p : Panel} {cells : J → Square}
    {faces : J → Faces} {a b : J → ℝ} (h : RT0Admitted p cells faces a b)
    {T I : ℝ} (hT : 0 < T) (hI : 0 < I) (previous : ℝ) :
    let f := p.clock T I previous
    let r := p.physicalRoute T I previous
    let slab := volume.restrict (Ioo (f 0) (f 1))
    (∀ t ∈ Ioo (f 0) (f 1), ∀ j, RealizesRouteAt (cells j) (faces j) (a j) (b j) r t) ∧
    (∀ j, Integrable (routeEnergy (cells j) (faces j) (a j) (b j) r)
      (slab.prod (volume.restrict (cells j).cell))) ∧
    (∑ j, ∫ tz, routeEnergy (cells j) (faces j) (a j) (b j) r tz
      ∂slab.prod (volume.restrict (cells j).cell)) = p.parameterAction (rt0Weight cells faces a b) T I := by
  let f := p.clock T I previous
  let r := p.physicalRoute T I previous
  let μ : Measure ℝ := volume.restrict (Ioo (f 0) (f 1))
  let ν (j : J) : Measure ℂ := volume.restrict (cells j).cell
  let E (j : J) := routeEnergy (cells j) (faces j) (a j) (b j) r
  let scalar := p.physicalDensity (rt0Weight cells faces a b) T I previous
  have order : f 0 ≤ f 1 := (Panel.clock_strictMonoOn h.timing hT hI previous).monotoneOn
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hr : AEMeasurable r μ := by
    have cont := (Panel.physicalRoute_absolutelyContinuous h.timing hT hI previous).continuousOn
    rw [uIcc_of_le order] at cont
    exact (cont.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
  have inside : ∀ᵐ t ∂μ, t ∈ Ioo (f 0) (f 1) := ae_restrict_mem measurableSet_Ioo
  have measurable (j : J) : AEStronglyMeasurable (E j) (μ.prod (ν j)) := by
    obtain ⟨den, vel⟩ := routeFields_measurable (cells j) (faces j) (a j) (b j) r hr
    exact (den.aemeasurable.mul (vel.norm.aemeasurable.pow_const 2)).aestronglyMeasurable
  have realization (t : ℝ) (ht : t ∈ Ioo (f 0) (f 1)) :=
    rt0_slice cells faces a b (r t) (deriv r t)
      (rt0_time_admission h hT hI previous ht).1 (rt0_time_admission h hT hI previous ht).2
  have sumAt (t : ℝ) (ht : t ∈ Ioo (f 0) (f 1)) : (∑ j, ∫ z, E j (t, z) ∂ν j) = scalar t :=
    (realization t ht).2
  have nonneg (j : J) (t : ℝ) (ht : t ∈ Ioo (f 0) (f 1)) (z : ℂ) : 0 ≤ E j (t, z) :=
    mul_nonneg (div_nonneg ((rt0_time_admission h hT hI previous ht).1 j) (sq_nonneg _)) (sq_nonneg _)
  have action := Panel.physical_action h.timing (rt0Weight_measurable cells faces a b) hT hI previous
  have scalarInt : Integrable scalar μ := (intervalIntegrable_iff_integrableOn_Ioo_of_le order).1 action.1
  have productInt (j : J) : Integrable (E j) (μ.prod (ν j)) := by
    apply (integrable_prod_iff (measurable j)).2
    refine ⟨.of_forall fun t => routeEnergy_spatial _ _ _ _ r t,
      scalarInt.mono' (measurable j).norm.integral_prod_right' ?_⟩
    filter_upwards [inside] with t ht
    have normEq (z : ℂ) : ‖E j (t, z)‖ = E j (t, z) := Real.norm_of_nonneg (nonneg j t ht z)
    simp only [normEq, Real.norm_of_nonneg (integral_nonneg (μ := ν j) (nonneg j t ht))]
    rw [← sumAt t ht]
    exact Finset.single_le_sum (f := fun k => ∫ z, E k (t, z) ∂ν k)
      (fun k _ => integral_nonneg (nonneg k t ht)) (Finset.mem_univ j)
  refine ⟨fun t ht => (realization t ht).1, productInt, ?_⟩
  change (∑ j, ∫ tz, E j tz ∂μ.prod (ν j)) = _
  calc
    _ = ∑ j, ∫ t, ∫ z, E j (t, z) ∂ν j ∂μ :=
      Finset.sum_congr rfl fun j _ => integral_prod (E j) (productInt j)
    _ = ∫ t, ∑ j, ∫ z, E j (t, z) ∂ν j ∂μ :=
      (integral_finsetSum Finset.univ fun j _ => (productInt j).integral_prod_left).symm
    _ = ∫ t, scalar t ∂μ := integral_congr_ae (inside.mono fun t ht => sumAt t ht)
    _ = ∫ t in f 0..f 1, scalar t :=
      ((intervalIntegral.integral_of_le order).trans integral_Ioc_eq_integral_Ioo).symm
    _ = _ := action.2

/-- Integrated physical RT₀ price at rational duration. At every open-panel
time the returned fields realize the four instantaneous faces of the same
decoded route. The estimate sums their actual space-time kinetic energies.
Endpoint slice realizations can be checked separately with `rt0_slice`. -/
theorem rt0_action_sum_le_rationalPrice {n : ℕ} (hn : 0 < n) (panels : Fin n → Panel)
    {J : Type*} [Fintype J] (cells : J → Square) (faces : J → Faces) (a b : J → ℝ)
    (admitted : ∀ i, RT0Admitted (panels i) cells faces a b) (T : ℚ) (hT : 0 < T) :
    let r := fun i : Fin n => (panels i).physicalRoute T (total panels) (previous panels i.val)
    let times := fun i : Fin n => Ioo (seam panels T i.val) (seam panels T (i.val + 1))
    let space := fun (i : Fin n) (j : J) => (volume.restrict (times i)).prod (volume.restrict (cells j).cell)
    let energy := fun (i : Fin n) (j : J) => routeEnergy (cells j) (faces j) (a j) (b j) (r i)
    (∀ i, ∀ t ∈ times i, ∀ j, RealizesRouteAt (cells j) (faces j) (a j) (b j) (r i) t) ∧
    (∀ i j, Integrable (energy i j) (space i j)) ∧
    (∑ i, ∑ j, ∫ tz, energy i j tz ∂space i j) ≤ (((∑ i, (panels i).rationalUpper) ^ 2 / T : ℚ) : ℝ) := by
  have scalar := fun i => (admitted i).timing
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  have panel (i : Fin n) := rt0_panel_action (admitted i) hT' (total_pos hn scalar) (previous panels i.val)
  simp only [(panel_seams panels (T : ℝ) _).1, (panel_seams panels (T : ℝ) _).2] at panel
  dsimp only
  refine ⟨fun i => (panel i).1, fun i => (panel i).2.1, ?_⟩
  simp only [fun i => (panel i).2.2, ← price_eq_rational]
  exact parameterAction_sum_le hn panels scalar (rt0Weight_measurable cells faces a b) hT'

namespace Control

private def linearPanel : Panel := ⟨Polynomial.X, 1⟩

private def unitCells (_ : Unit) : Square := TargetGap.unitSquare

private def through (_ : Unit) : Faces := ⟨1, 1, 0, 0⟩

private theorem unit_quadratic : PhaseLift.cellQuadratic (unitCells ()) (through ()) = 1 := by
  norm_num [PhaseLift.cellQuadratic, unitCells, TargetGap.unitSquare, through, Faces.meanSq]

private theorem linear_speed (s : ℝ) : deriv (value linearPanel.route) s = 1 := by
  have hx : value linearPanel.route = id := by funext x; simp [linearPanel, value]
  simp [hx]

/-- A unit throughflow in a permanently dry square has positive cell
quadratic. Totalized division makes its scalar timing check pass. Physical
admission fails, and no nonnegative density can realize those faces at zero mass. -/
theorem dry_throughflow :
    PhaseLift.cellQuadratic (unitCells ()) (through ()) = 1 ∧
    linearPanel.Admitted (rt0Weight unitCells through 0 0) ∧
    ¬ RT0Admitted linearPanel unitCells through 0 0 ∧
      ¬ (∃ ρ u, RealizesCell (unitCells ()) (through ()) 0 ρ u) := by
  refine ⟨unit_quadratic, ?_, ?_, ?_⟩
  · constructor
    · intro s _
      simp [linearPanel, value]
    · intro s _
      simp [Panel.density, rt0Weight]
    · intro s _
      simp [Panel.density, rt0Weight, linearPanel, value]
  · intro h
    have zero := h.vacuum (1 / 2) (by constructor <;> norm_num) () (by simp [routeMass])
    have west := congrArg Faces.west zero
    norm_num [linear_speed, faceSmul, through] at west
  · rintro ⟨ρ, u, realized⟩
    have zero := rt0_faces_eq_zero_of_mass_zero (unitCells ()) realized.integrable realized.nonneg
      realized.total realized.momentum
    have west := congrArg Faces.west zero
    norm_num [through] at west

/-- Giving this same throughflow one unit of mass at both endpoints admits
the constant-speed route, with unit majorant and cell quadratic. -/
theorem wet_throughflow : RT0Admitted linearPanel unitCells through 1 1 := by
  apply rt0Admitted_of_endpoints
  · have weight (r : ℝ) : rt0Weight unitCells through 1 1 r = 1 := by
      simp [rt0Weight, unit_quadratic]
    constructor
    · intro s _
      simp [linearPanel, value]
    · intro s _
      simp [Panel.density, weight, linear_speed]
    · intro s _
      simp only [Panel.density, weight, linear_speed, one_pow, mul_one]
      simp [linearPanel, value]
  · simp
  · simp
  · simp
  · intro s hs
    simpa [linearPanel, value] using hs

end Control

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ChordTiming
