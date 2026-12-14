import Navier.Semantics.FreeSurfaceModeKineticStability
import Navier.Semantics.FreeSurfaceModeSharpTrace

/-! State-dependent normal load in the admitted mode equation.

A port load is a load whose work on the solution is at most `κ ‖U‖ ^ 2`. The
state tube then gains `exp (κ (t - s))` and keeps its kinetic and form-dual
forcing channels. Wave-coherent air pressure is the instance: a complex height
coefficient (reactive part and slope part) and a surface-velocity coefficient. -/

namespace Navier.Semantics.FreeSurfaceModePortStability

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeTraction FreeSurfaceModeKineticTrace FreeSurfaceModeKineticStability
open FreeSurfaceModeSharpTrace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

noncomputable section

/-! Port rate: the largest eigenvalue of the form `a s t - b t ^ 2` on the unit
circle of `(s, t)`. -/

def portRate (a b : ℝ) : ℝ := (Real.sqrt (a ^ 2 + b ^ 2) - b) / 2

private theorem root_sq (a b : ℝ) : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem abs_le_root (a b : ℝ) : |b| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg a]

theorem portRate_nonneg (a b : ℝ) : 0 ≤ portRate a b := by
  have bound := (le_abs_self b).trans (abs_le_root a b)
  unfold portRate
  linarith

theorem portRate_zero (a : ℝ) : portRate a 0 = |a| / 2 := by
  unfold portRate
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, sub_zero]

/-- The quadratic bound behind every port law. No sign condition is needed. -/
theorem port_quadratic_le (a b s t : ℝ) :
    a * s * t - b * t ^ 2 ≤ portRate a b * (s ^ 2 + t ^ 2) := by
  have square := root_sq a b
  have lower := (neg_abs_le b).trans' (neg_le_neg (abs_le_root a b))
  set r := Real.sqrt (a ^ 2 + b ^ 2) with hr
  have sum : 0 ≤ r + b := by linarith
  unfold portRate
  rw [← hr]
  rcases sum.eq_or_lt with degenerate | positive
  · have rb : r = -b := by linarith
    have zero : a = 0 := by
      have same : r ^ 2 = b ^ 2 := by rw [rb]; ring
      have : a ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    subst zero
    have upper := (le_abs_self b).trans (abs_le_root 0 b)
    rw [← hr] at upper
    nlinarith [sq_nonneg s, sq_nonneg t]
  · have key : 0 ≤ (a * s - (r + b) * t) ^ 2 := sq_nonneg _
    have expand : (r + b) * ((r - b) / 2 * (s ^ 2 + t ^ 2) - (a * s * t - b * t ^ 2)) =
        (a * s - (r + b) * t) ^ 2 / 2 := by
      have : r ^ 2 = a ^ 2 + b ^ 2 := square
      nlinarith
    have nonnegative : 0 ≤ (r + b) * ((r - b) / 2 * (s ^ 2 + t ^ 2) - (a * s * t - b * t ^ 2)) := by
      rw [expand]
      positivity
    have := nonneg_of_mul_nonneg_right nonnegative positive
    linarith

theorem portRate_mono_left {a a' : ℝ} (b : ℝ) (order : |a| ≤ |a'|) :
    portRate a b ≤ portRate a' b := by
  have squares : a ^ 2 ≤ a' ^ 2 := sq_le_sq.mpr order
  have root := Real.sqrt_le_sqrt (add_le_add_left squares (b ^ 2))
  unfold portRate
  linarith

/-- A larger velocity coefficient never raises the rate. -/
theorem portRate_anti_right (a : ℝ) {b b' : ℝ} (order : b ≤ b') :
    portRate a b' ≤ portRate a b := by
  have square := root_sq a b
  have upper := (le_abs_self b).trans (abs_le_root a b)
  set r := Real.sqrt (a ^ 2 + b ^ 2) with hr
  have root : Real.sqrt (a ^ 2 + b' ^ 2) ≤ r + (b' - b) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by nlinarith [Real.sqrt_nonneg (a ^ 2 + b ^ 2)], ?_⟩
    nlinarith
  unfold portRate
  rw [← hr]
  linarith

theorem portRate_le_half (a : ℝ) {b : ℝ} (nonnegative : 0 ≤ b) : portRate a b ≤ |a| / 2 :=
  (portRate_anti_right a nonnegative).trans_eq (portRate_zero a)

/-- What a checking kernel verifies: a polynomial inequality certifies a rate. -/
theorem portRate_le_of_check {a b κ : ℝ} (shifted : 0 ≤ 2 * κ + b)
    (check : a ^ 2 ≤ 4 * κ * (κ + b)) : portRate a b ≤ κ := by
  have root : Real.sqrt (a ^ 2 + b ^ 2) ≤ 2 * κ + b := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨shifted, by nlinarith⟩
  unfold portRate
  linarith

/-- Growth factor check without a transcendental evaluation. -/
theorem exp_le_quadratic {x : ℝ} (nonnegative : 0 ≤ x) (small : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have bound := Real.exp_bound' nonnegative small (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at bound
  norm_num at bound
  nlinarith [sq_nonneg x]

/-- Growth and step inequalities of a checking kernel certify the amplified step. -/
theorem port_step_of_checks {κ k D g S next : ℝ} (rate : 0 ≤ κ) (bound : κ ≤ k)
    (duration : 0 ≤ D) (range : k * D ≤ 1) (growth : 1 + k * D + (k * D) ^ 2 ≤ g)
    (sum : 0 ≤ S) (step : g * S ≤ next) : Real.exp (κ * D) * S ≤ next := by
  have product : 0 ≤ k * D := mul_nonneg (rate.trans bound) duration
  have monotone : Real.exp (κ * D) ≤ Real.exp (k * D) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right bound duration)
  have quadratic := exp_le_quadratic product range
  exact (mul_le_mul_of_nonneg_right (monotone.trans (quadratic.trans growth)) sum).trans step

/-! Exact growth exponent of `z'' + ω ^ 2 z = i g z`. The energy rate
`|g| / (2 ω)` is an upper bound, strict for nonzero feedback. -/

def feedbackExponent (ω g : ℝ) : ℝ :=
  Real.sqrt ((Real.sqrt (ω ^ 4 + g ^ 2) - ω ^ 2) / 2)

private theorem feedback_inner_nonneg (ω g : ℝ) :
    0 ≤ (Real.sqrt (ω ^ 4 + g ^ 2) - ω ^ 2) / 2 := by
  have root : ω ^ 2 ≤ Real.sqrt (ω ^ 4 + g ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg g]
  linarith

/-- The exponent is the real part of a characteristic root. -/
theorem feedbackExponent_characteristic (ω g : ℝ) :
    4 * feedbackExponent ω g ^ 4 + 4 * ω ^ 2 * feedbackExponent ω g ^ 2 = g ^ 2 := by
  have square : feedbackExponent ω g ^ 2 = (Real.sqrt (ω ^ 4 + g ^ 2) - ω ^ 2) / 2 :=
    Real.sq_sqrt (feedback_inner_nonneg ω g)
  have root : Real.sqrt (ω ^ 4 + g ^ 2) ^ 2 = ω ^ 4 + g ^ 2 := Real.sq_sqrt (by positivity)
  have fourth : feedbackExponent ω g ^ 4 = (feedbackExponent ω g ^ 2) ^ 2 := by ring
  rw [fourth, square]
  nlinarith

theorem feedbackExponent_le {ω : ℝ} (positive : 0 < ω) (g : ℝ) :
    feedbackExponent ω g ≤ |g| / (2 * ω) := by
  have characteristic := feedbackExponent_characteristic ω g
  have nonnegative : 0 ≤ feedbackExponent ω g := Real.sqrt_nonneg _
  apply (le_div_iff₀ (by positivity)).mpr
  apply (sq_le_sq₀ (by positivity) (abs_nonneg g)).mp
  rw [sq_abs]
  nlinarith [pow_nonneg nonnegative 4]

theorem feedbackExponent_lt {ω : ℝ} (positive : 0 < ω) {g : ℝ} (nonzero : g ≠ 0) :
    feedbackExponent ω g < |g| / (2 * ω) := by
  have characteristic := feedbackExponent_characteristic ω g
  have strict : 0 < feedbackExponent ω g := by
    apply Real.sqrt_pos.mpr
    have root : ω ^ 2 < Real.sqrt (ω ^ 4 + g ^ 2) := by
      apply Real.lt_sqrt_of_sq_lt
      nlinarith [sq_pos_of_ne_zero nonzero]
    linarith
  apply (lt_div_iff₀ (by positivity)).mpr
  apply (sq_lt_sq₀ (by positivity) (abs_nonneg g)).mp
  rw [sq_abs]
  nlinarith [pow_pos strict 4]

/-! Scalar comparison with a linear growth term. The weight `exp (-κ (x - a))`
reduces it to the comparison without growth. -/

theorem scalar_growth_comparison {a b A κ : ℝ} (hab : a ≤ b) (hκ : 0 ≤ κ)
    (N h : ℝ → ℝ) (continuousN : ContinuousOn N (Icc a b))
    (nonnegativeN : ∀ t, 0 ≤ N t) (nonnegativeH : ∀ t, 0 ≤ h t)
    (integrableH : IntervalIntegrable h volume a b) (nonnegativeA : 0 ≤ A)
    (energy : ∀ t ∈ Icc a b,
      (N t) ^ 2 ≤ A + 2 * ∫ x in a..t, (κ * N x ^ 2 + h x * N x)) :
    N b ≤ Real.exp (κ * (b - a)) *
      (Real.sqrt A + ∫ x in a..b, Real.exp (-(κ * (x - a))) * h x) := by
  let w : ℝ → ℝ := fun x => Real.exp (-(κ * (x - a)))
  let E : ℝ → ℝ := fun x => Real.exp (-(2 * κ) * (x - a))
  let F : ℝ → ℝ := fun t => A + 2 * ∫ x in a..t, (κ * N x ^ 2 + h x * N x)
  have wpos : ∀ x, 0 < w x := fun x => Real.exp_pos _
  have wcont : Continuous w := by
    dsimp only [w]
    fun_prop
  have square : ∀ x, E x = w x * w x := by
    intro x
    dsimp only [E, w]
    rw [← Real.exp_add]
    ring_nf
  have continuousN' : ContinuousOn N (uIcc a b) := by rwa [uIcc_of_le hab]
  have action : IntervalIntegrable (fun x => κ * N x ^ 2 + h x * N x) volume a b :=
    (continuousOn_const.mul (continuousN'.pow 2)).intervalIntegrable.add
      (integrableH.mul_continuousOn continuousN')
  have smoothE : ContDiff ℝ 1 E := by
    dsimp only [E]
    fun_prop
  have derivE : ∀ x, deriv E x = -(2 * κ) * E x := by
    intro x
    have inner : HasDerivAt (fun y : ℝ => -(2 * κ) * (y - a)) (-(2 * κ)) x := by
      simpa using ((hasDerivAt_id' x).sub_const a).const_mul (-(2 * κ))
    have outer := inner.exp
    rw [outer.deriv]
    ring
  have weighted : ∀ t ∈ Icc a b,
      (w t * N t) ^ 2 ≤ A + 2 * ∫ x in a..t, w x * h x * (w x * N x) := by
    intro t ht
    have inside : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]
      exact Icc_subset_Icc le_rfl ht.2
    have fac : AbsolutelyContinuousOnInterval F a t :=
      (((contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => A)).contDiffOn.absolutelyContinuousOnInterval).add
        ((action.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)).const_mul 2)).mono inside
    have eac : AbsolutelyContinuousOnInterval E a t := smoothE.contDiffOn.absolutelyContinuousOnInterval
    have parts := eac.integral_deriv_mul_eq_sub fac
    have bound : ∀ᵐ x, x ∈ Icc a t →
        deriv E x * F x + E x * deriv F x ≤ 2 * (w x * h x * (w x * N x)) := by
      filter_upwards [action.ae_hasDerivAt_integral] with x derivative hx
      have member : x ∈ uIcc a b := by
        rw [uIcc_of_le hab]
        exact ⟨hx.1, hx.2.trans ht.2⟩
      have derivativeF : HasDerivAt F (2 * (κ * N x ^ 2 + h x * N x)) x :=
        ((derivative member a (by simp)).const_mul 2).const_add _
      have below : N x ^ 2 ≤ F x := energy x ⟨hx.1, hx.2.trans ht.2⟩
      have weight : 0 ≤ E x := (Real.exp_pos _).le
      rw [derivativeF.deriv, derivE, show 2 * (w x * h x * (w x * N x)) =
        E x * (2 * (h x * N x)) by rw [square]; ring]
      nlinarith [mul_nonneg (mul_nonneg hκ weight) (sub_nonneg.2 below)]
    have left : IntervalIntegrable (fun x => deriv E x * F x + E x * deriv F x) volume a t :=
      (eac.intervalIntegrable_deriv.mul_continuousOn fac.continuousOn).add
        (fac.intervalIntegrable_deriv.continuousOn_mul eac.continuousOn)
    have hSmall : IntervalIntegrable h volume a t := integrableH.mono_set inside
    have right : IntervalIntegrable (fun x => 2 * (w x * h x * (w x * N x))) volume a t :=
      ((hSmall.continuousOn_mul wcont.continuousOn).mul_continuousOn
        (wcont.continuousOn.mul (continuousN'.mono inside))).const_mul 2
    have comparison := intervalIntegral.integral_mono_ae_restrict ht.1 left right
      ((ae_restrict_iff' measurableSet_Icc).mpr bound)
    rw [parts, intervalIntegral.integral_const_mul] at comparison
    have startE : E a = 1 := by simp [E]
    have startF : F a = A := by simp [F]
    have below := energy t ht
    have scaled := mul_le_mul_of_nonneg_left below (Real.exp_pos (-(2 * κ) * (t - a))).le
    have identity : (w t * N t) ^ 2 = E t * N t ^ 2 := by rw [square]; ring
    rw [startE, startF] at comparison
    rw [identity]
    change E t * N t ^ 2 ≤ E t * F t at scaled
    linarith
  have result := FreeSurfaceWeakStability.scalar_mixed_comparison hab (fun x => w x * N x)
    (fun x => w x * h x) (wcont.continuousOn.mul continuousN)
    (fun t => mul_nonneg (wpos t).le (nonnegativeN t))
    (fun t => mul_nonneg (wpos t).le (nonnegativeH t))
    (integrableH.continuousOn_mul wcont.continuousOn) nonnegativeA weighted
  have inverse : Real.exp (κ * (b - a)) * w b = 1 := by
    dsimp only [w]
    rw [← Real.exp_add]
    simp
  calc
    N b = Real.exp (κ * (b - a)) * (w b * N b) := by rw [← mul_assoc, inverse, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left result (Real.exp_pos _).le

/-! Port loads in the admitted mode equation. -/

/-- The work of `g` on the solution is at most `κ ‖U‖ ^ 2`. -/
def PortBound (p : Point) (k : Frequency) (g : ℝ → StrongDual ℝ (V p k)) (u : ℝ → W p k)
    (κ : ℝ) : Prop :=
  ∀ t, g t (formVelocity p k (u t)) ≤ κ * ‖stateInclusion p k (u t)‖ ^ 2

def portLoad (p : Point) (k : Frequency) (h : ℝ → H p k) (r g : ℝ → StrongDual ℝ (V p k))
    (t : ℝ) : StrongDual ℝ (V p k) :=
  mixedLoad p k h r t + g t

theorem portLoad_memL2 (p : Point) (k : Frequency) {a b : ℝ}
    {h : ℝ → H p k} {r g : ℝ → StrongDual ℝ (V p k)}
    (hh : MemLp h 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (hg : MemLp g 2 (timeMeasure a b)) :
    MemLp (portLoad p k h r g) 2 (timeMeasure a b) :=
  (mixedLoad_memL2 p k hh hr).add hg

theorem port_pairing_bound (p : Point) (k : Frequency) (u : ℝ → W p k)
    (h : ℝ → H p k) (r g : ℝ → StrongDual ℝ (V p k)) {κ : ℝ} (port : PortBound p k g u κ)
    (t : ℝ) :
    evolutionRhs p k (portLoad p k h r g) u t (u t) ≤
      ‖r t‖ ^ 2 / 4 + ‖h t‖ * ‖stateInclusion p k (u t)‖ +
        κ * ‖stateInclusion p k (u t)‖ ^ 2 := by
  have base := mixed_pairing_bound p k u h r t
  have split : evolutionRhs p k (portLoad p k h r g) u t (u t) =
      evolutionRhs p k (mixedLoad p k h r) u t (u t) + g t (formVelocity p k (u t)) := by
    simp only [evolutionRhs, portLoad, sub_apply, momentumInsert_apply, add_apply]
    ring
  rw [split]
  exact add_le_add base (port t)

/-- State tube under a port load: growth `exp (κ (t - s))` on the form-dual
and kinetic channels of the unforced tube. -/
theorem port_forcing_state_bound (p : Point) (k : Frequency) {a b κ : ℝ} (ordered : a < b)
    (rate : 0 ≤ κ) {u : ℝ → W p k} {h : ℝ → H p k} {r g : ℝ → StrongDual ℝ (V p k)}
    (U : ℝ → X p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (port : PortBound p k g u κ)
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k (portLoad p k h r g) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖U t‖ ≤ Real.exp (κ * (t - s)) *
        (Real.sqrt (‖U s‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) +
          ∫ x in s..t, Real.exp (-(κ * (x - s))) * ‖h x‖) := by
  have hf := portLoad_memL2 p k hh hr hg
  have hrhs := FreeSurfaceModeWeakSolution.evolutionRhs_memL2 p k hf hu
  obtain ⟨Q, _, _, energyQ, unique⟩ :=
    FreeSurfaceModeWeakEnergy.weak_energy_representative p k ordered hu hrhs weak
  have same := unique U continuousU aeU
  have energy : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖U t‖ ^ 2 - ‖U s‖ ^ 2 =
        2 * ∫ x in s..t, evolutionRhs p k (portLoad p k h r g) u x (u x) := by
    intro s hs t ht
    simpa only [same hs, same ht] using energyQ s hs t ht
  have actionIntegrable := FreeSurfaceHilbertWeakEnergy.dual_action_integrable
    (timeMeasure a b) u (evolutionRhs p k (portLoad p k h r g) u) hu hrhs
  have rIntegrable := hr.norm.integrable_sq
  have hIntegrable := hh.norm.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  intro s hs t ht order
  have hInterval := intervalIntegrable_of_time hIntegrable hs ht
  have rInterval := intervalIntegrable_of_time rIntegrable hs ht
  have nonnegativeR : 0 ≤ ∫ x in s..t, ‖r x‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall order (fun _ => sq_nonneg _)
  apply scalar_growth_comparison order rate (fun x => ‖U x‖)
    (fun x => ‖h x‖) (continuousU.norm.mono (Icc_subset_Icc hs.1 ht.2))
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hInterval
    (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) nonnegativeR))
  intro x hx
  have inside : x ∈ Icc a b := (Icc_subset_Icc hs.1 ht.2) hx
  have hSmall := intervalIntegrable_of_time hIntegrable hs inside
  have rSmall := intervalIntegrable_of_time rIntegrable hs inside
  have actionSmall := intervalIntegrable_of_time actionIntegrable hs inside
  have continuousNorm : ContinuousOn (fun y => ‖U y‖) (uIcc s x) := by
    rw [uIcc_of_le hx.1]
    exact continuousU.norm.mono (Icc_subset_Icc hs.1 inside.2)
  have hProduct := hSmall.mul_continuousOn continuousNorm
  have growth : IntervalIntegrable (fun y => κ * ‖U y‖ ^ 2) volume s x :=
    (continuousOn_const.mul (continuousNorm.pow 2)).intervalIntegrable
  have agree : U =ᵐ[volume.restrict (Icc s x)] fun y => stateInclusion p k (u y) :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs.1 inside.2) aeU
  have pointwise : (fun y => evolutionRhs p k (portLoad p k h r g) u y (u y))
      ≤ᵐ[volume.restrict (Icc s x)]
      fun y => ‖r y‖ ^ 2 / 4 + (κ * ‖U y‖ ^ 2 + ‖h y‖ * ‖U y‖) := by
    filter_upwards [agree] with y hy
    rw [hy]
    have bound := port_pairing_bound p k u h r g port y
    linarith
  have comparison := intervalIntegral.integral_mono_ae_restrict hx.1 actionSmall
    ((rSmall.div_const 4).add (growth.add hProduct)) pointwise
  rw [intervalIntegral.integral_add (rSmall.div_const 4) (growth.add hProduct),
    intervalIntegral.integral_div] at comparison
  have residualPrefix := intervalIntegral.integral_mono_interval (a := s) (b := x) (c := s) (d := t)
    le_rfl hx.1 hx.2 (ae_of_all _ (fun _ => sq_nonneg _)) rInterval
  have identity := energy s hs x inside
  nlinarith

/-! Wave-coherent air pressure. The normal load is
`-(Hc η + G J η) - β v` with `η` the physical height, `J` the phase turn and
`v` the surface normal velocity. `G` does the mean wave work, `Hc` is reactive,
`β` separates propagation directions. No sign is assumed on any coefficient. -/

theorem phaseTurn_orthogonal (a : PhaseVector) : inner ℝ a (phaseTurn a) = 0 := by
  simp [phaseTurn_apply, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem height_response_norm (Hc G : ℝ) (a : PhaseVector) :
    ‖Hc • a + G • phaseTurn a‖ = Real.sqrt (Hc ^ 2 + G ^ 2) * ‖a‖ := by
  have square : ‖Hc • a + G • phaseTurn a‖ ^ 2 = (Hc ^ 2 + G ^ 2) * ‖a‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, phaseTurn_norm, inner_smul_left, inner_smul_right,
      phaseTurn_orthogonal]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, conj_trivial]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (Hc • a + G • phaseTurn a)), square,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg a)]

def windNormal (p : Point) (k : Frequency) (Hc G β : ℝ) : W p k →L[ℝ] PhaseVector :=
  -(Hc • (physicalHeight p k).comp (stateInclusion p k) +
      G • phaseTurn.comp ((physicalHeight p k).comp (stateInclusion p k))) -
    β • (normalVelocityTrace p k).comp (formVelocity p k)

def windLoad (p : Point) (k : Frequency) (Hc G β : ℝ) : W p k →L[ℝ] StrongDual ℝ (V p k) :=
  (normalLoad p k).comp (windNormal p k Hc G β)

/-- Rate of the wind port for a kinetic trace constant `C`. -/
def windRate (p : Point) (k : Frequency) (C Hc G β : ℝ) : ℝ :=
  portRate (Real.sqrt (Hc ^ 2 + G ^ 2) * Real.sqrt C / heightScale p k) (β * C)

theorem windRate_nonneg (p : Point) (k : Frequency) (C Hc G β : ℝ) :
    0 ≤ windRate p k C Hc G β := portRate_nonneg _ _

/-- Pure slope law: `|G| / (2 M ω)` with `M = 1 / C` and `M ω ^ 2` the restoring weight. -/
theorem windRate_slope (p : Point) (k : Frequency) (C G : ℝ) :
    windRate p k C 0 G 0 = |G| * Real.sqrt C / (2 * heightScale p k) := by
  have scale := heightScale_pos p k
  unfold windRate
  rw [zero_mul, portRate_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs,
    abs_div, abs_mul, abs_abs, abs_of_nonneg (Real.sqrt_nonneg C), abs_of_pos scale]
  field_simp

/-- Coefficient intervals: the rate at the largest height response and the
smallest velocity coefficient bounds every member. -/
theorem windRate_mono (p : Point) (k : Frequency) {C Hc G β Hc' G' β' : ℝ}
    (nonnegative : 0 ≤ C) (response : Hc ^ 2 + G ^ 2 ≤ Hc' ^ 2 + G' ^ 2) (velocity : β' ≤ β) :
    windRate p k C Hc G β ≤ windRate p k C Hc' G' β' := by
  have scale := heightScale_pos p k
  unfold windRate
  refine (portRate_anti_right _ (mul_le_mul_of_nonneg_right velocity nonnegative)).trans
    (portRate_mono_left _ ?_)
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt response) (Real.sqrt_nonneg C)) scale.le

/-- The rate inequality of a checking kernel certifies the wind rate: `Z` bounds
the height response. Only the shifted sign `0 ≤ 2 κ + β C` is needed. -/
theorem windRate_le_of_shifted_check (p : Point) (k : Frequency) {C Hc G β Z κ : ℝ}
    (positive : 0 < C) (response : Hc ^ 2 + G ^ 2 ≤ Z ^ 2) (shifted : 0 ≤ 2 * κ + β * C)
    (check : Z ^ 2 * C ≤ 4 * κ * (κ + β * C) * restoringWeight p k) :
    windRate p k C Hc G β ≤ κ := by
  have weight := restoringWeight_pos p k
  unfold windRate
  apply portRate_le_of_check shifted
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt positive.le, heightScale_sq,
    div_le_iff₀ weight]
  nlinarith [mul_le_mul_of_nonneg_right response positive.le]

/-- The rate inequality of a checking kernel certifies the wind rate: `Z` bounds
the height response, `β` is a nonnegative velocity coefficient. -/
theorem windRate_le_of_check (p : Point) (k : Frequency) {C Hc G β Z κ : ℝ} (positive : 0 < C)
    (response : Hc ^ 2 + G ^ 2 ≤ Z ^ 2) (rate : 0 ≤ κ) (velocity : 0 ≤ β)
    (check : Z ^ 2 * C ≤ 4 * κ * (κ + β * C) * restoringWeight p k) :
    windRate p k C Hc G β ≤ κ :=
  windRate_le_of_shifted_check p k positive response
    (add_nonneg (by linarith) (mul_nonneg velocity positive.le)) check

theorem wind_work_le (p : Point) (k : Frequency) {C : ℝ} (positive : 0 < C)
    (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C * ‖v‖ ^ 2)
    (Hc G β : ℝ) (w : W p k) :
    windLoad p k Hc G β w (formVelocity p k w) ≤
      windRate p k C Hc G β * ‖stateInclusion p k w‖ ^ 2 := by
  have scale := heightScale_pos p k
  have rootC := Real.sqrt_pos.2 positive
  have rootSq := Real.sq_sqrt positive.le
  set x := stateInclusion p k w with hx
  set z := heightEnergy p k x with hz
  set τ := normalVelocityTrace p k (formVelocity p k w) with hτ
  set η := physicalHeight p k x with hη
  have traceBound : ‖τ‖ ^ 2 ≤ C * ‖velocity p k x‖ ^ 2 := by
    rw [hτ, normalVelocityTrace_inclusion, hx, stateInclusion_velocity]
    exact trace _
  have heightNorm : ‖η‖ = ‖z‖ / heightScale p k := by
    rw [hη, physicalHeight, smul_apply, norm_smul, norm_inv,
      Real.norm_of_nonneg scale.le, ← hz]
    field_simp
  have work : windLoad p k Hc G β w (formVelocity p k w) =
      -inner ℝ (Hc • η + G • phaseTurn η) τ - β * ‖τ‖ ^ 2 := by
    simp only [windLoad, windNormal, ContinuousLinearMap.comp_apply, normalLoad_apply,
      sub_apply, neg_apply, add_apply,
      smul_apply, inner_sub_left, inner_neg_left, inner_smul_left,
      real_inner_self_eq_norm_sq, conj_trivial, ← hx, ← hη, ← hτ]
  have cauchy : -inner ℝ (Hc • η + G • phaseTurn η) τ ≤
      Real.sqrt (Hc ^ 2 + G ^ 2) * ‖η‖ * ‖τ‖ := by
    have bound := abs_real_inner_le_norm (Hc • η + G • phaseTurn η) τ
    rw [height_response_norm] at bound
    exact (neg_le_abs _).trans bound
  set y := ‖τ‖ / Real.sqrt C with hy
  have ySq : y ^ 2 ≤ ‖velocity p k x‖ ^ 2 := by
    rw [hy, div_pow, rootSq]
    exact (div_le_iff₀ positive).mpr (by linarith)
  have recover : ‖τ‖ = y * Real.sqrt C := by
    rw [hy]
    field_simp
  have quadratic := port_quadratic_le
    (Real.sqrt (Hc ^ 2 + G ^ 2) * Real.sqrt C / heightScale p k) (β * C) ‖z‖ y
  have rewrite : Real.sqrt (Hc ^ 2 + G ^ 2) * ‖η‖ * ‖τ‖ - β * ‖τ‖ ^ 2 =
      Real.sqrt (Hc ^ 2 + G ^ 2) * Real.sqrt C / heightScale p k * ‖z‖ * y - β * C * y ^ 2 := by
    rw [heightNorm, recover, mul_pow, rootSq]
    field_simp
  have total := state_norm_sq p k x
  have rateNonneg := windRate_nonneg p k C Hc G β
  unfold windRate at rateNonneg ⊢
  rw [work]
  nlinarith [mul_le_mul_of_nonneg_left ySq rateNonneg]

theorem windLoad_portBound (p : Point) (k : Frequency) {C : ℝ} (positive : 0 < C)
    (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C * ‖v‖ ^ 2)
    (Hc G β : ℝ) (u : ℝ → W p k) :
    PortBound p k (fun t => windLoad p k Hc G β (u t)) u (windRate p k C Hc G β) :=
  fun t => wind_work_le p k positive trace Hc G β (u t)

/-- Wind-coupled state tube for any admitted kinetic trace constant. -/
theorem wind_state_bound (p : Point) (k : Frequency) {a b C : ℝ} (ordered : a < b)
    (positive : 0 < C) (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C * ‖v‖ ^ 2)
    (Hc G β : ℝ)
    {u : ℝ → W p k} {h : ℝ → H p k} {r : ℝ → StrongDual ℝ (V p k)} (U : ℝ → X p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (portLoad p k h r (fun t => windLoad p k Hc G β (u t))) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖U t‖ ≤ Real.exp (windRate p k C Hc G β * (t - s)) *
        (Real.sqrt (‖U s‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) +
          ∫ x in s..t, Real.exp (-(windRate p k C Hc G β * (x - s))) * ‖h x‖) :=
  port_forcing_state_bound p k ordered (windRate_nonneg p k C Hc G β) U hu hh hr
    (show MemLp (fun t => windLoad p k Hc G β (u t)) 2 (timeMeasure a b) from
      (windLoad p k Hc G β).comp_memLp' hu)
    (windLoad_portBound p k positive trace Hc G β u) weak continuousU aeU

/-- The deep-water trace constant `q / ρ` is always admitted. -/
theorem wind_state_bound_deep (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    (Hc G β : ℝ)
    {u : ℝ → W p k} {h : ℝ → H p k} {r : ℝ → StrongDual ℝ (V p k)} (U : ℝ → X p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (portLoad p k h r (fun t => windLoad p k Hc G β (u t))) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖U t‖ ≤ Real.exp (windRate p k (waveNumber k / p.1.density) Hc G β * (t - s)) *
        (Real.sqrt (‖U s‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) +
          ∫ x in s..t,
            Real.exp (-(windRate p k (waveNumber k / p.1.density) Hc G β * (x - s))) * ‖h x‖) :=
  wind_state_bound p k ordered (div_pos (waveNumber_pos k) p.2.density)
    (normalTrace_norm_sq_le p k) Hc G β U hu hh hr weak continuousU aeU

/-- Inviscid modal mass `ρ / (q tanh (q h))`. -/
def modalMass (p : Point) (k : Frequency) : ℝ := (sharpTraceConstant p k)⁻¹

/-- Inviscid modal frequency, `M ω ^ 2 = R`. -/
def modalFrequency (p : Point) (k : Frequency) : ℝ :=
  Real.sqrt (restoringWeight p k * sharpTraceConstant p k)

theorem modalFrequency_sq (p : Point) (k : Frequency) :
    modalMass p k * modalFrequency p k ^ 2 = restoringWeight p k := by
  have positive := sharpTraceConstant_pos p k
  have weight := restoringWeight_pos p k
  rw [modalFrequency, Real.sq_sqrt (mul_nonneg weight.le positive.le), modalMass]
  field_simp

/-- Finite-depth slope law: the rate is `|G| / (2 M ω)`. -/
theorem windRate_slope_modal (p : Point) (k : Frequency) (G : ℝ) :
    windRate p k (sharpTraceConstant p k) 0 G 0 =
      |G| / (2 * modalMass p k * modalFrequency p k) := by
  have positive := sharpTraceConstant_pos p k
  have weight := restoringWeight_pos p k
  have rootC := Real.sqrt_pos.2 positive
  have rootR := Real.sqrt_pos.2 weight
  have squareC := Real.sq_sqrt positive.le
  rw [windRate_slope, modalFrequency, modalMass, heightScale,
    Real.sqrt_mul weight.le]
  field_simp
  rw [squareC]

/-- Wind-coupled state tube at the sharp finite-depth trace constant. -/
theorem wind_state_bound_depth (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    (Hc G β : ℝ)
    {u : ℝ → W p k} {h : ℝ → H p k} {r : ℝ → StrongDual ℝ (V p k)} (U : ℝ → X p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (portLoad p k h r (fun t => windLoad p k Hc G β (u t))) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖U t‖ ≤ Real.exp (windRate p k (sharpTraceConstant p k) Hc G β * (t - s)) *
        (Real.sqrt (‖U s‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) +
          ∫ x in s..t,
            Real.exp (-(windRate p k (sharpTraceConstant p k) Hc G β * (x - s))) * ‖h x‖) :=
  wind_state_bound p k ordered (sharpTraceConstant_pos p k)
    (normalTrace_sharp_norm_sq_le p k) Hc G β U hu hh hr weak continuousU aeU

/-- A normal-load defect enters the kinetic channel at the trace constant. -/
theorem normalKineticInsert_norm_le (p : Point) (k : Frequency) {C : ℝ} (positive : 0 < C)
    (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C * ‖v‖ ^ 2) (n : PhaseVector) :
    ‖normalKineticInsert p k n‖ ≤ Real.sqrt C * ‖n‖ := by
  set h := normalKineticInsert p k n with hh
  have pairing : inner ℝ h h = inner ℝ n (normalTrace p k h) :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  have traceNorm : ‖normalTrace p k h‖ ≤ Real.sqrt C * ‖h‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt positive.le]
    exact trace h
  have cauchy := (le_abs_self _).trans (abs_real_inner_le_norm n (normalTrace p k h))
  rw [real_inner_self_eq_norm_sq] at pairing
  by_cases zero : ‖h‖ = 0
  · rw [zero]
    positivity
  · have strict : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero)
    have product : ‖h‖ * ‖h‖ ≤ Real.sqrt C * ‖n‖ * ‖h‖ := by
      nlinarith [mul_le_mul_of_nonneg_left traceNorm (norm_nonneg n)]
    exact le_of_mul_le_mul_right product strict

end
end Navier.Semantics.FreeSurfaceModePortStability
