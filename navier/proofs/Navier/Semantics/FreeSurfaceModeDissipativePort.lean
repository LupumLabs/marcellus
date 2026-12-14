import Navier.Semantics.FreeSurfaceModalPortStability

/-! Dissipative port with a time-dependent rate.

The port tube of `FreeSurfaceModePortStability` charges the work of the load at a
constant rate for all times and spends no dissipation. Here the work is bounded
on the cell only, almost everywhere, by a fraction `ε` of the dissipation
`‖v‖ ^ 2` plus a rate `κ t` on the energy. The unspent dissipation
`(1 - ε) ‖v‖ ^ 2` absorbs the form-dual residual at `‖r‖ ^ 2 / (4 (1 - ε))`.
The tube gains `exp (∫ κ)`. -/

namespace Navier.Semantics.FreeSurfaceModeDissipativePort

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeTraction FreeSurfaceModeKineticTrace FreeSurfaceModeKineticStability
open FreeSurfaceModalCandidateStability FreeSurfaceModePortStability FreeSurfaceModalPortStability
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open scoped Topology ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

/-! Scalar comparison with a time-dependent rate. -/

/-- A map Lipschitz on the range keeps absolute continuity. -/
private theorem lipschitz_comp_absolutelyContinuous {f φ : ℝ → ℝ} {a b : ℝ} {S : Set ℝ}
    {L : ℝ≥0} (hf : AbsolutelyContinuousOnInterval f a b) (hφ : LipschitzOnWith L φ S)
    (maps : ∀ t ∈ uIcc a b, f t ∈ S) :
    AbsolutelyContinuousOnInterval (fun t => φ (f t)) a b := by
  unfold AbsolutelyContinuousOnInterval at hf ⊢
  apply squeeze_zero' (Eventually.of_forall (fun _ => Finset.sum_nonneg (fun _ _ => dist_nonneg)))
    ?_ (by simpa using hf.const_mul (L : ℝ))
  rw [eventually_inf_principal]
  filter_upwards with E hE
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact hφ.dist_le_mul _ (maps _ (hE.1 i hi).1) _ (maps _ (hE.1 i hi).2)

/-- The weight `exp (-∫ κ)` of an integrable rate is absolutely continuous. -/
private theorem rateWeight_absolutelyContinuous {κ : ℝ → ℝ} {a b : ℝ}
    (integrable : IntervalIntegrable κ volume a b) :
    AbsolutelyContinuousOnInterval (fun x => Real.exp (-(∫ y in a..x, κ y))) a b := by
  have primitive := integrable.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  obtain ⟨C, bound⟩ := primitive.exists_bound
  have smooth : ContDiff ℝ 1 (fun y : ℝ => Real.exp (-y)) := by fun_prop
  obtain ⟨L, lipschitz⟩ := smooth.contDiffOn.exists_lipschitzOnWith (s := Icc (-C) C)
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  exact lipschitz_comp_absolutelyContinuous (f := fun x => ∫ y in a..x, κ y)
    (φ := fun y => Real.exp (-y)) primitive lipschitz
    (fun t ht => abs_le.mp (by simpa only [Real.norm_eq_abs] using bound t ht))

/-- Time-dependent `scalar_growth_comparison`. The rate is interval integrable and
nonnegative on the cell; the weight `exp (-∫ κ)` reduces it to the comparison
without growth. -/
theorem scalar_rate_comparison {a b A : ℝ} (hab : a ≤ b) {κ : ℝ → ℝ}
    (integrableκ : IntervalIntegrable κ volume a b) (rate : ∀ t ∈ Icc a b, 0 ≤ κ t)
    (N h : ℝ → ℝ) (continuousN : ContinuousOn N (Icc a b))
    (nonnegativeN : ∀ t, 0 ≤ N t) (nonnegativeH : ∀ t, 0 ≤ h t)
    (integrableH : IntervalIntegrable h volume a b) (nonnegativeA : 0 ≤ A)
    (energy : ∀ t ∈ Icc a b,
      (N t) ^ 2 ≤ A + 2 * ∫ x in a..t, (κ x * N x ^ 2 + h x * N x)) :
    N b ≤ Real.exp (∫ x in a..b, κ x) *
      (Real.sqrt A + ∫ x in a..b, Real.exp (-(∫ y in a..x, κ y)) * h x) := by
  let K : ℝ → ℝ := fun x => ∫ y in a..x, κ y
  let w : ℝ → ℝ := fun x => Real.exp (-(K x))
  let F : ℝ → ℝ := fun t => A + 2 * ∫ x in a..t, (κ x * N x ^ 2 + h x * N x)
  have wpos : ∀ x, 0 < w x := fun x => Real.exp_pos _
  have wac : AbsolutelyContinuousOnInterval w a b := rateWeight_absolutelyContinuous integrableκ
  have wcont : ContinuousOn w (uIcc a b) := wac.continuousOn
  have continuousN' : ContinuousOn N (uIcc a b) := by rwa [uIcc_of_le hab]
  have action : IntervalIntegrable (fun x => κ x * N x ^ 2 + h x * N x) volume a b :=
    (integrableκ.mul_continuousOn (continuousN'.pow 2)).add
      (integrableH.mul_continuousOn continuousN')
  have weighted : ∀ t ∈ Icc a b,
      (w t * N t) ^ 2 ≤ A + 2 * ∫ x in a..t, w x * h x * (w x * N x) := by
    intro t ht
    have inside : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]
      exact Icc_subset_Icc le_rfl ht.2
    have fac : AbsolutelyContinuousOnInterval F a t :=
      (((contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => A)).contDiffOn.absolutelyContinuousOnInterval).add
        ((action.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)).const_mul 2)).mono
          inside
    have eac : AbsolutelyContinuousOnInterval (fun x => w x * w x) a t :=
      (wac.fun_mul wac).mono inside
    have parts : ∫ x in a..t, (deriv (fun y => w y * w y) x * F x + w x * w x * deriv F x) =
        w t * w t * F t - w a * w a * F a :=
      eac.integral_deriv_mul_eq_sub fac
    have bound : ∀ᵐ x, x ∈ Icc a t →
        deriv (fun y => w y * w y) x * F x + w x * w x * deriv F x ≤
          2 * (w x * h x * (w x * N x)) := by
      filter_upwards [action.ae_hasDerivAt_integral, integrableκ.ae_hasDerivAt_integral]
        with x derivative primitive hx
      have member : x ∈ uIcc a b := by
        rw [uIcc_of_le hab]
        exact ⟨hx.1, hx.2.trans ht.2⟩
      have derivativeF : HasDerivAt F (2 * (κ x * N x ^ 2 + h x * N x)) x :=
        ((derivative member a (by simp)).const_mul 2).const_add _
      have derivativeW : HasDerivAt w (w x * -κ x) x :=
        (primitive member a (by simp)).neg.exp
      have below : N x ^ 2 ≤ F x := energy x ⟨hx.1, hx.2.trans ht.2⟩
      have nonnegative : 0 ≤ κ x := rate x ⟨hx.1, hx.2.trans ht.2⟩
      have derivativeE : HasDerivAt (fun y => w y * w y) (w x * -κ x * w x + w x * (w x * -κ x)) x :=
        derivativeW.mul derivativeW
      rw [derivativeF.deriv, derivativeE.deriv]
      nlinarith [mul_nonneg (mul_nonneg nonnegative (mul_self_nonneg (w x))) (sub_nonneg.2 below)]
    have left : IntervalIntegrable
        (fun x => deriv (fun y => w y * w y) x * F x + w x * w x * deriv F x) volume a t :=
      (eac.intervalIntegrable_deriv.mul_continuousOn fac.continuousOn).add
        (fac.intervalIntegrable_deriv.continuousOn_mul eac.continuousOn)
    have hSmall : IntervalIntegrable h volume a t := integrableH.mono_set inside
    have wSmall : ContinuousOn w (uIcc a t) := wcont.mono inside
    have right : IntervalIntegrable (fun x => 2 * (w x * h x * (w x * N x))) volume a t :=
      ((hSmall.continuousOn_mul wSmall).mul_continuousOn
        (wSmall.mul (continuousN'.mono inside))).const_mul 2
    have comparison := intervalIntegral.integral_mono_ae_restrict ht.1 left right
      ((ae_restrict_iff' measurableSet_Icc).mpr bound)
    rw [parts, intervalIntegral.integral_const_mul] at comparison
    have startW : w a = 1 := by simp [w, K]
    have startF : F a = A := by simp [F]
    have scaled := mul_le_mul_of_nonneg_left (energy t ht) (mul_self_nonneg (w t))
    rw [startW, startF] at comparison
    change w t * w t * N t ^ 2 ≤ w t * w t * F t at scaled
    calc
      (w t * N t) ^ 2 = w t * w t * N t ^ 2 := by ring
      _ ≤ _ := by linarith
  have wcontIcc : ContinuousOn w (Icc a b) := by rwa [uIcc_of_le hab] at wcont
  have result := FreeSurfaceWeakStability.scalar_mixed_comparison hab (fun x => w x * N x)
    (fun x => w x * h x) (wcontIcc.mul continuousN)
    (fun t => mul_nonneg (wpos t).le (nonnegativeN t))
    (fun t => mul_nonneg (wpos t).le (nonnegativeH t))
    (integrableH.continuousOn_mul wcont) nonnegativeA weighted
  have inverse : Real.exp (K b) * w b = 1 := by
    show Real.exp (K b) * Real.exp (-(K b)) = 1
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    N b = Real.exp (K b) * (w b * N b) := by rw [← mul_assoc, inverse, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left result (Real.exp_pos _).le

/-- The constant-rate comparison is the special case. -/
theorem scalar_growth_of_rate {a b A κ : ℝ} (hab : a ≤ b) (hκ : 0 ≤ κ)
    (N h : ℝ → ℝ) (continuousN : ContinuousOn N (Icc a b))
    (nonnegativeN : ∀ t, 0 ≤ N t) (nonnegativeH : ∀ t, 0 ≤ h t)
    (integrableH : IntervalIntegrable h volume a b) (nonnegativeA : 0 ≤ A)
    (energy : ∀ t ∈ Icc a b,
      (N t) ^ 2 ≤ A + 2 * ∫ x in a..t, (κ * N x ^ 2 + h x * N x)) :
    N b ≤ Real.exp (κ * (b - a)) *
      (Real.sqrt A + ∫ x in a..b, Real.exp (-(κ * (x - a))) * h x) := by
  have result := scalar_rate_comparison hab (κ := fun _ => κ) intervalIntegrable_const
    (fun _ _ => hκ) N h continuousN nonnegativeN nonnegativeH integrableH nonnegativeA energy
  have exponent : ∀ x, (∫ _ in a..x, κ) = κ * (x - a) := fun x => by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  simp only [exponent] at result
  exact result

/-! Dissipative port loads. -/

/-- On the cell, almost everywhere, the work of `g` is at most a fraction `ε` of
the dissipation plus the rate `κ t` on the energy. -/
def DissipativePortBound (p : Point) (k : Frequency) (g : ℝ → StrongDual ℝ (V p k))
    (u : ℝ → W p k) (ε : ℝ) (κ : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ᵐ t ∂timeMeasure a b, g t (formVelocity p k (u t)) ≤
    ε * ‖formVelocity p k (u t)‖ ^ 2 + κ t * ‖stateInclusion p k (u t)‖ ^ 2

/-- The rate charged on the kinetic energy only: the form of the drift shear bound. -/
def DissipativeKineticBound (p : Point) (k : Frequency) (g : ℝ → StrongDual ℝ (V p k))
    (u : ℝ → W p k) (ε : ℝ) (κ : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ᵐ t ∂timeMeasure a b, g t (formVelocity p k (u t)) ≤
    ε * ‖formVelocity p k (u t)‖ ^ 2 + κ t * ‖velocity p k (stateInclusion p k (u t))‖ ^ 2

/-- A kinetic bound is a bound on the energy. -/
theorem dissipative_of_kinetic {p : Point} {k : Frequency} {g : ℝ → StrongDual ℝ (V p k)}
    {u : ℝ → W p k} {ε : ℝ} {κ : ℝ → ℝ} {a b : ℝ}
    (kinetic : DissipativeKineticBound p k g u ε κ a b) (rate : ∀ t ∈ Icc a b, 0 ≤ κ t) :
    DissipativePortBound p k g u ε κ a b := by
  unfold DissipativeKineticBound at kinetic
  unfold DissipativePortBound
  filter_upwards [kinetic, ae_restrict_mem measurableSet_Icc] with t bound member
  have square := pow_le_pow_left₀ (norm_nonneg _) (velocity_norm p k (stateInclusion p k (u t))) 2
  nlinarith [mul_le_mul_of_nonneg_left square (rate t member)]

/-- The landed port bound is the case `ε = 0` with a constant rate. -/
theorem dissipative_of_portBound {p : Point} {k : Frequency} {g : ℝ → StrongDual ℝ (V p k)}
    {u : ℝ → W p k} {κ : ℝ} (port : PortBound p k g u κ) (a b : ℝ) :
    DissipativePortBound p k g u 0 (fun _ => κ) a b :=
  ae_of_all _ fun t => by simpa only [zero_mul, zero_add] using port t

/-- Port shares add. -/
theorem dissipative_budget {p : Point} {k : Frequency} {g₁ g₂ : ℝ → StrongDual ℝ (V p k)}
    {u : ℝ → W p k} {ε₁ ε₂ : ℝ} {κ₁ κ₂ : ℝ → ℝ} {a b : ℝ}
    (first : DissipativePortBound p k g₁ u ε₁ κ₁ a b)
    (second : DissipativePortBound p k g₂ u ε₂ κ₂ a b) :
    DissipativePortBound p k (g₁ + g₂) u (ε₁ + ε₂) (κ₁ + κ₂) a b := by
  unfold DissipativePortBound at first second ⊢
  filter_upwards [first, second] with t one two
  simp only [Pi.add_apply, add_apply]
  linarith

/-- Kinetic port shares add. -/
theorem kinetic_budget {p : Point} {k : Frequency} {g₁ g₂ : ℝ → StrongDual ℝ (V p k)}
    {u : ℝ → W p k} {ε₁ ε₂ : ℝ} {κ₁ κ₂ : ℝ → ℝ} {a b : ℝ}
    (first : DissipativeKineticBound p k g₁ u ε₁ κ₁ a b)
    (second : DissipativeKineticBound p k g₂ u ε₂ κ₂ a b) :
    DissipativeKineticBound p k (g₁ + g₂) u (ε₁ + ε₂) (κ₁ + κ₂) a b := by
  unfold DissipativeKineticBound at first second ⊢
  filter_upwards [first, second] with t one two
  simp only [Pi.add_apply, add_apply]
  linarith

/-- A rate bounded on the cell by a word: the exponent is at most word times duration. -/
theorem rate_integral_le {κ : ℝ → ℝ} {s t k : ℝ} (order : s ≤ t)
    (rate : ∀ x ∈ Icc s t, 0 ≤ κ x) (bound : ∀ x ∈ Icc s t, κ x ≤ k) :
    ∫ x in s..t, κ x ≤ k * (t - s) := by
  have word : 0 ≤ k := (rate s ⟨le_rfl, order⟩).trans (bound s ⟨le_rfl, order⟩)
  by_cases integrable : IntervalIntegrable κ volume s t
  · have comparison := intervalIntegral.integral_mono_on order integrable
      (intervalIntegrable_const (c := k)) bound
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at comparison
  · rw [intervalIntegral.integral_undef integrable]
    exact mul_nonneg word (sub_nonneg.2 order)

/-- The kernel growth check bounds the factor of a time-dependent rate. -/
theorem rate_integral_le_of_checks {κ : ℝ → ℝ} {s t k D g : ℝ} (order : s ≤ t)
    (duration : t - s = D) (rate : ∀ x ∈ Icc s t, 0 ≤ κ x) (bound : ∀ x ∈ Icc s t, κ x ≤ k)
    (range : k * D ≤ 1) (growth : 1 + k * D + (k * D) ^ 2 ≤ g) :
    Real.exp (∫ x in s..t, κ x) ≤ g := by
  have word : 0 ≤ k := (rate s ⟨le_rfl, order⟩).trans (bound s ⟨le_rfl, order⟩)
  have exponent := rate_integral_le order rate bound
  rw [duration] at exponent
  have product : 0 ≤ k * D := mul_nonneg word (duration ▸ sub_nonneg.2 order)
  exact (Real.exp_le_exp.mpr exponent).trans ((exp_le_quadratic product range).trans growth)

/-! Energy tube from a pointwise pairing bound. -/

private theorem unspent_absorb {ε : ℝ} (spare : ε < 1) (ρ v : ℝ) :
    ρ * v - (1 - ε) * v ^ 2 ≤ ρ ^ 2 / (4 * (1 - ε)) := by
  have positive : 0 < 1 - ε := sub_pos.2 spare
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (ρ - 2 * (1 - ε) * v)]

private theorem residual_constant {ε : ℝ} : 2 * (4 * (1 - ε))⁻¹ = 1 / (2 * (1 - ε)) := by
  rw [one_div, mul_inv, mul_inv]
  ring

/-- Tube of a continuous trace whose energy rate `P` is bounded almost everywhere by
`c ρ + κ ‖U‖ ^ 2 + m ‖U‖`. -/
theorem rate_tube {E : Type*} [NormedAddCommGroup E] {a b c : ℝ} (U : ℝ → E)
    (P ρ κ m : ℝ → ℝ) (continuousU : ContinuousOn U (Icc a b))
    (integrableP : Integrable P (timeMeasure a b)) (integrableρ : Integrable ρ (timeMeasure a b))
    (integrableκ : Integrable κ (timeMeasure a b)) (integrableM : Integrable m (timeMeasure a b))
    (nonnegativeρ : ∀ t, 0 ≤ ρ t) (nonnegativeM : ∀ t, 0 ≤ m t)
    (rate : ∀ t ∈ Icc a b, 0 ≤ κ t) (weight : 0 ≤ c)
    (energy : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖U t‖ ^ 2 - ‖U s‖ ^ 2 = 2 * ∫ x in s..t, P x)
    (pairing : ∀ᵐ t ∂timeMeasure a b, P t ≤ c * ρ t + (κ t * ‖U t‖ ^ 2 + m t * ‖U t‖)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖U t‖ ≤ Real.exp (∫ x in s..t, κ x) *
        (Real.sqrt (‖U s‖ ^ 2 + 2 * c * ∫ x in s..t, ρ x) +
          ∫ x in s..t, Real.exp (-(∫ y in s..x, κ y)) * m x) := by
  intro s hs t ht order
  have sub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have mInterval := intervalIntegrable_of_time integrableM hs ht
  have κInterval := intervalIntegrable_of_time integrableκ hs ht
  have ρInterval := intervalIntegrable_of_time integrableρ hs ht
  have nonnegativeR : 0 ≤ ∫ x in s..t, ρ x :=
    intervalIntegral.integral_nonneg_of_forall order nonnegativeρ
  apply scalar_rate_comparison order κInterval (fun x hx => rate x (sub hx)) (fun x => ‖U x‖) m
    (continuousU.norm.mono sub) (fun _ => norm_nonneg _) nonnegativeM mInterval
    (add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) weight) nonnegativeR))
  intro x hx
  have inside : x ∈ Icc a b := sub hx
  have small : Icc s x ⊆ Icc a b := Icc_subset_Icc hs.1 inside.2
  have mSmall := intervalIntegrable_of_time integrableM hs inside
  have κSmall := intervalIntegrable_of_time integrableκ hs inside
  have ρSmall := intervalIntegrable_of_time integrableρ hs inside
  have PSmall := intervalIntegrable_of_time integrableP hs inside
  have continuousNorm : ContinuousOn (fun y => ‖U y‖) (uIcc s x) := by
    rw [uIcc_of_le hx.1]
    exact continuousU.norm.mono small
  have mProduct : IntervalIntegrable (fun y => m y * ‖U y‖) volume s x :=
    mSmall.mul_continuousOn continuousNorm
  have growth : IntervalIntegrable (fun y => κ y * ‖U y‖ ^ 2) volume s x :=
    κSmall.mul_continuousOn (continuousNorm.pow 2)
  have pointwise : P ≤ᵐ[volume.restrict (Icc s x)]
      fun y => c * ρ y + (κ y * ‖U y‖ ^ 2 + m y * ‖U y‖) :=
    ae_restrict_of_ae_restrict_of_subset small pairing
  have comparison := intervalIntegral.integral_mono_ae_restrict hx.1 PSmall
    ((ρSmall.const_mul c).add (growth.add mProduct)) pointwise
  rw [intervalIntegral.integral_add (ρSmall.const_mul c) (growth.add mProduct),
    intervalIntegral.integral_const_mul] at comparison
  have residualPrefix := intervalIntegral.integral_mono_interval (a := s) (b := x) (c := s) (d := t)
    le_rfl hx.1 hx.2 (ae_of_all _ nonnegativeρ) ρInterval
  have scaled := mul_le_mul_of_nonneg_left residualPrefix weight
  have identity := energy s hs x inside
  linarith

/-! The admitted mode equation. -/

/-- Pairing under a dissipative port: the unspent dissipation absorbs the residual. -/
theorem dissipative_pairing_bound (p : Point) (k : Frequency) (u : ℝ → W p k)
    (h : ℝ → H p k) (r g : ℝ → StrongDual ℝ (V p k)) {ε c : ℝ} (spare : ε < 1) (t : ℝ)
    (port : g t (formVelocity p k (u t)) ≤
      ε * ‖formVelocity p k (u t)‖ ^ 2 + c * ‖stateInclusion p k (u t)‖ ^ 2) :
    evolutionRhs p k (portLoad p k h r g) u t (u t) ≤
      ‖r t‖ ^ 2 / (4 * (1 - ε)) + ‖h t‖ * ‖stateInclusion p k (u t)‖ +
        c * ‖stateInclusion p k (u t)‖ ^ 2 := by
  have residual : r t (formVelocity p k (u t)) ≤ ‖r t‖ * ‖formVelocity p k (u t)‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (r t).le_opNorm _)
  have kinetic : inner ℝ (h t) (inclusion p k (formVelocity p k (u t))) ≤
      ‖h t‖ * ‖stateInclusion p k (u t)‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (velocity_norm p k (stateInclusion p k (u t))) (norm_nonneg _)))
  have absorb := unspent_absorb spare ‖r t‖ ‖formVelocity p k (u t)‖
  simp only [evolutionRhs, portLoad, mixedLoad, sub_apply, momentumInsert_apply, add_apply,
    kineticLoad_apply, coupledForm_self]
  linarith

/-- State tube under a dissipative port with a time-dependent rate. -/
theorem dissipative_port_state_bound (p : Point) (k : Frequency) {a b ε : ℝ} (ordered : a < b)
    (spare : ε < 1) {κ : ℝ → ℝ} (integrableκ : Integrable κ (timeMeasure a b))
    (rate : ∀ t ∈ Icc a b, 0 ≤ κ t)
    {u : ℝ → W p k} {h : ℝ → H p k} {r g : ℝ → StrongDual ℝ (V p k)} (U : ℝ → X p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (port : DissipativePortBound p k g u ε κ a b)
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k (portLoad p k h r g) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖U t‖ ≤ Real.exp (∫ x in s..t, κ x) *
        (Real.sqrt (‖U s‖ ^ 2 + (1 / (2 * (1 - ε))) * ∫ x in s..t, ‖r x‖ ^ 2) +
          ∫ x in s..t, Real.exp (-(∫ y in s..x, κ y)) * ‖h x‖) := by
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
  have pairing : ∀ᵐ y ∂timeMeasure a b,
      evolutionRhs p k (portLoad p k h r g) u y (u y) ≤
        (4 * (1 - ε))⁻¹ * ‖r y‖ ^ 2 + (κ y * ‖U y‖ ^ 2 + ‖h y‖ * ‖U y‖) := by
    unfold DissipativePortBound at port
    filter_upwards [aeU, port] with y hy bound
    have estimate := dissipative_pairing_bound p k u h r g spare y bound
    rw [div_eq_inv_mul] at estimate
    rw [hy]
    linarith
  intro s hs t ht order
  have tube := rate_tube U (fun y => evolutionRhs p k (portLoad p k h r g) u y (u y))
    (fun y => ‖r y‖ ^ 2) κ (fun y => ‖h y‖) continuousU actionIntegrable hr.norm.integrable_sq
    integrableκ (hh.norm.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)) (fun _ => sq_nonneg _)
    (fun _ => norm_nonneg _) rate (inv_nonneg.2 (by linarith)) energy pairing s hs t ht order
  rwa [residual_constant] at tube

/-- At `ε = 0` and a constant rate the tube is `port_forcing_state_bound`. -/
theorem dissipative_port_reduces (p : Point) (k : Frequency) {a b κ : ℝ} (ordered : a < b)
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
  intro s hs t ht order
  have constant : Integrable (fun _ : ℝ => κ) (timeMeasure a b) :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ => κ) (Icc a b)).integrableOn_Icc
  have bound := dissipative_port_state_bound p k ordered zero_lt_one constant (fun _ _ => rate) U
    hu hh hr hg (dissipative_of_portBound port a b) weak continuousU aeU s hs t ht order
  have exponent : ∀ x, (∫ _ in s..x, κ) = κ * (x - s) := fun x => by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  simp only [exponent, sub_zero, mul_one] at bound
  exact bound

/-! The coupled derivative with a kinematic discrepancy channel. -/

theorem coupled_dissipative_pairing_bound (p : Point) (k : Frequency) (u : ℝ → W p k)
    (r g : ℝ → StrongDual ℝ (V p k)) (h : ℝ → H p k) (zeta : ℝ → PhaseVector) {ε c : ℝ}
    (spare : ε < 1) (t : ℝ)
    (port : g t (formVelocity p k (u t)) ≤
      ε * ‖formVelocity p k (u t)‖ ^ 2 + c * ‖stateInclusion p k (u t)‖ ^ 2) :
    coupledDerivative p k u (portForcing p k r h g) zeta t (u t) ≤
      ‖r t‖ ^ 2 / (4 * (1 - ε)) +
        (‖physicalKinematicInsert p k (zeta t)‖ + ‖h t‖) * ‖stateInclusion p k (u t)‖ +
          c * ‖stateInclusion p k (u t)‖ ^ 2 := by
  rw [coupledDerivative_pairing]
  have momentum : r t (formVelocity p k (u t)) ≤ ‖r t‖ * ‖formVelocity p k (u t)‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (r t).le_opNorm _)
  have kinetic : inner ℝ (h t) (inclusion p k (formVelocity p k (u t))) ≤
      ‖h t‖ * ‖stateInclusion p k (u t)‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (velocity_norm p k (stateInclusion p k (u t))) (norm_nonneg _)))
  have kinematic : -inner ℝ (physicalKinematicInsert p k (zeta t)) (stateInclusion p k (u t)) ≤
      ‖physicalKinematicInsert p k (zeta t)‖ * ‖stateInclusion p k (u t)‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have absorb := unspent_absorb spare ‖r t‖ ‖formVelocity p k (u t)‖
  simp only [portForcing, add_apply, kineticLoad_apply]
  linarith

/-- Dissipative port stability of the coupled derivative with a time-dependent rate. -/
theorem dissipative_port_weak_stability (p : Point) (k : Frequency) {a b ε : ℝ} (hab : a < b)
    (spare : ε < 1) {κ : ℝ → ℝ} (integrableκ : Integrable κ (timeMeasure a b))
    (rate : ∀ t ∈ Icc a b, 0 ≤ κ t)
    (u : ℝ → W p k) (r g : ℝ → StrongDual ℝ (V p k)) (h : ℝ → H p k) (zeta : ℝ → PhaseVector)
    (hu : MemLp u 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (hh : MemLp h 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (hzeta : MemLp zeta 2 (timeMeasure a b)) (port : DissipativePortBound p k g u ε κ a b)
    (weak : HasWeakTimeDerivative p k a b u
      (coupledDerivative p k u (portForcing p k r h g) zeta)) :
    ∃ U : ℝ → X p k, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        ‖U t‖ ≤ Real.exp (∫ x in s..t, κ x) *
          (Real.sqrt (‖U s‖ ^ 2 + (1 / (2 * (1 - ε))) * ∫ x in s..t, ‖r x‖ ^ 2) +
            ∫ x in s..t, Real.exp (-(∫ y in s..x, κ y)) *
              (‖physicalKinematicInsert p k (zeta x)‖ + ‖h x‖))) ∧
      (∀ Q : ℝ → X p k, ContinuousOn Q (Icc a b) →
        (Q =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) → EqOn Q U (Icc a b)) := by
  have forcing := portForcing_memL2 p k hr hh hg
  have gLp := coupledDerivative_memL2 p k a b u (portForcing p k r h g) zeta hu forcing hzeta
  obtain ⟨U, continuousU, aeU, energy, unique⟩ :=
    FreeSurfaceHilbertWeakEnergy.weak_energy_representative (stateInclusion p k) hab hu gLp weak
  refine ⟨U, continuousU, aeU, ?_, unique⟩
  have actionIntegrable := FreeSurfaceHilbertWeakEnergy.dual_action_integrable (timeMeasure a b) u
    (coupledDerivative p k u (portForcing p k r h g) zeta) hu gLp
  have channelIntegrable : Integrable
      (fun x => ‖physicalKinematicInsert p k (zeta x)‖ + ‖h x‖) (timeMeasure a b) :=
    (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (((physicalKinematicInsert p k).comp_memLp' hzeta).norm)).add
      (hh.norm.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have pairing : ∀ᵐ y ∂timeMeasure a b,
      coupledDerivative p k u (portForcing p k r h g) zeta y (u y) ≤
        (4 * (1 - ε))⁻¹ * ‖r y‖ ^ 2 +
          (κ y * ‖U y‖ ^ 2 + (‖physicalKinematicInsert p k (zeta y)‖ + ‖h y‖) * ‖U y‖) := by
    unfold DissipativePortBound at port
    filter_upwards [aeU, port] with y hy bound
    have estimate := coupled_dissipative_pairing_bound p k u r g h zeta spare y bound
    rw [div_eq_inv_mul] at estimate
    rw [hy]
    linarith
  intro s hs t ht order
  have tube := rate_tube U (fun y => coupledDerivative p k u (portForcing p k r h g) zeta y (u y))
    (fun y => ‖r y‖ ^ 2) κ (fun x => ‖physicalKinematicInsert p k (zeta x)‖ + ‖h x‖)
    continuousU actionIntegrable hr.norm.integrable_sq integrableκ channelIntegrable
    (fun _ => sq_nonneg _) (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) rate
    (inv_nonneg.2 (by linarith)) energy pairing s hs t ht order
  rwa [residual_constant] at tube

end
end Navier.Semantics.FreeSurfaceModeDissipativePort

/-- info: 'Navier.Semantics.FreeSurfaceModeDissipativePort.scalar_rate_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeDissipativePort.scalar_rate_comparison

/-- info: 'Navier.Semantics.FreeSurfaceModeDissipativePort.scalar_growth_of_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeDissipativePort.scalar_growth_of_rate

/-- info: 'Navier.Semantics.FreeSurfaceModeDissipativePort.dissipative_of_kinetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeDissipativePort.dissipative_of_kinetic

/-- info: 'Navier.Semantics.FreeSurfaceModeDissipativePort.dissipative_of_portBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeDissipativePort.dissipative_of_portBound

/-- info: 'Navier.Semantics.FreeSurfaceModeDissipativePort.dissipative_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeDissipativePort.dissipative_budget

/-- info: 'Navier.Semantics.FreeSurfaceModeDissipativePort.kinetic_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeDissipativePort.kinetic_budget

/-- info: 'Navier.Semantics.FreeSurfaceModeDissipativePort.rate_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeDissipativePort.rate_integral_le

/-- info: 'Navier.Semantics.FreeSurfaceModeDissipativePort.rate_integral_le_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeDissipativePort.rate_integral_le_of_checks

/-- info: 'Navier.Semantics.FreeSurfaceModeDissipativePort.rate_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeDissipativePort.rate_tube

/-- info: 'Navier.Semantics.FreeSurfaceModeDissipativePort.dissipative_pairing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeDissipativePort.dissipative_pairing_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeDissipativePort.dissipative_port_state_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeDissipativePort.dissipative_port_state_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeDissipativePort.dissipative_port_reduces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeDissipativePort.dissipative_port_reduces

/-- info: 'Navier.Semantics.FreeSurfaceModeDissipativePort.coupled_dissipative_pairing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeDissipativePort.coupled_dissipative_pairing_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeDissipativePort.dissipative_port_weak_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeDissipativePort.dissipative_port_weak_stability
