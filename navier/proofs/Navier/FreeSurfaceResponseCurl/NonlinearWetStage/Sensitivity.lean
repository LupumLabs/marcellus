import Navier.FreeSurfaceResponseCurl.ProjectedKineticPower.Projection

/-! Perturb the two slot fields of a fixed, orthogonal height-mask defect. -/
namespace Navier.FreeSurfaceResponseCurl.NonlinearWetStage

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open ReciprocalGraph (project surface_eq_sum phaseField phaseField_continuous)
open ProjectedKineticPower

open GraphKinetic (normalizedMean_add normalizedMean_sub normalizedMean_nonneg)
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
private theorem project_sub (p : Parameters) (band : Band ι) {f g : Horizontal → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    project p band (f - g) = project p band f - project p band g := by
  funext m ph
  let test := phaseField p band m ph
  have ht : Continuous test := phaseField_continuous p band m ph
  change normalizedMean p (fun x => (f x - g x) * test x) =
    normalizedMean p (fun x => f x * test x) - normalizedMean p (fun x => g x * test x)
  simp_rw [sub_mul]
  exact normalizedMean_sub p (hf.mul ht) (hg.mul ht)

private theorem omitted_sub (p : Parameters) (band : Band ι) {f g : Horizontal → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    omitted p band (f - g) = omitted p band f - omitted p band g := by
  funext x
  simp only [omitted, projectField, project_sub p band hf hg, Pi.sub_apply, surface_eq_sum,
    sub_mul, Finset.sum_sub_distrib]
  ring

/-- The omitted field is an orthogonal contraction even if it keeps DC. -/
theorem sensitivity_omitted_rms_le (p : Parameters) (band : Band ι) {f : Horizontal → ℝ}
    (hf : Continuous f) : rms p (omitted p band f) ≤ rms p f := by
  have retainedNonnegative : 0 ≤ meanProduct p f (projectField p band f) := by
    rw [projected_pair_eq_phases p band hf]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have gap := projected_pair_gap p band hf hf
  apply Real.sqrt_le_sqrt
  simp only [pow_two]
  change meanProduct p (omitted p band f) (omitted p band f) ≤ meanProduct p f f
  linarith

private theorem product_change (p : Parameters) {f g df dg : Horizontal → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hu : Continuous df) (hv : Continuous dg) :
    |meanProduct p (f + df) (g + dg) - meanProduct p f g| ≤
      rms p df * (rms p g + rms p dg) + rms p f * rms p dg := by
  have expand (x : Horizontal) : (f x + df x) * (g x + dg x) - f x * g x =
    df x * g x + (f x * dg x + df x * dg x) := by ring
  simp only [meanProduct, Pi.add_apply]
  have linear := normalizedMean_sub p
    (f := fun x => (f x + df x) * (g x + dg x)) (g := fun x => f x * g x)
    ((hf.add hu).mul (hg.add hv)) (hf.mul hg)
  rw [← linear]
  simp_rw [expand]
  rw [normalizedMean_add p (f := fun x => df x * g x)
      (g := fun x => f x * dg x + df x * dg x) (hu.mul hg) ((hf.mul hv).add (hu.mul hv)),
    normalizedMean_add p (f := fun x => f x * dg x) (g := fun x => df x * dg x) (hf.mul hv) (hu.mul hv)]
  change |meanProduct p df g + (meanProduct p f dg + meanProduct p df dg)| ≤ _
  calc
    _ ≤ |meanProduct p df g| + (|meanProduct p f dg| + |meanProduct p df dg|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ rms p df * rms p g + (rms p f * rms p dg + rms p df * rms p dg) :=
      add_le_add (abs_meanProduct_le p hu hg) (add_le_add (abs_meanProduct_le p hf hv) (abs_meanProduct_le p hu hv))
    _ = _ := by ring

def sensitivityDefect (p : Parameters) (band : Band ι) (κ q : Horizontal → ℝ) : ℝ :=
  -meanProduct p (omitted p band κ) (omitted p band q)

/-- Same graph and signed mask, with arbitrary outward bounds on the two
omitted perturbation RMS values. Center RMS terms remain the actual omissions. -/
theorem signed_defect_sensitivity (p : Parameters) (band : Band ι)
    {κ₀ κ₁ q₀ q₁ : Horizontal → ℝ}
    (hκ₀ : Continuous κ₀) (hκ₁ : Continuous κ₁) (hq₀ : Continuous q₀) (hq₁ : Continuous q₁)
    (E Q : ℝ) (hE : rms p (omitted p band (κ₁ - κ₀)) ≤ E)
    (hQ : rms p (omitted p band (q₁ - q₀)) ≤ Q) :
    |sensitivityDefect p band κ₁ q₁ - sensitivityDefect p band κ₀ q₀| ≤
      E * (rms p (omitted p band q₀) + Q) + rms p (omitted p band κ₀) * Q := by
  let dk := omitted p band (κ₁ - κ₀)
  let dq := omitted p band (q₁ - q₀)
  have kSplit : omitted p band κ₁ = omitted p band κ₀ + dk := by
    unfold dk
    rw [omitted_sub p band hκ₁ hκ₀, add_sub_cancel]
  have qSplit : omitted p band q₁ = omitted p band q₀ + dq := by
    unfold dq
    rw [omitted_sub p band hq₁ hq₀, add_sub_cancel]
  have ke := omitted_continuous p band (hκ₁.sub hκ₀)
  have qe := omitted_continuous p band (hq₁.sub hq₀)
  have ENonnegative : 0 ≤ E := (Real.sqrt_nonneg _).trans hE
  have abs_change (a b : ℝ) : |-a - -b| = |a - b| := by
    rw [show -a - -b = -(a - b) by ring, abs_neg]
  unfold sensitivityDefect
  rw [kSplit, qSplit, abs_change]
  refine (product_change p (omitted_continuous p band hκ₀) (omitted_continuous p band hq₀) ke qe).trans ?_
  exact add_le_add
    (mul_le_mul hE (add_le_add le_rfl hQ) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ENonnegative)
    (mul_le_mul_of_nonneg_left hQ (Real.sqrt_nonneg _))

omit [Fintype ι] in
/-- The normalized projected mean has mass one. A pointwise cap is also an
RMS cap, including in the constant or identically zero cases. -/
theorem rms_le_pointwise (p : Parameters) {f : Horizontal → ℝ} (hf : Continuous f)
    {M : ℝ} (Mnonneg : 0 ≤ M) (bound : ∀ x, |f x| ≤ M) : rms p f ≤ M := by
  have square : ∀ x, 0 ≤ M ^ 2 - f x ^ 2 := fun x => sub_nonneg.mpr <| by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bound x) 2
  have mean := normalizedMean_nonneg p square
  rw [normalizedMean_sub p continuous_const (hf.pow 2)] at mean
  have constantMean : normalizedMean p (fun _ => M ^ 2) = M ^ 2 := by
    simp [normalizedMean, patchMean_const]
  rw [constantMean] at mean
  have root := Real.sqrt_le_sqrt (sub_nonneg.mp mean)
  simpa only [Real.sqrt_sq Mnonneg, rms] using root

omit [Fintype ι] in
/-- Kinetic-density change is bounded using the actual center and the
allowed perturbation in the physical Cartesian velocity norm. -/
theorem kinetic_density_pointwise_change {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a e : V) {rho : ℝ} (rhoNonnegative : 0 ≤ rho) :
    |rho / 2 * ‖a + e‖ ^ 2 - rho / 2 * ‖a‖ ^ 2| ≤ rho * (‖a‖ + ‖e‖ / 2) * ‖e‖ := by
  rw [norm_add_sq_real]
  have algebra : rho / 2 * (‖a‖ ^ 2 + 2 * inner ℝ a e + ‖e‖ ^ 2) - rho / 2 * ‖a‖ ^ 2 =
    rho * (inner ℝ a e + ‖e‖ ^ 2 / 2) := by ring
  rw [algebra, abs_mul, abs_of_nonneg rhoNonnegative, mul_assoc rho]
  apply mul_le_mul_of_nonneg_left _ rhoNonnegative
  calc
    _ ≤ |inner ℝ a e| + |‖e‖ ^ 2 / 2| := abs_add_le _ _
    _ ≤ ‖a‖ * ‖e‖ + ‖e‖ ^ 2 / 2 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ ‖e‖ ^ 2 / 2)]
      exact add_le_add (abs_real_inner_le_norm a e) le_rfl
    _ = _ := by ring

/-- A common-graph pointwise mass-to-trace bound supplies the energy RMS
change for the signed estimate. -/
theorem omitted_energy_change_cap {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : Parameters) (band : Band ι) {a e : Horizontal → V} (ha : Continuous a) (he : Continuous e)
    {rho S G eps : ℝ} (rhoPos : 0 ≤ rho) (SPos : 0 ≤ S) (GPos : 0 ≤ G) (epsPos : 0 ≤ eps)
    (center : ∀ x, ‖a x‖ ≤ S) (perturbation : ∀ x, ‖e x‖ ≤ G * eps) :
    rms p (omitted p band (fun x => rho / 2 * ‖a x + e x‖ ^ 2 - rho / 2 * ‖a x‖ ^ 2)) ≤
      rho * (S + G * eps / 2) * (G * eps) := by
  let f : Horizontal → ℝ := fun x => rho / 2 * ‖a x + e x‖ ^ 2 - rho / 2 * ‖a x‖ ^ 2
  have hc : Continuous f := (((ha.add he).norm.pow 2).const_mul _).sub ((ha.norm.pow 2).const_mul _)
  refine (sensitivity_omitted_rms_le p band hc).trans (rms_le_pointwise p hc (by positivity) ?_)
  intro x
  refine (kinetic_density_pointwise_change (a x) (e x) rhoPos).trans ?_
  simp only [mul_assoc rho]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (add_le_add (center x) (div_le_div_of_nonneg_right (perturbation x) (by norm_num)))
      (perturbation x) (norm_nonneg _) (by positivity)) rhoPos

omit [Fintype ι] in
theorem rms_sq (p : Parameters) (f : Horizontal → ℝ) : rms p f ^ 2 = meanProduct p f f := by
  unfold rms meanProduct
  rw [Real.sq_sqrt (normalizedMean_nonneg p fun x => sq_nonneg (f x))]
  simp only [pow_two]

omit [Fintype ι] in
theorem rms_add_le (p : Parameters) {f g : Horizontal → ℝ} (hf : Continuous f) (hg : Continuous g) :
    rms p (f + g) ≤ rms p f + rms p g := by
  have changeBound := (le_abs_self _).trans (product_change p hf hf hg hg)
  rw [← rms_sq, ← rms_sq] at changeBound
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).1
  change rms p (f + g) ^ 2 ≤ (rms p f + rms p g) ^ 2
  nlinarith only [changeBound]

/-- Root inflation gives both the signed error and a separate root
Cauchy–Schwarz cap for the compiled classifier. -/
theorem root_power_bounds (p : Parameters) (band : Band ι)
    {k₀ k₁ q₀ q₁ : Horizontal → ℝ} (hk₀ : Continuous k₀) (hk₁ : Continuous k₁)
    (hq₀ : Continuous q₀) (hq₁ : Continuous q₁) {K Q E F : ℝ}
    (ko : rms p (omitted p band k₀) ≤ K) (qo : rms p (omitted p band q₀) ≤ Q)
    (ke : rms p (omitted p band (k₁ - k₀)) ≤ E) (qe : rms p (omitted p band (q₁ - q₀)) ≤ F) :
    |sensitivityDefect p band k₁ q₁ - sensitivityDefect p band k₀ q₀| ≤ E * (Q + F) + K * F ∧
    rms p (omitted p band k₁) * rms p (omitted p band q₁) ≤ (K + E) * (Q + F) := by
  have posE := (Real.sqrt_nonneg _).trans ke
  have posF := (Real.sqrt_nonneg _).trans qe
  constructor
  · exact (signed_defect_sensitivity p band hk₀ hk₁ hq₀ hq₁ E F ke qe).trans
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add qo (le_refl F)) posE)
        (mul_le_mul_of_nonneg_right ko posF))
  have rootK : rms p (omitted p band k₁) ≤ K + E := by
    rw [show omitted p band k₁ = omitted p band k₀ + omitted p band (k₁ - k₀) by
      rw [omitted_sub p band hk₁ hk₀, add_sub_cancel]]
    exact (rms_add_le p (omitted_continuous p band hk₀) (omitted_continuous p band (hk₁.sub hk₀))).trans
      (add_le_add ko ke)
  have rootQ : rms p (omitted p band q₁) ≤ Q + F := by
    rw [show omitted p band q₁ = omitted p band q₀ + omitted p band (q₁ - q₀) by
      rw [omitted_sub p band hq₁ hq₀, add_sub_cancel]]
    exact (rms_add_le p (omitted_continuous p band hq₀) (omitted_continuous p band (hq₁.sub hq₀))).trans
      (add_le_add qo qe)
  exact mul_le_mul rootK rootQ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans rootK)


end
end Navier.FreeSurfaceResponseCurl.NonlinearWetStage
