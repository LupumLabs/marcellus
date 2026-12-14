import Max.Hypotheses.Electrostatics.KernelJetsControl
import Max.Hypotheses.Electrostatics.KernelLayerLinear
import Max.Hypotheses.Electrostatics.KernelLegendrePoisson
import Max.Hypotheses.Electrostatics.KernelLatitudeCrossingMoments
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # A nonnegative harmonic on the equatorial belt

Projecting against functions of height gives a zonal harmonic. The Legendre
equation, tested against a quartic with two double roots inside the belt,
forces that projection to vanish in all degrees at least six.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Polynomial MeasureTheory Set Latitude.Circle.Legendre
open scoped RealInnerProductSpace

private def weight : ℝ[X] := (4 - 41 * X^2)^2

private def wronskian (p : ℝ[X]) := p * flux weight - flux p * weight

private theorem wronskian_boundary (p : ℝ[X]) {t : ℝ} (ht : t^2 = 4/41) :
    (wronskian p).eval t = 0 := by
  norm_num [wronskian, weight, flux, derivative_pow, derivative_mul, ht]

private theorem wronskian_deriv {m : ℕ} {p : ℝ[X]} (eig : Eigen m p) (t : ℝ) :
    (derivative (wronskian p)).eval t = p.eval t *
      (16 + 8364*t^2 + 36982*t^4 + (m*((m:ℝ)+1)-42)*(4-41*t^2)^2) := by
  have eq : derivative (flux p) = -(m : ℝ[X]) * (m+1) * p := eig
  rw [wronskian, map_sub, derivative_mul, derivative_mul, eq]
  norm_num [weight, flux, derivative_pow, derivative_mul]
  ring

private theorem eigen_zero {m : ℕ} {p : ℝ[X]} (hm : 6 ≤ m) (eig : Eigen m p)
    (nonneg : ∀ t : ℝ, t^2 < 1/10 → 0 ≤ p.eval t) : p = 0 := by
  let a := Real.sqrt (4/41)
  have ha : 0 < a := by unfold a; positivity
  have sq : a^2 = 4/41 := Real.sq_sqrt (by norm_num)
  have small (t : ℝ) (ht : t ∈ Icc (-a) a) : t^2 < 1/10 := by
    nlinarith [ht.1, ht.2]
  have pos (t : ℝ) :
      0 < 16 + 8364*t^2 + 36982*t^4 + (m*((m:ℝ)+1)-42)*(4-41*t^2)^2 := by
    have lo : 6 ≤ (m : ℝ) := by exact_mod_cast hm
    have h : 0 ≤ m*((m:ℝ)+1)-42 := by nlinarith
    positivity
  apply eq_of_infinite_eval_eq
  refine (Icc_infinite (neg_lt_self ha)).mono ?_
  intro x hx
  change p.eval x = eval x 0
  rw [eval_zero]
  by_contra ne
  have hp : 0 < ∫ t in -a..a, (derivative (wronskian p)).eval t := by
    refine intervalIntegral.integral_pos (neg_lt_self ha)
      (derivative (wronskian p)).continuousOn ?_ ⟨x, hx, ?_⟩
    · intro t ht
      rw [wronskian_deriv eig]
      exact mul_nonneg (nonneg t (small _ (Ioc_subset_Icc_self ht))) (pos t).le
    · rw [wronskian_deriv eig]
      exact mul_pos ((nonneg _ (small _ hx)).lt_of_ne (Ne.symm ne)) (pos x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (wronskian p).eval t) (fun t _ => (wronskian p).hasDerivAt t)
    ((derivative (wronskian p)).continuous.intervalIntegrable _ _),
    wronskian_boundary p sq, wronskian_boundary p (by rw [neg_sq, sq]), sub_self] at hp
  exact lt_irrefl _ hp

private def pole : UnitNode Ambient := ⟨EuclideanSpace.single 2 1, by simp⟩

private theorem pole_apply (x : Ambient) : ⟪pole.val,x⟫ = x 2 := by
  simp [pole, EuclideanSpace.inner_single_left]

private theorem dimension : Module.finrank ℝ Ambient = 3 := by simp [Ambient]

private abbrev Sphere := Metric.sphere (0 : Ambient) 1

private abbrev area : Measure Sphere := (volume : Measure Ambient).toSphere

private def heightMoment (g : Ambient → ℝ) (hg : Continuous g) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x, g x.val * p.eval (x.val 2) ∂area
  map_add' p q := by
    have h (p : ℝ[X]) : Integrable (fun x => g x.val * p.eval (x.val 2)) area :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
    simp only [eval_add, mul_add, integral_add (h p) (h q)]
  map_smul' c p := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c, integral_const_mul]

private theorem heightMoment_zero {g : Ambient → ℝ} (hg : Continuous g) {p : ℝ[X]}
    (orth : Band.pair g (fun x => p.eval (x 2)) = 0) : heightMoment g hg p = 0 := by
  haveI : NeZero area := ⟨Measure.toSphere_ne_zero _⟩
  rw [Band.pair, average_eq, smul_eq_mul] at orth
  exact (mul_eq_zero.mp orth).resolve_left (inv_ne_zero (measureReal_univ_pos (μ := area)).ne')

/-- Subtracting the projection onto the monic height layer kills every
polynomial height moment, including those above the given degree. -/
private theorem projection {i : ℕ} {g : Ambient → ℝ} (hg : Band.Layer i g) :
    ∃ p : ℝ[X], Eigen (i+1) p ∧
      ∃ hc : Continuous (fun x : Ambient => g x - p.eval (x 2)),
        heightMoment _ hc = 0 := by
  choose basis spec using Latitude.exists_monic_layer dimension pole
  have layer (n : ℕ) : Band.Layer n (fun x : Ambient => (basis n).eval (x 2)) := by
    simpa only [pole_apply] using (spec n).2.2.1
  let v := fun x : Ambient => (basis i).eval (x 2)
  have hv : Band.Layer i v := layer i
  have norm : Band.pair v v ≠ 0 := by
    intro zero
    have vanish := square_detects hv.1 (by simpa only [Band.pair, sq] using zero)
    have poly : basis i = 0 := by
      apply eq_of_infinite_eval_eq
      refine (Icc_infinite (by norm_num : (-1:ℝ) < 1)).mono ?_
      intro t ht
      obtain ⟨z, hz, rfl⟩ := Latitude.Circle.exists_height dimension pole ht
      rw [mem_setOf_eq, pole_apply, eval_zero]
      exact vanish ⟨z,hz⟩
    have lead := (spec i).2.1
    simp [poly] at lead
  let c := Band.pair g v / Band.pair v v
  let p := c • basis i
  let h := fun x : Ambient => g x - p.eval (x 2)
  have eq : h = g + (-c) • v := by
    funext x
    simp [h, p, v, sub_eq_add_neg]
  have hh : Band.Layer i h := eq.symm ▸ hg.add (hv.smul (-c))
  have hc := continuous_of_mem hh.1
  refine ⟨p, eigen_of_layer dimension pole i p ?_, hc, ?_⟩
  · simpa only [p, eval_smul, Pi.smul_def] using ((spec i).2.2.1.smul c)
  apply LinearMap.ext
  intro q
  refine Latitude.monic_ext basis (fun n => ⟨(spec n).1, (spec n).2.1⟩)
    (N := q.natDegree) ?_ ?_ q le_rfl
  · apply heightMoment_zero hc
    simp only [eval_one]
    exact hh.2 _ (const_mem 1)
  · intro n _
    apply heightMoment_zero hc
    rcases lt_trichotomy n i with lt | rfl | lt
    · exact hh.2 _ (mono lt (layer n).1)
    · change Band.pair h v = 0
      rw [eq]
      change Band.pairing (restrict hg.1 + (-c) • restrict hv.1) (restrict hv.1) = 0
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      change Band.pair g v + -c * Band.pair v v = 0
      rw [neg_mul, div_mul_cancel₀ _ norm, add_neg_cancel]
    · rw [Band.pair_comm]
      exact (layer n).2 _ (mono lt hh.1)

/-- A continuous nonnegative product with a test in the height variable
vanishes if all polynomial tests vanish. -/
private theorem test_zero {g : Ambient → ℝ} (hg : Continuous g)
    (orth : heightMoment g hg = 0) {w : ℝ → ℝ} (hw : Continuous w)
    (nonneg : ∀ x : UnitNode Ambient, 0 ≤ g x.val * w (x.val 2)) (u : UnitNode Ambient) :
    g u.val * w (u.val 2) = 0 := by
  let F := fun x : Sphere => g x.val * w (x.val 2)
  let a := fun x : Sphere => |g x.val|
  have hF : Continuous F := by unfold F; fun_prop
  have ha : Continuous a := by unfold a; fun_prop
  have intF : Integrable F area := hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have inta : Integrable a area := ha.integrable_of_hasCompactSupport (.of_compactSpace _)
  let x : Sphere := ⟨u.val, by simpa [Metric.mem_sphere] using u.property⟩
  by_contra ne
  have pos := integral_pos_of_integrable_nonneg_nonzero hF intF
    (fun y => nonneg ⟨y.val, by simp⟩) (show F x ≠ 0 from ne)
  have mass : 0 ≤ ∫ y, a y ∂area := integral_nonneg fun _ => abs_nonneg _
  let ε := (∫ y, F y ∂area) / ((∫ y, a y ∂area) + 1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨q, near⟩ := exists_polynomial_near_of_continuousOn (-1) 1 w hw.continuousOn ε he
  let Q := fun y : Sphere => g y.val * q.eval (y.val 2)
  have intQ : Integrable Q area :=
    Continuous.integrable_of_hasCompactSupport (by unfold Q; fun_prop) (.of_compactSpace _)
  have bound : (∫ y, F y - Q y ∂area) ≤ ∫ y, a y * ε ∂area := by
    refine integral_mono (intF.sub intQ) (inta.mul_const ε) ?_
    intro y
    have ht : y.val 2 ∈ Icc (-1:ℝ) 1 := by
      rw [← pole_apply]
      exact abs_le.mp ((abs_real_inner_le_norm _ _).trans (by simp [pole.property]))
    change g y.val * w (y.val 2) - g y.val * q.eval (y.val 2) ≤ |g y.val| * ε
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (near _ ht).le (abs_nonneg _)
  have zero : (∫ y, Q y ∂area) = 0 := LinearMap.congr_fun orth q
  rw [integral_sub intF intQ, zero, sub_zero, integral_mul_const] at bound
  have eq : ((∫ y, a y ∂area) + 1) * ε = ∫ y, F y ∂area :=
    mul_div_cancel₀ _ (by positivity)
  linarith

private theorem belt_test {g : Ambient → ℝ} (hg : Continuous g)
    (orth : heightMoment g hg = 0) {w : ℝ → ℝ} (hw : Continuous w)
    (nonneg : ∀ x : UnitNode Ambient, x.val 2 ^ 2 < 1/10 → 0 ≤ g x.val * w (x.val 2))
    (u : UnitNode Ambient) (hu : u.val 2 ^ 2 < 1/10) : g u.val * w (u.val 2) = 0 := by
  let b := fun t : ℝ => max 0 (1/10 - t^2)
  have h (x : UnitNode Ambient) : 0 ≤ g x.val * (w (x.val 2) * b (x.val 2)) := by
    rw [← mul_assoc]
    by_cases hx : x.val 2 ^ 2 < 1/10
    · exact mul_nonneg (nonneg x hx) (le_max_left _ _)
    · simp only [b, max_eq_left (sub_nonpos.mpr (le_of_not_gt hx)), mul_zero, le_refl]
  have hz := test_zero hg orth (hw.mul (show Continuous b by unfold b; fun_prop)) h u
  rw [Pi.mul_apply, ← mul_assoc] at hz
  exact (mul_eq_zero.mp hz).resolve_right
    (ne_of_gt (lt_max_of_lt_right (sub_pos.mpr hu)))

/-- The leading sign on the belt forces every layer of degree at least six
to vanish throughout its interior. -/
theorem zero_on_open_belt {i : ℕ} {g : Ambient → ℝ} (hi : 5 ≤ i) (hg : Band.Layer i g)
    (nonneg : ∀ u : UnitNode Ambient, u.val 2 ^ 2 ≤ 1/10 → 0 ≤ g u.val)
    (u : UnitNode Ambient) (hu : u.val 2 ^ 2 < 1/10) : g u.val = 0 := by
  obtain ⟨p, eig, hc, orth⟩ := projection hg
  have zero : p = 0 := by
    apply eigen_zero (by omega) eig
    intro t ht
    let w := fun s => max 0 (-p.eval s)
    have sign (x : UnitNode Ambient) (hx : x.val 2 ^ 2 < 1/10) :
        0 ≤ (g x.val - p.eval (x.val 2)) * w (x.val 2) := by
      by_cases neg : p.eval (x.val 2) < 0
      · exact mul_nonneg (sub_nonneg.mpr (neg.le.trans (nonneg x hx.le))) (le_max_left _ _)
      · simp [w, max_eq_left (neg_nonpos.mpr (le_of_not_gt neg))]
    obtain ⟨z, hz, h⟩ := Latitude.Circle.exists_height dimension pole
      (show t ∈ Icc (-1:ℝ) 1 from ⟨by nlinarith, by nlinarith⟩)
    rw [pole_apply] at h
    subst t
    by_contra! neg
    have pos := sub_pos.mpr (neg.trans_le (nonneg ⟨z,hz⟩ ht.le))
    exact (mul_pos pos (lt_max_of_lt_right (neg_pos.mpr neg))).ne'
      (belt_test hc orth (show Continuous w by unfold w; fun_prop) sign ⟨z,hz⟩ ht)
  have hz := belt_test hc orth (w := fun _ => 1) continuous_const (by
    intro x hx
    simpa [zero] using nonneg x hx.le) u hu
  simpa [zero] using hz

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
