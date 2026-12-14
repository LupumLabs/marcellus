import Navier.FreeSurfaceResponseCurl.WetVolume.Forms

/-! A zero-mean corrugation can couple two transverse cosine waves and
can change their combined kinetic energy in either direction. -/

namespace Navier.FreeSurfaceResponseCurl.WetVolume

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Stretching (cartesianGradient)
open Transport (SlabVelocity)
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private def cosine (p : Parameters) (x : Horizontal) : ℝ := Real.cos (p.fundamental * x 0)

def corrugation (p : Parameters) (x : Horizontal) : ℝ := p.physical.1.depth * (cosine p x / 4)

/-- A transverse shear with linear vertical profile and zero bed velocity. -/
def transverse (p : Parameters) (f : ℝ → ℝ) : SlabVelocity :=
  fun z x => ![0, depthCoordinate p z * f (p.fundamental * x 0), 0]

theorem transverse_bed (p : Parameters) (f : ℝ → ℝ) (x : Horizontal) :
    transverse p f (-p.physical.1.depth) x = 0 := by
  funext i
  fin_cases i <;> simp [transverse, depthCoordinate, Matrix.cons_val_two]

theorem transverse_solenoidal (p : Parameters) (f : ℝ → ℝ) (z : ℝ) (x : Horizontal) :
    (∑ i : Fin 3, cartesianGradient (transverse p f) z x i i) = 0 := by
  rw [Fin.sum_univ_three]
  change deriv (fun t : ℝ => transverse p f z (x + t • Pi.single (0 : Fin 2) 1) 0) 0 +
      deriv (fun t : ℝ => transverse p f z (x + t • Pi.single (1 : Fin 2) 1) 1) 0 +
      deriv (fun t : ℝ => transverse p f t x 2) z = 0
  simp [transverse, Matrix.cons_val_two]

theorem corrugation_wet (p : Parameters) (x : Horizontal) :
    -p.physical.1.depth < corrugation p x := by
  have h : (-1 : ℝ) < cosine p x / 4 := by
    have bound : -1 ≤ cosine p x := Real.neg_one_le_cos _
    linarith
  simpa [corrugation] using (mul_lt_mul_of_pos_left h p.physical.2.depth)

private theorem corrugation_chart (p : Parameters) (x : Horizontal) :
    depthCoordinate p (corrugation p x) = 1 + cosine p x / 4 := by
  unfold depthCoordinate corrugation
  field_simp [p.physical.2.depth.ne']
  ring

private def cosineMoment (p : Parameters) (n : ℕ) : ℝ := normalizedMean p (fun x => cosine p x ^ n)

private theorem cosineMoment_integral (p : Parameters) (n : ℕ) :
    cosineMoment p n = period⁻¹ * ∫ t in (0 : ℝ)..period, Real.cos t ^ n := by
  unfold cosineMoment cosine normalizedMean patchMean
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, ← mul_assoc,
    mul_inv_cancel₀ p.fundamental_pos.ne', one_mul, intervalIntegral.integral_const, sub_zero,
    inv_mul_cancel₀ period_pos.ne']

private theorem cosineMoment_step (p : Parameters) (n : ℕ) :
    cosineMoment p (n + 2) = (n + 1 : ℝ) / (n + 2) * cosineMoment p n := by
  rw [cosineMoment_integral, cosineMoment_integral, integral_cos_pow]
  simp [period, Real.sin_two_mul]
  ring

private theorem cosineMoments (p : Parameters) : cosineMoment p 0 = 1 ∧ cosineMoment p 1 = 0 ∧
    cosineMoment p 2 = 1/2 ∧ cosineMoment p 3 = 0 ∧ cosineMoment p 4 = 3/8 ∧ cosineMoment p 5 = 0 ∧
    cosineMoment p 6 = 5/16 ∧ cosineMoment p 7 = 0 := by
  have h0 : cosineMoment p 0 = 1 := by simp [cosineMoment_integral, intervalIntegral.integral_const, period_pos.ne']
  have h1 : cosineMoment p 1 = 0 := by simp [cosineMoment_integral, period, Real.sin_two_mul]
  have h2 := cosineMoment_step p 0
  norm_num [h0] at h2
  have h3 := cosineMoment_step p 1
  norm_num [h1] at h3
  have h4 := cosineMoment_step p 2
  norm_num [h2] at h4
  have h5 := cosineMoment_step p 3
  norm_num [h3] at h5
  have h6 := cosineMoment_step p 4
  norm_num [h4] at h6
  have h7 := cosineMoment_step p 5
  norm_num [h5] at h7
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

theorem corrugation_zero_mean (p : Parameters) : normalizedMean p (corrugation p) = 0 := by
  change normalizedMean p (fun x => p.physical.1.depth * (cosine p x / 4)) = 0
  have factor (x : Horizontal) : p.physical.1.depth * (cosine p x / 4) =
    (p.physical.1.depth / 4) * cosine p x := by ring
  simp_rw [factor, GraphKinetic.normalizedMean_const_mul,
    show normalizedMean p (cosine p) = cosineMoment p 1 by simp [cosineMoment], (cosineMoments p).2.1,
    mul_zero]

private theorem mean_cosine_polynomial (p : Parameters) {n : ℕ} (a : Fin n → ℝ) :
    normalizedMean p (fun x => ∑ i, a i * cosine p x ^ i.val) = ∑ i, a i * cosineMoment p i.val := by
  rw [ReciprocalGraph.mean_sum p (fun i x => a i * cosine p x ^ i.val)
    (fun i => by unfold cosine; fun_prop)]
  simp_rw [GraphKinetic.normalizedMean_const_mul, cosineMoment]

private theorem depthSq_integral (p : Parameters) (top : ℝ) :
    (∫ z in -p.physical.1.depth..top, depthCoordinate p z ^ 2) =
      p.physical.1.depth / 3 * depthCoordinate p top ^ 3 := by
  simp only [depthCoordinate, div_pow, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_comp_add_right (f := fun y : ℝ => y ^ (2 : ℕ)), neg_add_cancel, integral_pow]
  norm_num
  field_simp [p.physical.2.depth.ne']

private theorem massPair_transverse (p : Parameters) (eta : Horizontal → ℝ) (f g : ℝ → ℝ) :
    massPair p eta (transverse p f) (transverse p g) =
      (p.physical.1.density * p.physical.1.depth / 3) * normalizedMean p (fun x =>
        depthCoordinate p (eta x) ^ 3 * f (p.fundamental * x 0) * g (p.fundamental * x 0)) := by
  rw [← GraphKinetic.normalizedMean_const_mul]
  unfold massPair GraphKinetic.columnMean
  congr 1
  funext x
  unfold GraphKinetic.columnIntegral
  simp only [transverse, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add, add_zero]
  calc
    _ = ∫ z in -p.physical.1.depth..eta x,
        (p.physical.1.density * f (p.fundamental * x 0) * g (p.fundamental * x 0)) * depthCoordinate p z ^ 2 := by
      congr 1
      funext z
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul, depthSq_integral]; ring

private theorem massChange (p : Parameters) (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    massPair p (corrugation p) (transverse p f) (transverse p g) -
        massPair p 0 (transverse p f) (transverse p g) =
      (p.physical.1.density * p.physical.1.depth / 3) * normalizedMean p (fun x =>
        ((1 + cosine p x / 4)^3 - 1) * f (p.fundamental * x 0) * g (p.fundamental * x 0)) := by
  have flatChart (x : Horizontal) : depthCoordinate p ((0 : Horizontal → ℝ) x) = 1 := by
    simp [depthCoordinate, p.physical.2.depth.ne']
  simp only [massPair_transverse, corrugation_chart, flatChart, one_pow, one_mul]
  rw [← mul_sub, ← GraphKinetic.normalizedMean_sub p
    (by unfold cosine; fun_prop) (by fun_prop)]
  congr 2
  funext x
  ring

def secondCosine (t : ℝ) : ℝ := Real.cos (2 * t)

/-- Two Fourier-orthogonal solid-bed shears acquire a nonzero wet cross
entry on the same zero-mean corrugation. -/
theorem transverse_cross_mass (p : Parameters) :
    let u := transverse p Real.cos
    let v := transverse p secondCosine
    massPair p 0 u v = 0 ∧
      massPair p (corrugation p) u v = 49 * p.physical.1.density * p.physical.1.depth / 768 := by
  dsimp only
  rcases cosineMoments p with ⟨_, h1, h2, h3, h4, h5, h6, _⟩
  have second (x : Horizontal) : secondCosine (p.fundamental * x 0) = 2 * cosine p x ^ 2 - 1 :=
    Real.cos_two_mul _
  have flat : massPair p 0 (transverse p Real.cos) (transverse p secondCosine) = 0 := by
    rw [massPair_transverse]
    have test (x : Horizontal) : depthCoordinate p ((0 : Horizontal → ℝ) x) ^ 3 *
        Real.cos (p.fundamental * x 0) * secondCosine (p.fundamental * x 0) =
        (2 * cosine p x ^ 3 - cosine p x) := by
      simp [second, depthCoordinate, p.physical.2.depth.ne', cosine]
      ring
    simp_rw [test]
    rw [GraphKinetic.normalizedMean_sub p (by unfold cosine; fun_prop) (by unfold cosine; fun_prop),
      GraphKinetic.normalizedMean_const_mul,
      show normalizedMean p (fun x => cosine p x ^ 3) = cosineMoment p 3 from rfl,
      show normalizedMean p (cosine p) = cosineMoment p 1 by simp [cosineMoment], h3, h1]
    ring
  have mean : normalizedMean p (fun x => ((1 + cosine p x / 4) ^ 3 - 1) *
      Real.cos (p.fundamental * x 0) * secondCosine (p.fundamental * x 0)) = 49 / 256 := by
    let a : Fin 7 → ℝ := ![0, 0, -3/4, -3/16, 95/64, 3/8, 1/32]
    have terms (x : Horizontal) : ((1 + cosine p x / 4) ^ 3 - 1) *
        Real.cos (p.fundamental * x 0) * secondCosine (p.fundamental * x 0) = ∑ i, a i * cosine p x ^ i.val := by
      rw [second, ← cosine]
      norm_num [a, Fin.sum_univ_succ]
      ring
    simp_rw [terms]
    rw [mean_cosine_polynomial]
    norm_num [a, Fin.sum_univ_succ, h2, h3, h4, h5, h6]
  refine ⟨flat, ?_⟩
  have changeMass := massChange p Real.cos secondCosine Real.continuous_cos (by unfold secondCosine; fun_prop)
  rw [flat, sub_zero, mean] at changeMass
  rw [changeMass]
  ring

/-- The same graph raises the kinetic energy of the sum and lowers that of
the opposite signed combination of the same two no-slip shears. -/
theorem transverse_kinetic_change (p : Parameters) (t : ℝ) :
    let u := transverse p (fun x => Real.cos x + t * secondCosine x)
    (massPair p (corrugation p) u u - massPair p 0 u u) / 2 =
      p.physical.1.density * p.physical.1.depth * (9 + 49 * t + 6 * t ^ 2) / 768 := by
  dsimp only
  rcases cosineMoments p with ⟨_, h1, h2, h3, h4, h5, h6, h7⟩
  have second (x : Horizontal) : secondCosine (p.fundamental * x 0) = 2 * cosine p x ^ 2 - 1 :=
    Real.cos_two_mul _
  let f : ℝ → ℝ := fun x => Real.cos x + t * secondCosine x
  have hf : Continuous f := by unfold f secondCosine; fun_prop
  change (massPair p (corrugation p) (transverse p f) (transverse p f) -
    massPair p 0 (transverse p f) (transverse p f)) / 2 = _
  rw [massChange p f f hf hf]
  have mean : normalizedMean p (fun x => ((1 + cosine p x / 4) ^ 3 - 1) *
      f (p.fundamental * x 0) * f (p.fundamental * x 0)) = (9 + 49 * t + 6 * t ^ 2) / 128 := by
    let a : Fin 8 → ℝ := ![0, 3/4*t^2, -3/2*t+3/16*t^2, 3/4-3/8*t-191/64*t^2,
      3/16+95/32*t-3/4*t^2, 1/64+3/4*t+47/16*t^2, 3/4*t^2+1/16*t, 1/16*t^2]
    have terms (x : Horizontal) : ((1 + cosine p x / 4) ^ 3 - 1) *
        f (p.fundamental * x 0) * f (p.fundamental * x 0) = ∑ i, a i * cosine p x ^ i.val := by
      simp only [f, second, cosine]
      norm_num [a, Fin.sum_univ_succ]
      ring
    simp_rw [terms]
    rw [mean_cosine_polynomial]
    norm_num [a, Fin.sum_univ_succ, h1, h2, h3, h4, h5, h6, h7]
    ring
  rw [mean]
  ring

/-- The two signed combinations give strict opposite changes on one graph. -/
theorem transverse_kinetic_opposite_signs (p : Parameters) :
    let changeEnergy (t : ℝ) :=
      let u := transverse p (fun x => Real.cos x + t * secondCosine x)
      (massPair p (corrugation p) u u - massPair p 0 u u) / 2
    0 < changeEnergy 1 ∧ changeEnergy (-1) < 0 := by
  dsimp only
  rw [transverse_kinetic_change p 1, transverse_kinetic_change p (-1)]
  have scale := mul_pos p.physical.2.density p.physical.2.depth
  constructor <;> norm_num <;> nlinarith only [scale]

end
end Navier.FreeSurfaceResponseCurl.WetVolume
