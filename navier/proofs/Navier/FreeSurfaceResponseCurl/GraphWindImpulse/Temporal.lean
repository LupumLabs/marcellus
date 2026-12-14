import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Trajectory
import Navier.FreeSurfaceResponseCurl.GraphMechanical.SpectrumMean

/-! The time coefficients are finite signed-wave spectra. Evaluation preserves
the spatial products, including generated waves and the constant term. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open GraphFlux (ExactSpectrum)
open GraphFlux.ExactSpectrum (band rational value value_rational value_band phases realRadical)
open GraphKinetic (constantCoefficient constantCoefficient_mean)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

noncomputable section

abbrev TimeSpectrum := Polynomial ExactSpectrum

def atTime (θ : ℚ) : TimeSpectrum →+* ExactSpectrum := evalRingHom (rational θ)

def timeValue (p : Parameters) (θ : ℝ) (x : Horizontal) : TimeSpectrum →+* ℂ :=
  eval₂RingHom (value (p.fundamental • x)) (θ : ℂ)

@[simp] theorem timeValue_C (p : Parameters) (θ : ℝ) (x : Horizontal) (f : ExactSpectrum) :
    timeValue p θ x (C f) = value (p.fundamental • x) f :=
  Polynomial.eval₂_C _ _

theorem value_atTime (p : Parameters) (θ : ℚ) (x : Horizontal) (f : TimeSpectrum) :
    value (p.fundamental • x) (atTime θ f) = timeValue p (θ : ℝ) x f := by
  change value _ (f.eval₂ (RingHom.id _) (rational θ)) = _
  rw [Polynomial.hom_eval₂, RingHom.comp_id, value_rational]
  rfl

def timeBand {n : ℕ} (a : Fin n → Fin 3 → Fin 2 → ℚ) : TimeSpectrum :=
  ∑ j, monomial j.val (band (a j))

theorem timeBand_degree {n d : ℕ} (a : Fin n → Fin 3 → Fin 2 → ℚ)
    (covered : ∀ j : Fin n, d < j.val → ∀ m ph, a j m ph = 0) :
    (timeBand a).natDegree ≤ d := by
  unfold timeBand
  apply natDegree_sum_le_of_forall_le
  intro j _
  by_cases inside : j.val ≤ d
  · exact (natDegree_monomial_le _).trans inside
  · have hz : band (a j) = 0 := by
      unfold band
      apply Finset.sum_eq_zero
      intro m _
      rw [show a j m = 0 from funext fun ph => covered j (by omega) m ph]
      simp [GraphFlux.ExactSpectrum.pair,
        show (⟨⟨0, 0⟩, ⟨0, 0⟩⟩ : GraphFlux.GaussianRadical) = 0 from rfl]
      exact add_zero 0
    simp [hz]

theorem timeValue_timeBand {n : ℕ} (p : Parameters) (a : Fin n → Fin 3 → Fin 2 → ℚ)
    (θ : ℝ) (x : Horizontal) :
    timeValue p θ x (timeBand a) =
      (physicalHeight p (fun m => WithLp.toLp 2 (fun ph => Trajectory.powerValue θ (fun j => a j m ph))) x : ℂ) := by
  simp only [timeBand, map_sum, timeValue, coe_eval₂RingHom, eval₂_monomial, value_band,
    physicalHeight, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  apply congrArg Complex.ofReal
  simp only [bandHeight, phases, height_apply, Trajectory.powerValue, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

def meanPolynomial (f : TimeSpectrum) : Polynomial ℝ :=
  f.sum fun j a => monomial j (realRadical (constantCoefficient a))

theorem meanPolynomial_degree (f : TimeSpectrum) : (meanPolynomial f).natDegree ≤ f.natDegree := by
  unfold meanPolynomial Polynomial.sum
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp j hj)

private theorem mean_sum (p : Parameters) (s : Finset ℕ) (f : ℕ → Horizontal → ℝ)
    (hf : ∀ j, Continuous (f j)) :
    normalizedMean p (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, normalizedMean p (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normalizedMean, patchMean_const]
  | insert j s absent ih =>
    simp only [Finset.sum_insert absent]
    rw [GraphKinetic.normalizedMean_add p (hf j) (continuous_finsetSum _ fun i _ => hf i), ih]

theorem meanPolynomial_eval (p : Parameters) (θ : ℝ) (f : TimeSpectrum) :
    (meanPolynomial f).eval θ = normalizedMean p (fun x => (timeValue p θ x f).re) := by
  let coeff (j : ℕ) (x : Horizontal) : ℝ := (value (p.fundamental • x) (f.coeff j)).re
  have expansion (x : Horizontal) : (timeValue p θ x f).re = ∑ j ∈ f.support, θ ^ j * coeff j x := by
    change (f.eval₂ _ (θ : ℂ)).re = _
    simp only [Polynomial.eval₂_eq_sum, Polynomial.sum, Complex.re_sum, ← Complex.ofReal_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, coeff]
    exact mul_comm _ _
  simp only [expansion, meanPolynomial, Polynomial.sum, eval_finsetSum, eval_monomial]
  rw [mean_sum p _ _]
  · apply Finset.sum_congr rfl
    intro j _
    rw [GraphKinetic.normalizedMean_const_mul p (θ ^ j), ← constantCoefficient_mean p _ _ (fun _ => rfl)]
    exact mul_comm _ _
  · intro j
    exact ((GraphFlux.Spectrum.denote_continuous (GraphFlux.ExactSpectrum.lift (f.coeff j))).comp
      (continuous_id.const_smul p.fundamental)).const_mul _

theorem meanPolynomial_physical (p : Parameters) (θ : ℝ) (f : TimeSpectrum) (g : Horizontal → ℝ)
    (contact : ∀ x, timeValue p θ x f = (g x : ℂ)) :
    (meanPolynomial f).eval θ = normalizedMean p g := by
  rw [meanPolynomial_eval]
  congr 1
  exact funext fun x => (congrArg Complex.re (contact x))

theorem meanPolynomial_node (p : Parameters) (θ : ℚ) (f : TimeSpectrum) :
    (meanPolynomial f).eval (θ : ℝ) = realRadical (constantCoefficient (atTime θ f)) := by
  rw [meanPolynomial_eval]
  symm
  exact constantCoefficient_mean p _ _ (fun x => congrArg Complex.re (value_atTime p θ x f))

theorem natDegree_eval₂_C_le (f r : TimeSpectrum) :
    (f.eval₂ C r).natDegree ≤ f.natDegree * r.natDegree := by
  simpa only [Polynomial.comp] using (Polynomial.natDegree_comp_le (p := f) (q := r))

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse
