import Navier.FreeSurfaceResponseCurl.GraphStress.Law
import Navier.FreeSurfaceResponse.CatalogueObservation.Mean
import Mathlib.Algebra.QuadraticDiscriminant

/-! Root mean squares on one horizontal period. Local tractions are measured
per unit surface area, while the averaging measure uses horizontal area. -/

namespace Navier.FreeSurfaceResponseCurl.GraphStress

open Navier.FreeSurfaceResponse
open Navier.Semantics FreeSurfaceHorizontalRealization
open FreeSurfaceCellCertificate
open scoped BigOperators Matrix

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def normRMS (p : Parameters) (f : Horizontal → ℝ) : ℝ :=
  Real.sqrt (normalizedMean p (fun x => f x ^ 2))

def tangentRMS (p : Parameters) (f : Horizontal → Vector) : ℝ :=
  Real.sqrt (normalizedMean p (fun x => ∑ i : Fin 3, f x i ^ 2))

theorem tangentRMS_rotated_eq (p : Parameters) (n r : Horizontal → Vector)
    (unit : ∀ x, n x ⬝ᵥ n x = 1) :
    tangentRMS p (fun x => n x ⨯₃ r x) = tangentRMS p (fun x => tangentProjection (n x) (r x)) := by
  apply congrArg Real.sqrt
  apply congrArg (normalizedMean p)
  funext x
  simpa only [dotProduct, pow_two] using rotatedTangent_dot_self (n x) (r x) (unit x)

private theorem mean_mono (p : Parameters) {f g : Horizontal → ℝ} (hf : Continuous f)
    (hg : Continuous g) (pointwise : ∀ x, f x ≤ g x) :
    normalizedMean p f ≤ normalizedMean p g :=
  CatalogueObservation.mean_mono (hf.comp (continuous_id.const_smul _))
    (hg.comp (continuous_id.const_smul _)) (fun _ => pointwise _)

private theorem mean_nonnegative (p : Parameters) {f : Horizontal → ℝ}
    (hf : Continuous f) (nonnegative : ∀ x, 0 ≤ f x) : 0 ≤ normalizedMean p f :=
  CatalogueObservation.mean_nonnegative (hf.comp (continuous_id.const_smul _))
    (fun _ => nonnegative _)

private theorem mean_add (p : Parameters) {f g : Horizontal → ℝ} (hf : Continuous f)
    (hg : Continuous g) : normalizedMean p (fun x => f x + g x) =
      normalizedMean p f + normalizedMean p g :=
  patchMean_add (hf.comp (continuous_id.const_smul _)) (hg.comp (continuous_id.const_smul _))

private theorem mean_scale (p : Parameters) (c : ℝ) (f : Horizontal → ℝ) :
    normalizedMean p (fun x => c * f x) = c * normalizedMean p f :=
  patchMean_smul _ _

theorem normRMS_sq (p : Parameters) {f : Horizontal → ℝ} (hf : Continuous f) :
    normRMS p f ^ 2 = normalizedMean p (fun x => f x ^ 2) :=
  Real.sq_sqrt (mean_nonnegative p (hf.pow 2) (fun x => sq_nonneg (f x)))

theorem normRMS_mono (p : Parameters) {f g : Horizontal → ℝ} (hf : Continuous f)
    (hg : Continuous g) (pointwise : ∀ x, |f x| ≤ |g x|) : normRMS p f ≤ normRMS p g := by
  apply Real.sqrt_le_sqrt (mean_mono p (hf.pow 2) (hg.pow 2) _)
  intro x
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f x)) (pointwise x) 2

theorem normRMS_scale (p : Parameters) (c : ℝ) (f : Horizontal → ℝ) :
    normRMS p (fun x => c * f x) = |c| * normRMS p f := by
  unfold normRMS
  simp_rw [mul_pow]
  rw [mean_scale, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem square_mean (p : Parameters) {f g : Horizontal → ℝ} (hf : Continuous f)
    (hg : Continuous g) (t : ℝ) :
    normalizedMean p (fun x => (t * f x + g x) ^ 2) =
      normalizedMean p (fun x => f x ^ 2) * (t * t) +
        (2 * normalizedMean p (fun x => f x * g x)) * t +
          normalizedMean p (fun x => g x ^ 2) := by
  have expansion : (fun x => (t * f x + g x) ^ 2) =
      fun x => (t ^ 2 * f x ^ 2 + (2 * t) * (f x * g x)) + g x ^ 2 := by
    funext x
    ring
  have h₁ : Continuous (fun x => t ^ 2 * f x ^ 2) := (hf.pow 2).const_mul _
  have h₂ : Continuous (fun x => (2 * t) * (f x * g x)) := (hf.mul hg).const_mul _
  have h₁₂ : Continuous (fun x => t ^ 2 * f x ^ 2 + (2 * t) * (f x * g x)) := h₁.add h₂
  rw [expansion, mean_add p h₁₂ (hg.pow 2), mean_add p h₁ h₂, mean_scale, mean_scale]
  ring

theorem normRMS_add_le (p : Parameters) {f g : Horizontal → ℝ} (hf : Continuous f)
    (hg : Continuous g) : normRMS p (fun x => f x + g x) ≤ normRMS p f + normRMS p g := by
  let a := normalizedMean p (fun x => f x ^ 2)
  let b := normalizedMean p (fun x => g x ^ 2)
  let c := normalizedMean p (fun x => f x * g x)
  have quadratic (t : ℝ) : 0 ≤ a * (t * t) + (2 * c) * t + b := by
    rw [← square_mean p hf hg t]
    exact mean_nonnegative p (((hf.const_mul t).add hg).pow 2) (fun _ => sq_nonneg _)
  have c_sq : c ^ 2 ≤ a * b := by
    have disc := discrim_le_zero quadratic
    unfold discrim at disc
    nlinarith
  have c_le : c ≤ normRMS p f * normRMS p g := by
    refine (le_abs_self c).trans (abs_le_of_sq_le_sq ?_ (by unfold normRMS; positivity))
    rw [mul_pow, normRMS_sq p hf, normRMS_sq p hg]
    exact c_sq
  unfold normRMS at c_le ⊢
  apply (Real.sqrt_le_left (by positivity)).2
  rw [show (fun x => (f x + g x) ^ 2) = (fun x => ((1 : ℝ) * f x + g x) ^ 2) by simp,
    square_mean p hf hg, one_mul, mul_one, mul_one]
  change a + 2 * c + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2
  have ha := Real.sq_sqrt (mean_nonnegative p (hf.pow 2) (fun _ => sq_nonneg _))
  have hb := Real.sq_sqrt (mean_nonnegative p (hg.pow 2) (fun _ => sq_nonneg _))
  nlinarith

theorem normRMS_sub_le (p : Parameters) {f g : Horizontal → ℝ} (hf : Continuous f)
    (hg : Continuous g) : normRMS p (fun x => f x - g x) ≤ normRMS p f + normRMS p g := by
  have h := normRMS_add_le p hf hg.neg
  simpa [normRMS, sub_eq_add_neg] using h

theorem normRMS_abs_sub_le (p : Parameters) {f g : Horizontal → ℝ} (hf : Continuous f)
    (hg : Continuous g) : |normRMS p f - normRMS p g| ≤ normRMS p (fun x => f x - g x) := by
  have upper := normRMS_add_le p (hf.sub hg) hg
  have lower := normRMS_sub_le p hf (hf.sub hg)
  simp only [sub_add_cancel] at upper
  simp only [sub_sub_cancel] at lower
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem normRMS_mul_le (p : Parameters) {a f : Horizontal → ℝ} {bound : ℝ}
    (ha : Continuous a) (hf : Continuous f) (hb : 0 ≤ bound) (size : ∀ x, |a x| ≤ bound) :
    normRMS p (fun x => a x * f x) ≤ bound * normRMS p f := by
  rw [← abs_of_nonneg hb, ← normRMS_scale]
  apply normRMS_mono p (ha.mul hf) (hf.const_mul bound)
  intro x
  change |a x * f x| ≤ |bound * f x|
  simpa only [abs_mul, abs_of_nonneg hb] using mul_le_mul_of_nonneg_right (size x) (abs_nonneg (f x))

private def vectorLength (v : Vector) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))‖

private theorem vectorLength_sq (v : Vector) : vectorLength v ^ 2 = ∑ i, v i ^ 2 :=
  EuclideanSpace.real_norm_sq_eq _

private theorem vectorLength_nonneg (v : Vector) : 0 ≤ vectorLength v := norm_nonneg _

private theorem vectorLength_eq (v : Vector) : vectorLength v = Real.sqrt (∑ i, v i ^ 2) := by
  rw [← vectorLength_sq, Real.sqrt_sq (vectorLength_nonneg v)]

private theorem length_continuous {f : Horizontal → Vector} (hf : Continuous f) :
    Continuous (fun x => vectorLength (f x)) := by
  simp_rw [vectorLength_eq]
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hf).pow 2)

private theorem tangentRMS_eq (p : Parameters) (f : Horizontal → Vector) :
    tangentRMS p f = normRMS p (fun x => vectorLength (f x)) := by
  unfold tangentRMS normRMS
  simp_rw [vectorLength_sq]

theorem tangentRMS_sub_le (p : Parameters) {f g : Horizontal → Vector} (hf : Continuous f)
    (hg : Continuous g) : tangentRMS p (fun x => f x - g x) ≤ tangentRMS p f + tangentRMS p g := by
  simp_rw [tangentRMS_eq]
  calc
    normRMS p (fun x => vectorLength (f x - g x)) ≤
        normRMS p (fun x => vectorLength (f x) + vectorLength (g x)) := by
      apply normRMS_mono p (length_continuous (hf.sub hg)) ((length_continuous hf).add (length_continuous hg))
      intro x
      change |vectorLength (f x - g x)| ≤ |vectorLength (f x) + vectorLength (g x)|
      rw [abs_of_nonneg (vectorLength_nonneg _), abs_of_nonneg (add_nonneg (vectorLength_nonneg _) (vectorLength_nonneg _))]
      exact norm_sub_le _ _
    _ ≤ _ := normRMS_add_le p (length_continuous hf) (length_continuous hg)

theorem tangentRMS_neg (p : Parameters) (f : Horizontal → Vector) :
    tangentRMS p (fun x => -f x) = tangentRMS p f := by
  simp only [tangentRMS, Pi.neg_apply, neg_sq]

theorem tangentRMS_abs_sub_le (p : Parameters) {f g : Horizontal → Vector} (hf : Continuous f)
    (hg : Continuous g) : |tangentRMS p f - tangentRMS p g| ≤ tangentRMS p (fun x => f x - g x) := by
  have upper := tangentRMS_sub_le p (hf.sub hg) hg.neg
  have lower := tangentRMS_sub_le p hf (hf.sub hg)
  simp only [sub_neg_eq_add, sub_add_cancel, tangentRMS_neg] at upper
  simp only [sub_sub_cancel] at lower
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tangentRMS_smul_le (p : Parameters) {a : Horizontal → ℝ} {f : Horizontal → Vector}
    {bound : ℝ} (ha : Continuous a) (hf : Continuous f) (hb : 0 ≤ bound) (size : ∀ x, |a x| ≤ bound) :
    tangentRMS p (fun x => a x • f x) ≤ bound * tangentRMS p f := by
  simp_rw [tangentRMS_eq]
  have length (x : Horizontal) : vectorLength (a x • f x) = |a x| * vectorLength (f x) :=
    norm_smul (a x) (WithLp.toLp 2 (f x))
  simp_rw [length]
  exact normRMS_mul_le p ha.abs (length_continuous hf) hb (fun x => by simpa only [abs_abs] using size x)

end
end Navier.FreeSurfaceResponseCurl.GraphStress
