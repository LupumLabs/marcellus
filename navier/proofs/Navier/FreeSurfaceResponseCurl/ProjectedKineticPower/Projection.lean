import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Physical
import Navier.Semantics.FreeSurfacePhysicalFourierMeasure

/-! Orthogonal projection and the normalized area pairing. -/

namespace Navier.FreeSurfaceResponseCurl.ProjectedKineticPower

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open GraphKinetic (normalizedMean_sub normalizedMean_const_mul)
open ReciprocalGraph (Heights surface surface_eq_sum surface_continuous phaseField phaseField_continuous
  project mean_sum)
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Pairing per physical projected horizontal area. -/
def meanProduct (p : Parameters) (f g : Horizontal → ℝ) : ℝ :=
  normalizedMean p (fun x => f x * g x)

def rms (p : Parameters) (f : Horizontal → ℝ) : ℝ :=
  Real.sqrt (normalizedMean p (fun x => f x ^ 2))

private theorem meanProduct_sub_left (p : Parameters) {f g h : Horizontal → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    meanProduct p (f - g) h = meanProduct p f h - meanProduct p g h := by
  simp only [meanProduct, Pi.sub_apply, sub_mul]
  exact normalizedMean_sub p (hf.mul hh) (hg.mul hh)

private theorem meanProduct_sub_right (p : Parameters) {f g h : Horizontal → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    meanProduct p f (g - h) = meanProduct p f g - meanProduct p f h := by
  simp only [meanProduct, Pi.sub_apply, mul_sub]
  exact normalizedMean_sub p (hf.mul hg) (hf.mul hh)

private theorem real_pair (a b : ℝ) : inner ℝ a b = a * b := by
  change b * a = a * b
  exact mul_comm _ _

/-- Cauchy-Schwarz in the same normalized physical area as the flux. -/
theorem abs_meanProduct_le (p : Parameters) {f g : Horizontal → ℝ}
    (hf : Continuous f) (hg : Continuous g) : |meanProduct p f g| ≤ rms p f * rms p g := by
  let pull (h : Horizontal → ℝ) (x : Horizontal) := h (p.fundamental⁻¹ • x)
  have continuous_pull (h : Horizontal → ℝ) (hc : Continuous h) : Continuous (pull h) :=
    hc.comp (continuous_id.const_smul _)
  let a := FreeSurfacePhysicalFourier.toL2 (pull f) (continuous_pull f hf)
  let b := FreeSurfacePhysicalFourier.toL2 (pull g) (continuous_pull g hg)
  have contact : inner ℝ a b = meanProduct p f g := by
    simpa only [a, b, real_pair, pull, meanProduct, normalizedMean] using
      FreeSurfacePhysicalFourier.toL2_inner (pull f) (pull g) (continuous_pull f hf) (continuous_pull g hg)
  have normContact (h : Horizontal → ℝ) (hc : Continuous h) :
      ‖FreeSurfacePhysicalFourier.toL2 (pull h) (continuous_pull h hc)‖ = rms p h := by
    have square := FreeSurfacePhysicalFourier.toL2_norm_sq (pull h) (continuous_pull h hc)
    simp only [Real.norm_eq_abs, sq_abs, pull] at square
    rw [rms, normalizedMean, ← square, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  change |meanProduct p f g| ≤ _
  rw [← contact, ← normContact f hf, ← normContact g hg]
  exact abs_real_inner_le_norm a b

variable {ι : Type} [Fintype ι]

def projectField (p : Parameters) (band : Band ι) (f : Horizontal → ℝ) : Horizontal → ℝ :=
  surface p band (project p band f)

def omitted (p : Parameters) (band : Band ι) (f : Horizontal → ℝ) : Horizontal → ℝ :=
  f - projectField p band f

private theorem projected_continuous (p : Parameters) (band : Band ι) (f : Horizontal → ℝ) :
    Continuous (projectField p band f) := surface_continuous p band _

theorem omitted_continuous (p : Parameters) (band : Band ι) {f : Horizontal → ℝ}
    (hf : Continuous f) : Continuous (omitted p band f) := hf.sub (projected_continuous p band f)

private theorem meanProduct_surface_surface (p : Parameters) (band : Band ι) (a b : Heights ι) :
    meanProduct p (surface p band a) (surface p band b) = ∑ m, ∑ ph, a m ph * b m ph := by
  unfold meanProduct normalizedMean surface
  simp only [smul_smul, mul_inv_cancel₀ p.fundamental_pos.ne', one_smul, bandHeight_inner,
    PiLp.inner_apply, real_pair]

private theorem meanProduct_surface_project (p : Parameters) (band : Band ι)
    (a : Heights ι) {f : Horizontal → ℝ} (hf : Continuous f) :
    meanProduct p (surface p band a) f = ∑ m, ∑ ph, a m ph * project p band f m ph := by
  have expand (x : Horizontal) :
      surface p band a x * f x = ∑ m, ∑ ph, a m ph * (f x * phaseField p band m ph x) := by
    simp only [surface_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ph _ => by ring
  have continuous (m : ι) (ph : Fin 2) :
      Continuous (fun x => a m ph * (f x * phaseField p band m ph x)) :=
    (hf.mul (phaseField_continuous p band m ph)).const_mul _
  simp only [meanProduct, project, expand]
  rw [mean_sum _ _ (fun m => continuous_finsetSum _ fun ph _ => continuous m ph)]
  apply Finset.sum_congr rfl
  intro m _
  rw [mean_sum _ _ (continuous m)]
  exact Finset.sum_congr rfl fun ph _ => normalizedMean_const_mul _ _ _

/-- The product with the projected second field is the retained phase contraction. -/
theorem projected_pair_eq_phases (p : Parameters) (band : Band ι) {f g : Horizontal → ℝ}
    (hf : Continuous f) :
    meanProduct p f (projectField p band g) = ∑ m, ∑ ph, project p band f m ph * project p band g m ph := by
  have swapped : meanProduct p f (projectField p band g) = meanProduct p (surface p band (project p band g)) f :=
    congrArg (normalizedMean p) (funext fun x => mul_comm _ _)
  rw [swapped, meanProduct_surface_project p band _ hf]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ph _ => mul_comm _ _

/-- The physical Fourier projection uses the same coefficients as the
kinematic weak trace and annihilates all admitted tests on its complement. -/
theorem retained_orthogonal (p : Parameters) (band : Band ι) (a : Heights ι) {f : Horizontal → ℝ}
    (hf : Continuous f) : meanProduct p (surface p band a) (omitted p band f) = 0 := by
  change meanProduct p (surface p band a) (f - surface p band (project p band f)) = 0
  rw [meanProduct_sub_right p (surface_continuous p band a) hf (surface_continuous p band _),
    meanProduct_surface_project p band a hf, meanProduct_surface_surface, sub_self]

/-- A field in the admitted finite height space is reproduced exactly. -/
theorem project_surface (p : Parameters) (band : Band ι) (a : Heights ι) :
    project p band (surface p band a) = a := by
  classical
  funext m ph
  let test : Heights ι := fun n k => if n = m then if k = ph then 1 else 0 else 0
  have field (x : Horizontal) : surface p band test x = phaseField p band m ph x := by
    rw [surface_eq_sum]
    simp [test, ite_mul]
  change normalizedMean p (fun x => surface p band a x * phaseField p band m ph x) = a m ph
  simp_rw [← field]
  rw [← meanProduct, meanProduct_surface_surface]
  simp [test, mul_ite]

/-- Removing the admitted part of the second factor contracts only the
omitted part of the first factor. -/
theorem projected_pair_gap (p : Parameters) (band : Band ι) {f g : Horizontal → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    meanProduct p f (projectField p band g) - meanProduct p f g =
      -meanProduct p (omitted p band f) (omitted p band g) := by
  change meanProduct p f (projectField p band g) - meanProduct p f g =
    -meanProduct p (f - projectField p band f) (omitted p band g)
  rw [meanProduct_sub_left p hf (projected_continuous p band f) (omitted_continuous p band hg)]
  have ortho := retained_orthogonal p band (project p band f) hg
  change meanProduct p (projectField p band f) (omitted p band g) = 0 at ortho
  rw [ortho, sub_zero]
  change _ = -meanProduct p f (g - projectField p band g)
  rw [meanProduct_sub_right p hf hg (projected_continuous p band g)]
  ring

/-- Support in the admitted height band suffices for either factor. -/
theorem projected_pair_gap_zero_of_support (p : Parameters) (band : Band ι) {f g : Horizontal → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (support : (∃ a, f = surface p band a) ∨ (∃ a, g = surface p band a)) :
    meanProduct p f (projectField p band g) - meanProduct p f g = 0 := by
  rw [projected_pair_gap p band hf hg]
  rcases support with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    simp [meanProduct, omitted, projectField, project_surface, normalizedMean, patchMean_const]

/-- Disjoint omitted signed Fourier supports suffice even when both omitted
fields have positive RMS. -/
theorem projected_pair_gap_zero_of_disjoint_omissions (p : Parameters) (band : Band ι)
    {f g : Horizontal → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b : GraphFlux.Spectrum} (ha : GraphFlux.Spectrum.Hermitian a) (hb : GraphFlux.Spectrum.Hermitian b)
    (matchF : omitted p band f = GraphFlux.Spectrum.physical p a)
    (matchG : omitted p band g = GraphFlux.Spectrum.physical p b)
    (separate : Disjoint a.support b.support) :
    meanProduct p f (projectField p band g) - meanProduct p f g = 0 := by
  rw [projected_pair_gap p band hf hg, matchF, matchG, meanProduct,
    GraphFlux.Spectrum.normalizedMean_cross p ha hb, neg_eq_zero]
  apply Finset.sum_eq_zero
  intro wave active
  have absent : wave ∉ b.support := fun present => Finset.disjoint_left.mp separate active present
  have zero : b wave = 0 := Finsupp.notMem_support_iff.mp absent
  simp [zero]

end
end Navier.FreeSurfaceResponseCurl.ProjectedKineticPower
