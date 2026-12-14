import Navier.FreeSurfaceResponseCurl.WetVolume.Moments
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.FiniteRows

/-! Physical contact for the finite mass and viscous Galerkin rows. -/

namespace Navier.FreeSurfaceResponseCurl.WetVolume

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open GraphKinetic (DepthSpectrum columnSpectrum constantCoefficient)
open GraphFlux (ExactSpectrum)
open GraphFlux.ExactSpectrum (value realRadical)
open ReciprocalGraph (Coordinates strain rowMap rowMap_apply)
open ResidualPolynomial (RationalParameters)
open Stretching (cartesianGradient)
open Transport (SlabVelocity SlabScalar SlabPoint SmoothVelocity packed position axisVector derivative
  coordinateDerivative gradient_eq_derivative gradient_smooth)
open scoped BigOperators ContDiff RealInnerProductSpace Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {ν : Type} [Fintype ν] [DecidableEq ν]

/-- Reconstruct all Cartesian velocity components in the ambient slab chart. -/
def velocity (basis : ν → SlabVelocity) (a : Coordinates ν) : SlabVelocity :=
  fun z x i => ∑ k, a k * basis k z x i

omit [DecidableEq ν] in
theorem velocity_smooth (basis : ν → SlabVelocity) (smooth : ∀ n, SmoothVelocity (basis n))
    (a : Coordinates ν) : SmoothVelocity (velocity basis a) := by
  intro i
  change ContDiff ℝ ∞ (fun q : SlabPoint => ∑ n, a n * packed (fun z x => basis n z x i) q)
  exact ContDiff.sum fun n _ => contDiff_const.mul (smooth n i)

omit [DecidableEq ν] in
theorem gradient_velocity (basis : ν → SlabVelocity) (smooth : ∀ n, SmoothVelocity (basis n))
    (a : Coordinates ν) (z : ℝ) (x : Horizontal) (i j : Fin 3) :
    cartesianGradient (velocity basis a) z x i j = ∑ n, a n * cartesianGradient (basis n) z x i j := by
  rw [gradient_eq_derivative _ _ _ _ _ ((velocity_smooth basis smooth a i).differentiable (by simp))]
  simp_rw [gradient_eq_derivative _ _ _ _ _ ((smooth _ i).differentiable (by simp))]
  change fderiv ℝ (fun q : SlabPoint => ∑ n, a n * packed (fun d y => basis n d y i) q)
      (position z x) (axisVector j) = _
  rw [fderiv_fun_sum (fun n _ => (((smooth n i).differentiable (by simp)) (position z x)).const_mul _),
    sum_apply]
  apply Finset.sum_congr rfl
  intro n _
  rw [fderiv_const_mul ((smooth n i).differentiable (by simp) _) (a n)]
  rfl

omit [DecidableEq ν] in
private theorem strain_velocity (basis : ν → SlabVelocity) (smooth : ∀ n, SmoothVelocity (basis n))
    (a : Coordinates ν) (z : ℝ) (x : Horizontal) (i j : Fin 3) :
    strain (velocity basis a) z x i j = ∑ n, a n * strain (basis n) z x i j := by
  simp only [strain, gradient_velocity basis smooth, mul_add, Finset.sum_add_distrib]

private theorem columnMean_const_mul (p : Parameters) (eta : Horizontal → ℝ) (c : ℝ) (f : SlabScalar) :
    GraphKinetic.columnMean p eta (fun z x => c * f z x) = c * GraphKinetic.columnMean p eta f := by
  change normalizedMean p (fun x => ∫ z in -p.physical.1.depth..eta x, c * f z x) =
    c * normalizedMean p (GraphKinetic.columnIntegral p eta f)
  simp_rw [intervalIntegral.integral_const_mul]
  exact GraphKinetic.normalizedMean_const_mul p c (GraphKinetic.columnIntegral p eta f)

private theorem columnMean_sum {ι : Type} [Fintype ι] (p : Parameters) {eta : Horizontal → ℝ}
    (heta : Continuous eta) (f : ι → SlabScalar) (hf : ∀ i, Continuous (packed (f i))) :
    GraphKinetic.columnMean p eta (fun z x => ∑ i, f i z x) = ∑ i, GraphKinetic.columnMean p eta (f i) := by
  have each (x : Horizontal) : GraphKinetic.columnIntegral p eta (fun z y => ∑ i, f i z y) x =
      ∑ i, GraphKinetic.columnIntegral p eta (f i) x :=
    intervalIntegral.integral_finsetSum fun i _ => (GraphKinetic.depth_continuous (hf i) x).intervalIntegrable _ _
  unfold GraphKinetic.columnMean
  rw [show GraphKinetic.columnIntegral p eta (fun z y => ∑ i, f i z y) = _ from funext each]
  exact ReciprocalGraph.mean_sum p (fun i => GraphKinetic.columnIntegral p eta (f i))
    fun i => GraphKinetic.columnIntegral_continuous p heta (hf i)

private theorem featureGram_pair {ι : Type} [Fintype ι]
    (p : Parameters) {eta : Horizontal → ℝ} (heta : Continuous eta) (scale : ℝ)
    (f : ν → ℝ → Horizontal → ι → ℝ) (hcont : ∀ n i, Continuous (packed fun z x => f n z x i))
    (a b : Coordinates ν) (M : Matrix ν ν ℝ)
    (entries : ∀ n m, M n m = GraphKinetic.columnMean p eta (fun z x =>
      scale * ∑ i, f n z x i * f m z x i)) :
    inner ℝ a (rowMap M b) = GraphKinetic.columnMean p eta (fun z x => scale * ∑ i,
      (∑ n, a n * f n z x i) * (∑ m, b m * f m z x i)) := by
  let density (n m : ν) : SlabScalar := fun z x => scale * ∑ i, f n z x i * f m z x i
  have weightedDensity_cont (n m : ν) : Continuous (packed fun z x => b m * density n m z x) :=
    ((continuous_finsetSum _ fun i _ => (hcont n i).mul (hcont m i)).const_mul scale).const_mul (b m)
  have distribute (z : ℝ) (x : Horizontal) :
      scale * (∑ i, (∑ n, a n * f n z x i) * (∑ m, b m * f m z x i)) =
        ∑ n, a n * ∑ m, b m * density n m z x := by
    calc
      _ = ∑ i, ∑ n, ∑ m, scale * ((a n * f n z x i) * (b m * f m z x i)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ n, ∑ m, ∑ i, scale * ((a n * f n z x i) * (b m * f m z x i)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        simp only [density, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [distribute]
  have outerContinuous (n : ν) :
      Continuous (packed fun z x => a n * ∑ m, b m * density n m z x) :=
    (continuous_finsetSum _ fun m _ => weightedDensity_cont n m).const_mul (a n)
  have innerSum (n : ν) := columnMean_sum p heta (fun m z x => b m * density n m z x) (weightedDensity_cont n)
  rw [columnMean_sum p heta (fun n z x => a n * ∑ m, b m * density n m z x) outerContinuous]
  simp_rw [columnMean_const_mul, innerSum, columnMean_const_mul]
  simp only [PiLp.inner_apply, rowMap_apply]
  apply Finset.sum_congr rfl
  intro n _
  change (∑ m, M n m * b m) * a n = a n * ∑ m, b m * GraphKinetic.columnMean p eta (density n m)
  rw [mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [entries n m]
  exact mul_comm _ _

theorem massMatrix_pair (p : Parameters) {eta : Horizontal → ℝ} (heta : Continuous eta)
    (basis : ν → SlabVelocity) (smooth : ∀ n, SmoothVelocity (basis n))
    (M : Matrix ν ν ℝ) (entries : ∀ n m, M n m = massPair p eta (basis n) (basis m))
    (a b : Coordinates ν) :
    inner ℝ a (rowMap M b) = massPair p eta (velocity basis a) (velocity basis b) :=
  featureGram_pair p heta p.physical.1.density basis (fun n i => (smooth n i).continuous) a b M entries

theorem viscousMatrix_pair (p : Parameters) {eta : Horizontal → ℝ} (heta : Continuous eta)
    (basis : ν → SlabVelocity) (smooth : ∀ n, SmoothVelocity (basis n))
    (K : Matrix ν ν ℝ) (entries : ∀ n m, K n m = viscousPair p eta (basis n) (basis m))
    (a b : Coordinates ν) :
    inner ℝ a (rowMap K b) = viscousPair p eta (velocity basis a) (velocity basis b) := by
  let feature (n : ν) (z : ℝ) (x : Horizontal) (ij : Fin 3 × Fin 3) : ℝ :=
    strain (basis n) z x ij.1 ij.2
  have hs (n : ν) (ij : Fin 3 × Fin 3) : Continuous (packed fun z x => feature n z x ij) :=
    ((gradient_smooth (smooth n) ij.1 ij.2).add (gradient_smooth (smooth n) ij.2 ij.1)).continuous
  have contact (n m : ν) : K n m = GraphKinetic.columnMean p eta (fun z x =>
      p.physical.1.viscosity / 2 * ∑ ij, feature n z x ij * feature m z x ij) := by
    simp [entries, viscousPair, Fintype.sum_prod_type, feature]
  simpa [viscousPair, Fintype.sum_prod_type, feature, strain_velocity basis smooth] using
    featureGram_pair p heta (p.physical.1.viscosity / 2) feature hs a b K contact

omit [Fintype ν] [DecidableEq ν] in
/-- The exact mass matrix before conversion to outward solver intervals. -/
def massMatrix (p : RationalParameters) (r : ExactSpectrum) (U : ν → VelocityProfiles) : Matrix ν ν ℝ :=
  fun n m => realRadical (constantCoefficient (columnSpectrum p.depth r (massDensity p.density (U n) (U m))))

omit [Fintype ν] [DecidableEq ν] in
/-- The exact viscous matrix before conversion to outward solver intervals. -/
def viscousMatrix (p : RationalParameters) (r : ExactSpectrum) (G : ν → GradientProfiles) : Matrix ν ν ℝ :=
  fun n m => realRadical (constantCoefficient (columnSpectrum p.depth r (strainDensity p.viscosity (G n) (G m))))

/-- Coefficientwise contact at the frozen graph gives the full Galerkin
bilinear forms for arbitrary real test and trial amplitudes. -/
theorem exactMatrix_pair (p : RationalParameters) (r : ExactSpectrum) {eta : Horizontal → ℝ}
    (heta : Continuous eta)
    (chart_value : ∀ x, value (p.parameters.fundamental • x) r =
      (depthCoordinate p.parameters (eta x) : ℂ))
    (basis : ν → SlabVelocity) (smooth : ∀ n, SmoothVelocity (basis n))
    (U : ν → VelocityProfiles) (G : ν → GradientProfiles)
    (velocity_match : ∀ n, VelocityMatch p.parameters (U n) (basis n))
    (gradient_match : ∀ n, GradientMatch p.parameters (G n) (basis n)) (a b : Coordinates ν) :
    inner ℝ a (rowMap (massMatrix p r U) b) = massPair p.parameters eta (velocity basis a) (velocity basis b) ∧
    inner ℝ a (rowMap (viscousMatrix p r G) b) = viscousPair p.parameters eta (velocity basis a) (velocity basis b) :=
  ⟨massMatrix_pair _ heta basis smooth _ (fun n m =>
    massMoment_eq p r eta chart_value _ _ _ _ (velocity_match n) (velocity_match m)) a b,
   viscousMatrix_pair _ heta basis smooth _ (fun n m =>
    viscosityMoment_eq p r eta chart_value _ _ _ _ (gradient_match n) (gradient_match m)) a b⟩

/-- The exact source matrices are symmetric and positive semidefinite
on every nonnegative-depth frozen graph. -/
theorem exactMatrix_symmetric_psd (p : RationalParameters) (r : ExactSpectrum) {eta : Horizontal → ℝ}
    (heta : Continuous eta) (wet : ∀ x, -p.parameters.physical.1.depth ≤ eta x)
    (chart_value : ∀ x, value (p.parameters.fundamental • x) r =
      (depthCoordinate p.parameters (eta x) : ℂ))
    (basis : ν → SlabVelocity) (smooth : ∀ n, SmoothVelocity (basis n))
    (U : ν → VelocityProfiles) (G : ν → GradientProfiles)
    (velocity_match : ∀ n, VelocityMatch p.parameters (U n) (basis n))
    (gradient_match : ∀ n, GradientMatch p.parameters (G n) (basis n)) :
    let M := massMatrix p r U
    let K := viscousMatrix p r G
    M.transpose = M ∧ K.transpose = K ∧
      (∀ a, 0 ≤ inner ℝ a (rowMap M a)) ∧ (∀ a, 0 ≤ inner ℝ a (rowMap K a)) := by
  have mass (n m : ν) : massMatrix p r U n m = massPair p.parameters eta (basis n) (basis m) :=
    massMoment_eq p r eta chart_value _ _ _ _ (velocity_match n) (velocity_match m)
  have visc (n m : ν) : viscousMatrix p r G n m = viscousPair p.parameters eta (basis n) (basis m) :=
    viscosityMoment_eq p r eta chart_value _ _ _ _ (gradient_match n) (gradient_match m)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext n m
    change massMatrix p r U m n = massMatrix p r U n m
    rw [mass m n, mass n m, massPair_symm]
  · ext n m
    change viscousMatrix p r G m n = viscousMatrix p r G n m
    rw [visc m n, visc n m, viscousPair_symm]
  · intro a
    rw [massMatrix_pair p.parameters heta basis smooth _ mass]
    exact massPair_nonneg _ wet _
  · intro a
    rw [viscousMatrix_pair p.parameters heta basis smooth _ visc]
    exact viscousPair_nonneg _ wet _

end
end Navier.FreeSurfaceResponseCurl.WetVolume
