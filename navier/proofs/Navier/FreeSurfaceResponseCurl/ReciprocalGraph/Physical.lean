import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.ProjectionPower
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Dynamics
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Controls
import Navier.FreeSurfaceResponseCurl.GraphFlux.Controls

/-! Frozen-graph adjoint for the velocity and height coupling. The kinetic
mass and viscous form are on the fixed reference slab. The pressure law is
quadratic gravity-capillary stiffness on the physical horizontal patch. -/

namespace Navier.FreeSurfaceResponseCurl.ReciprocalGraph

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceHorizontalRealization FreeSurfaceModeFamily
open FreeSurfaceCellCertificate (PhaseVector)
open GraphFlux (graphFlux graphNormal)
open GraphWindImpulse (Trajectory massPair)
open Transport (SlabVelocity)
open Projection (BasisIndex Order RealRate basisWeight indexedBasis activeVelocity)
open scoped BigOperators ContDiff Matrix Interval

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

abbrev Heights (ι : Type) := ι → Fin 2 → ℝ

def stiffness (p : Parameters) (k : Frequency) : ℝ :=
  p.physical.1.density * p.physical.1.gravity + p.physical.1.surfaceTension * p.waveSquare k

def phase (ph : Fin 2) : PhaseVector :=
  WithLp.toLp 2 (fun i => if i = ph then 1 else 0)

def phaseField (p : Parameters) {ι : Type} (band : Band ι)
    (m : ι) (ph : Fin 2) (x : Horizontal) : ℝ :=
  height (band.frequency m).wavevector (phase ph) (p.fundamental • x)

def surface (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    (a : Heights ι) (x : Horizontal) : ℝ :=
  bandHeight band (fun m => WithLp.toLp 2 (a m)) (p.fundamental • x)

theorem surface_eq_sum (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    (a : Heights ι) (x : Horizontal) :
    surface p band a x = ∑ m, ∑ ph, a m ph * phaseField p band m ph x := by
  unfold surface bandHeight phaseField phase
  apply Finset.sum_congr rfl
  intro m _
  simp [height_apply, Fin.sum_univ_two]
  ring

def pressure (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    (a : Heights ι) : Horizontal → ℝ :=
  surface p band (fun m ph => stiffness p (band.frequency m) * a m ph)

theorem phaseField_continuous (p : Parameters) {ι : Type} (band : Band ι)
    (m : ι) (ph : Fin 2) : Continuous (phaseField p band m ph) :=
  (height_continuous _ _).comp (continuous_id.const_smul _)

theorem surface_continuous (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    (a : Heights ι) : Continuous (surface p band a) :=
  (bandHeight_continuous band _).comp (continuous_id.const_smul _)

theorem mean_sum (p : Parameters) {ι : Type} [Fintype ι] (f : ι → Horizontal → ℝ)
    (continuous : ∀ m, Continuous (f m)) :
    normalizedMean p (fun x => ∑ m, f m x) = ∑ m, normalizedMean p (f m) := by
  unfold normalizedMean
  exact patchMean_sum _ fun m => (continuous m).comp (continuous_id.const_smul _)

def project (p : Parameters) {ι : Type} (band : Band ι) (f : Horizontal → ℝ) : Heights ι :=
  fun m ph => normalizedMean p (fun x => f x * phaseField p band m ph x)

def projectedFlux (p : Parameters) {ι : Type} (band : Band ι)
    (ζ : Horizontal → ℝ) (v : SlabVelocity) : Heights ι :=
  project p band (graphFlux v ζ)

def potentialPair (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    (a b : Heights ι) : ℝ :=
  ∑ m, ∑ ph, stiffness p (band.frequency m) * a m ph * b m ph

def potential (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι) (a : Heights ι) : ℝ :=
  potentialPair p band a a / 2

theorem physical_projection_pair (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    (a : Heights ι) {f : Horizontal → ℝ} (hf : Continuous f) :
    potentialPair p band a (project p band f) =
      normalizedMean p (fun x => pressure p band a x * f x) := by
  have expand (x : Horizontal) :
      pressure p band a x * f x = ∑ m, ∑ ph,
        (stiffness p (band.frequency m) * a m ph) * (f x * phaseField p band m ph x) := by
    simp only [pressure, surface_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ph _ => by ring
  have continuous (m : ι) (ph : Fin 2) : Continuous (fun x =>
      (stiffness p (band.frequency m) * a m ph) * (f x * phaseField p band m ph x)) :=
    (hf.mul (phaseField_continuous p band m ph)).const_mul _
  unfold potentialPair project
  simp only [expand]
  rw [mean_sum _ _ (fun m => continuous_finsetSum _ fun ph _ => continuous m ph)]
  apply Finset.sum_congr rfl
  intro m _
  rw [mean_sum _ _ (continuous m)]
  exact Finset.sum_congr rfl fun ph _ => (GraphKinetic.normalizedMean_const_mul _ _ _).symm

theorem potential_hasDerivAt (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    (a : ℝ → Heights ι) (t : ℝ) (da : Heights ι)
    (hd : ∀ m ph, HasDerivAt (fun s => a s m ph) (da m ph) t) :
    HasDerivAt (fun s => potential p band (a s)) (potentialPair p band (a t) da) t := by
  have terms (m : ι) (ph : Fin 2) :
      HasDerivAt (fun s => stiffness p (band.frequency m) * a s m ph * a s m ph / 2)
        (stiffness p (band.frequency m) * a t m ph * da m ph) t := by
    have derivative := (((hd m ph).const_mul (stiffness p (band.frequency m))).mul (hd m ph)).div_const 2
    have rate : (stiffness p (band.frequency m) * da m ph * a t m ph +
        stiffness p (band.frequency m) * a t m ph * da m ph) / 2 =
        stiffness p (band.frequency m) * a t m ph * da m ph := by ring
    rwa [rate] at derivative
  have energy (u : Heights ι) : potential p band u =
      ∑ m, ∑ ph, stiffness p (band.frequency m) * u m ph * u m ph / 2 := by
    simp only [potential, potentialPair, Finset.sum_div]
  simp only [energy, potentialPair]
  exact HasDerivAt.fun_sum fun m _ => HasDerivAt.fun_sum fun ph _ => terms m ph

/-- Work of the downward pressure times the upward unit normal, integrated
on the actual frozen graph with its true area Jacobian. -/
def restoringWork (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    (ζ : Horizontal → ℝ) (a : Heights ι) (test : SlabVelocity) : ℝ :=
  GraphMechanical.airWork .exact p test ζ
    (fun x => (-pressure p band a x) • GraphStress.unitNormal (GraphStress.heightGradient ζ x))

theorem restoring_density_exact (ζ q : Horizontal → ℝ) (v : SlabVelocity) (x : Horizontal) :
    GraphMechanical.airWorkDensity .exact v ζ
      (fun y => (-q y) • GraphStress.unitNormal (GraphStress.heightGradient ζ y)) x =
      -q x * graphFlux v ζ x := by
  let s := GraphMechanical.heightSlopeSquare ζ x
  have area : GraphMechanical.graphArea s ≠ 0 :=
    (GraphMechanical.graphArea_pos (GraphMechanical.heightSlopeSquare_nonneg ζ x)).ne'
  have sameNormal :
      GraphStress.graphNormal (GraphStress.heightGradient ζ x) = graphNormal ζ x := rfl
  have pullback :
      GraphMechanical.graphArea s * GraphStress.invSqrt s = 1 := by
    rw [GraphMechanical.invSqrt_eq_inv_graphArea, mul_inv_cancel₀ area]
  simp only [GraphMechanical.airWorkDensity, GraphMechanical.SurfaceModel.area,
    GraphMechanical.loadVelocityProduct, dotProduct_smul, smul_eq_mul, GraphStress.unitNormal, sameNormal,
    GraphMechanical.graphVelocity_dot_normal]
  change GraphMechanical.graphArea s * (-q x * (GraphStress.invSqrt s * graphFlux v ζ x)) = _
  calc
    _ = (GraphMechanical.graphArea s * GraphStress.invSqrt s) * (-q x * graphFlux v ζ x) := by ring
    _ = _ := by rw [pullback, one_mul]

/-- The physical negative normal load realizes the transpose of the same
kinematic projection against every smooth test. -/
theorem restoringWork_eq_negative_transpose (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    {ζ : Horizontal → ℝ} (smooth : ContDiff ℝ ∞ ζ) (a : Heights ι) {test : SlabVelocity}
    (testSmooth : Transport.SmoothVelocity test) :
    restoringWork p band ζ a test = -potentialPair p band a (projectedFlux p band ζ test) := by
  have flux := GraphKinetic.graphFlux_continuous smooth (fun i => (testSmooth i).continuous)
  rw [restoringWork, GraphMechanical.airWork]
  rw [funext (restoring_density_exact ζ (pressure p band a) test)]
  rw [projectedFlux, physical_projection_pair p band a flux]
  have neg (x : Horizontal) : -pressure p band a x * graphFlux test ζ x =
      (-1 : ℝ) * (pressure p band a x * graphFlux test ζ x) := by ring
  simp_rw [neg, GraphKinetic.normalizedMean_const_mul, neg_one_mul]

def restoringRow (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    (ζ : Horizontal → ℝ) (a : Heights ι) (k : BasisIndex) : ℝ :=
  restoringWork p band ζ a (indexedBasis p k)

theorem restoringRow_eq_negative_transpose (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    {ζ : Horizontal → ℝ} (smooth : ContDiff ℝ ∞ ζ) (a : Heights ι) (k : BasisIndex) :
    restoringRow p band ζ a k =
      -∑ m, ∑ ph, stiffness p (band.frequency m) * a m ph *
        projectedFlux p band ζ (indexedBasis p k) m ph :=
  restoringWork_eq_negative_transpose p band smooth a (Projection.indexedBasis_smooth p k)

theorem graphFlux_sum {ν : Type} [Fintype ν] (ζ : Horizontal → ℝ)
    (a : ν → ℝ) (u : ν → SlabVelocity) (x : Horizontal) :
    graphFlux (fun z y i => ∑ k, a k * u k z y i) ζ x = ∑ k, a k * graphFlux (u k) ζ x := by
  simp only [graphFlux, Finset.sum_mul, mul_assoc]
  have swap : (∑ j : Fin 2, ∑ k : ν,
        a k * (u k (ζ x) x j.castSucc * horizontalPartial ζ x j)) =
      ∑ k : ν, ∑ j : Fin 2, a k * (u k (ζ x) x j.castSucc * horizontalPartial ζ x j) :=
    Finset.sum_comm
  rw [swap]
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]

theorem projectedFlux_eq_basis (p : Parameters) {ι : Type} (band : Band ι) (order : Order)
    {ζ : Horizontal → ℝ} (smooth : ContDiff ℝ ∞ ζ) (u : RealRate) (m : ι) (ph : Fin 2) :
    projectedFlux p band ζ (activeVelocity p order u) m ph = ∑ k,
      basisWeight order u k * projectedFlux p band ζ (indexedBasis p k) m ph := by
  rw [Projection.activeVelocity_eq_sum]
  simp only [projectedFlux, project, graphFlux_sum, Finset.sum_mul, mul_assoc]
  have continuous (k : BasisIndex) : Continuous (fun x =>
      basisWeight order u k * (graphFlux (indexedBasis p k) ζ x * phaseField p band m ph x)) :=
    ((GraphKinetic.graphFlux_continuous smooth (fun i => (Projection.indexedBasis_smooth p k i).continuous)).mul
      (phaseField_continuous p band m ph)).const_mul _
  rw [mean_sum p _ continuous]
  exact Finset.sum_congr rfl fun k _ => GraphKinetic.normalizedMean_const_mul _ _ _

theorem assembled_restoringWork (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι) (order : Order)
    {ζ : Horizontal → ℝ} (smooth : ContDiff ℝ ∞ ζ) (a : Heights ι) (u : RealRate) :
    (∑ k, basisWeight order u k * restoringRow p band ζ a k) =
      restoringWork p band ζ a (activeVelocity p order u) := by
  rw [restoringWork_eq_negative_transpose p band smooth a (Projection.activeVelocity_smooth _ _ _)]
  simp only [restoringRow_eq_negative_transpose p band smooth, potentialPair, projectedFlux_eq_basis p band order smooth,
    mul_neg, ← Finset.sum_neg_distrib, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ph _ => Finset.sum_congr rfl fun k _ => by ring

def mismatch (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    (ζ : Horizontal → ℝ) (a : Heights ι) (u : SlabVelocity) : ℝ :=
  normalizedMean p (fun x => pressure p band a x * (graphFlux u ζ x - graphFlux u 0 x))

theorem mismatch_eq_modal (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    {ζ : Horizontal → ℝ} (smooth : ContDiff ℝ ∞ ζ) (a : Heights ι) {u : SlabVelocity}
    (uSmooth : Transport.SmoothVelocity u) :
    mismatch p band ζ a u = potentialPair p band a (projectedFlux p band ζ u) -
      potentialPair p band a (projectedFlux p band 0 u) := by
  have g := GraphKinetic.graphFlux_continuous smooth (fun i => (uSmooth i).continuous)
  have l := GraphKinetic.graphFlux_continuous (show ContDiff ℝ ∞ (0 : Horizontal → ℝ) from contDiff_const)
    (fun i => (uSmooth i).continuous)
  have q := surface_continuous p band (fun m ph => stiffness p (band.frequency m) * a m ph)
  simp only [mismatch, projectedFlux, physical_projection_pair p band a g, physical_projection_pair p band a l,
    mul_sub]
  exact GraphKinetic.normalizedMean_sub p (q.mul g) (q.mul l)

theorem mismatch_flat (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι) (a : Heights ι)
    (u : SlabVelocity) : mismatch p band 0 a u = 0 := by
  simp [mismatch, normalizedMean, patchMean_const]

theorem flat_restoring_defect (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    {ζ : Horizontal → ℝ} (smooth : ContDiff ℝ ∞ ζ) (a : Heights ι) {u : SlabVelocity}
    (uSmooth : Transport.SmoothVelocity u) :
    restoringWork p band 0 a u + potentialPair p band a (projectedFlux p band ζ u) =
      mismatch p band ζ a u := by
  have flat : ContDiff ℝ ∞ (0 : Horizontal → ℝ) := contDiff_const
  rw [restoringWork_eq_negative_transpose p band flat a uSmooth,
    mismatch_eq_modal p band smooth a uSmooth]
  ring

theorem matched_restoring_cancels (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    {ζ : Horizontal → ℝ} (smooth : ContDiff ℝ ∞ ζ) (a : Heights ι) {u : SlabVelocity}
    (uSmooth : Transport.SmoothVelocity u) :
    restoringWork p band ζ a u + potentialPair p band a (projectedFlux p band ζ u) = 0 := by
  rw [restoringWork_eq_negative_transpose p band smooth a uSmooth, neg_add_cancel]

end
end Navier.FreeSurfaceResponseCurl.ReciprocalGraph
