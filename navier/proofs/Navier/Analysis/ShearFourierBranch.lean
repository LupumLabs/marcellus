import Navier.Analysis.ShearFourierEquation
import Navier.Analysis.ShearFourierTrace
import Navier.Analysis.ShearFourierConvection
import Navier.Analysis.ShearBranchReal
import Navier.Analysis.ShearPropagation

/-!
# The nonlinear forward and adjoint system on the whole Fourier plane

Both time directions use the same complete subspace. Its elements are
real fields with zero mean and divergence. The closed ball is used only
to choose the fixed point. The resulting equations hold at every mode.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7)

def observe (t : Icc (0 : ℝ) T) : Trajectory T →ₗ[ℝ] Energy :=
  (readout t).comp (domain T).subtype

def seed : Propagation (Trajectory T) Energy where
  trace := observe (heatTime hT false)
  free := ((linear hT false).comp (domain T).subtype).codRestrict (domain T)
    fun x => linear_mem hT false x.property
  p := ⟨detectorPath hT, domain_of_coeff (detectorPath_real hT).coeff_apply
    (detectorPath_proj hT)⟩
  trace_le x := readout_le _ x.val
  initial x := by
    apply lp.ext
    funext k
    change readout _ (linear hT false x.val) k = readout _ x.val k
    rw [readout_apply, readout_apply, linear_start]
  free_le x := linear_le hT false x.val
  size := (detectorPath_le hT).trans (by norm_num)
  seed := (linear_le hT false _).trans
    (mul_le_mul_of_nonneg_left (detectorPath_le hT) (by norm_num))
  energy := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    change _ ≤ ‖readout (heatTime hT false) (detectorPath hT)‖^2
    rw [readout_sq, detectorPath_energy, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact (initial_row ⟨by linarith [hT.1], hT.2⟩ hT.1).2

def source (b : Bool) : Series T →ₗ[ℝ] Series T →ₗ[ℝ] Series T := if b then A else B

private theorem source_real (b : Bool) (x y : Trajectory T) :
    Hermitian (source b x.val y.val) := by
  cases b
  · exact x.property.1.B y.property.1
  · exact x.property.1.A y.property.1

def interaction (b : Bool) : Trajectory T →ₗ[ℝ] Trajectory T →ₗ[ℝ] Trajectory T :=
  LinearMap.mk₂ ℝ (fun x y =>
    ⟨duhamel hT b (source b x.val y.val), duhamel_mem hT b (source_real b x y)⟩)
    (by intros; apply Subtype.ext; simp [map_add])
    (by intros; apply Subtype.ext; simp [map_smul])
    (by intros; apply Subtype.ext; simp [map_add])
    (by intros; apply Subtype.ext; simp [map_smul])

theorem forward_le (x y : Trajectory T) :
    ‖interaction hT false x y‖ ≤ 18 * ‖x‖ * ‖y‖ := by
  rw [mul_assoc]
  exact (duhamel_le hT false _).trans
    (mul_le_mul_of_nonneg_left (B_le x.val y.val) (by norm_num))

theorem backward_le (x y : Trajectory T) :
    ‖interaction hT true x y‖ ≤ 36 * ‖x‖ * ‖y‖ := by
  refine (duhamel_le hT true (A x.val y.val)).trans ?_
  change _ ≤ 36 * ‖x.val‖ * ‖y.val‖
  linarith only [A_le x.val y.val]

theorem interaction_zero (b : Bool) (x y : Trajectory T) :
    observe (heatTime hT b) (interaction hT b x y) = 0 := by
  apply lp.ext
  funext k
  change readout (heatTime hT b) (duhamel hT b (source b x.val y.val)) k = 0
  rw [readout_apply, duhamel_start, smul_zero]

def system : MildSystem (Trajectory T) :=
  ⟨(seed hT).p, (seed hT).launch, interaction hT false, interaction hT true⟩

theorem bounds : (system hT).RealBounds where
  p_le := (seed hT).size
  seed_le := (seed hT).seed_le
  lip _ _ := (seed hT).launch_lip
  B_le x y := (forward_le hT x y).trans (by gcongr; norm_num)
  A_le x y := (backward_le hT x y).trans (by gcongr; norm_num)

/-- Physical scaling is applied to the forward field only. -/
structure Coupled (ε : ℝ) (W ψ : Trajectory T) : Prop where
  forward : Equation hT false W.val (pressure (B W.val W.val))
  backward : Equation hT true ψ.val (pressure (A W.val ψ.val))
  radial : observe (heatTime hT false) W =
    ε • NormedSpace.normalize (observe (heatTime hT false) ψ)
  floor : 1 ≤ ‖observe (heatTime hT false) ψ‖
  terminal : ∀ k, coeff k ψ.val (heatTime hT true) = detector k
  strain : ‖W‖ ≤ ε * 250
  stress : ‖ψ‖ ≤ 12.4

variable {ε : ℝ} {z : Trajectory T × Trajectory T}

theorem coupled (hε : 0 ≤ ε) (hz : (system hT).InRealBall z)
    (sol : (system hT).Solves ε z) : Coupled hT ε (ε • z.1) z.2 := by
  let c := ‖(seed hT).trace z.2‖⁻¹
  have f : z.1.val = c • linear hT false z.2.val +
      ε • duhamel hT false (B z.1.val z.1.val) := congrArg Subtype.val sol.1
  have a : z.2.val = detectorPath hT + ε • duhamel hT true (A z.1.val z.2.val) :=
    congrArg Subtype.val sol.2
  have norm := (system hT).norm_le_real (bounds hT) hz
  constructor
  · have eq := (((linear_equation hT false z.2.val).smul c).add
      ((duhamel_equation hT false (B z.1.val z.1.val)).smul ε)).smul ε
    rw [← f, smul_zero, zero_add] at eq
    change Equation _ _ (ε • z.1.val) (pressure (B (ε • z.1.val) (ε • z.1.val)))
    simp only [map_smul, LinearMap.smul_apply]
    exact eq
  · have eq := (detector_equation hT).add
      ((duhamel_equation hT true (A z.1.val z.2.val)).smul ε)
    rw [← a, zero_add] at eq
    change Equation _ _ _ (pressure (A (ε • z.1.val) z.2.val))
    rw [map_smul, LinearMap.smul_apply, map_smul]
    exact eq
  · have e : z.1 = (seed hT).launch z.2 + ε • interaction hT false z.1 z.1 := sol.1
    rw [map_smul, e, map_add, map_smul, interaction_zero, smul_zero, add_zero]
    exact congrArg (ε • ·) ((seed hT).launch_initial z.2)
  · exact (seed hT).floor hz.2
  · intro k
    rw [a, map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      duhamel_start, smul_zero, add_zero, detectorPath_terminal]
  · rw [norm_smul, Real.norm_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left norm.1 hε
  · exact norm.2

theorem existsUnique (hε : 0 ≤ ε) (checks : MildSystem.RealChecks ε) :
    ∃! z, (system hT).InRealBall z ∧ (system hT).Solves ε z ∧ Coupled hT ε (ε • z.1) z.2 := by
  obtain ⟨z, ⟨hz, sol⟩, unique⟩ := (system hT).existsUnique_real (bounds hT) hε checks
  exact ⟨z, ⟨hz, sol, coupled hT hε hz sol⟩, fun y hy => unique y ⟨hy.1, hy.2.1⟩⟩

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.seed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.seed

/-- info: 'Navier.Shear.Nonlinear.Fourier.coupled' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.coupled

/-- info: 'Navier.Shear.Nonlinear.Fourier.existsUnique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.existsUnique
