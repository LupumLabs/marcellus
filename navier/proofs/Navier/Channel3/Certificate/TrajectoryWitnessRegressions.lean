import Navier.Channel3.Certificate.TrajectoryHull
import Navier.Channel3.Certificate.TrajectoryFlowRegressions

/-! Independent finite-source controls and complete witness consumers. -/

open Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.TrajectoryWitnessRegressions

open FaceTable PressureGraph SourceRegressions CenteredRegressionEvaluation PressureEvaluation
open WallOperators TrajectoryPath TrajectoryAlgebra TrajectoryPolynomial TrajectoryHull
noncomputable section

abbrev c := CenteredSourceRegressions.spacings
abbrev coefficients := CenteredSourceRegressions.coefficients
abbrev rate := WallFinite.rate

def qControls (t0 t1 t2 : ℚ) (u0 u1 u2 : Nat → ℚ) : Fin 3 → Nat → ℚ :=
  ![(fun f => 2*(t1-t0)*(t2-t1)*u0 f),
    (fun f => (t2-t0)^2*u1 f-(t2-t1)^2*u0 f-(t1-t0)^2*u2 f),
    (fun f => 2*(t1-t0)*(t2-t1)*u2 f)]

def qDerivative (q : ℚ) (v : Fin 3 → Nat → ℚ) : Fin 5 → Nat → ℚ :=
  ![(fun f => 24*q*(v 1 f-v 0 f)),
    (fun f => 18*q*(v 1 f-v 0 f)+6*q*(v 2 f-v 1 f)),
    (fun f => 12*q*(v 1 f-v 0 f)+12*q*(v 2 f-v 1 f)),
    (fun f => 6*q*(v 1 f-v 0 f)+18*q*(v 2 f-v 1 f)),
    (fun f => 24*q*(v 2 f-v 1 f))]

def qElevation (v : Fin 3 → Nat → ℚ) : Fin 5 → Nat → ℚ :=
  ![(fun f => 12*v 0 f), (fun f => 6*(v 0 f+v 1 f)),
    (fun f => 2*(v 0 f+4*v 1 f+v 2 f)), (fun f => 6*(v 1 f+v 2 f)), (fun f => 12*v 2 f)]

def qConvectionControls (grid : ChannelLayout3) (v : Fin 3 → Nat → ℚ) : Fin 5 → Nat → ℚ :=
  let b := Regressions.qB grid coefficients
  ![(fun f => 12*b (v 0) (v 0) f), (fun f => 6*(b (v 0) (v 1) f+b (v 1) (v 0) f)),
    (fun f => 2*(b (v 0) (v 2) f+4*b (v 1) (v 1) f+b (v 2) (v 0) f)),
    (fun f => 6*(b (v 1) (v 2) f+b (v 2) (v 1) f)), (fun f => 12*b (v 2) (v 2) f)]

def qLinear (grid : ChannelLayout3) (v p : Fin 3 → Nat → ℚ) : Fin 3 → Nat → ℚ :=
  fun i f => WallFinite.qPositive grid WallFinite.qRate (v i) f+qGradient grid coefficients (p i) f

def qResidualControls (grid : ChannelLayout3) (h q : ℚ) (v p : Fin 3 → Nat → ℚ) : Fin 5 → Nat → ℚ :=
  fun i f => qDerivative q v i f+h*q*qElevation (qLinear grid v p) i f+h*qConvectionControls grid v i f

theorem controls_cast (grid : ChannelLayout3) (t0 t1 t2 : ℚ) (u0 u1 u2 : Nat → ℚ) (i : Fin 3) :
    controls (t0 : ℝ) (t1 : ℝ) (t2 : ℝ) (lift grid u0) (lift grid u1) (lift grid u2) i =
      lift grid (qControls t0 t1 t2 u0 u1 u2 i) := by
  fin_cases i <;> funext face <;>
    simp [controls, qControls, lift, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow]

theorem residual_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (h q : ℚ) (v p : Fin 3 → Nat → ℚ) (i : Fin 5) :
    residualControls grid admitted c rate (h : ℝ) (q : ℝ) (fun j => lift grid (v j)) (fun j => pressureLift grid (p j)) i =
      lift grid (qResidualControls grid h q v p i) := by
  fin_cases i <;> funext face <;>
    simp [residualControls, derivativeControls, elevation, convectionControls, linearControls,
      qResidualControls, qDerivative, qElevation, qConvectionControls, qLinear,
      WallRegressions.positive_cast _ _ _ _ WallFinite.rate_exact,
      gradientMap, gradient_cast _ _ _ _ CenteredSourceRegressions.coefficients_exact,
      Regressions.B_cast _ _ _ _ CenteredSourceRegressions.coefficients_exact,
      lift, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_mul] <;> ring

abbrev grid := TrajectoryFlowRegressions.flowGrid
abbrev admitted := TrajectoryFlowRegressions.flowAdmitted
abbrev positive := TrajectoryFlowRegressions.flowPositive
abbrev mode := TrajectoryFlowRegressions.mode

def one (f : Nat) : ℚ := WallFinite.uniformX grid f
def middle (f : Nat) : ℚ := 227/256*one f
def last (f : Nat) : ℚ := 9/16*one f

def control := qControls 0 (1/256) (1/64) one middle last
def pressure (_ : Fin 3) (_ : Nat) : ℚ := 0

def q : ℚ := 2*(1/256)*(1/64-1/256)
def K : ℚ := 12*(1/64)*q^2

theorem consumer_numbers :
    (∀ i : Fin 3, qFaceSquared grid (control i) ≤ q^2*4^2) ∧
    (∀ i : Fin 5, qFaceSquared grid (qResidualControls grid (1/64) q control pressure i) ≤ K^2*48^2) ∧
    (∀ i : Fin 3, ∀ cell : Cells grid, qDivergence grid coefficients (control i) cell.val = 0) ∧
    qResidualControls grid (1/64) q control pressure 4 0 = -131/12*K ∧ q>0 ∧ K>0 := by
  decide +kernel

def samples : Fin 3 → Field grid := ![lift grid one,lift grid middle,lift grid last]

theorem actual_controls (i : Fin 3) : controls (0 : ℝ) (1/256) (1/64) (samples 0) (samples 1) (samples 2) i = lift grid (control i) := by
  simpa [samples, control] using controls_cast grid 0 (1/256) (1/64) one middle last i

theorem actual_pressure : controls (0 : ℝ) (1/256) (1/64) (0 : Cells grid → ℝ) 0 0 =
    fun i => pressureLift grid (pressure i) := by
  funext i cell
  fin_cases i <;> simp [controls, pressure, pressureLift]

theorem actual_denominators : denominator (0 : ℝ) (1/256) (1/64) = (q : ℝ) ∧
    residualDenominator (0 : ℝ) (1/256) (1/64) = (K : ℝ) := by norm_num [denominator,residualDenominator,q,K]

theorem actual_raw_controls (i : Fin 5) :
    squaredNorm grid (residualControls grid admitted c rate (1/64) (denominator 0 (1/256) (1/64))
      (controls 0 (1/256) (1/64) (samples 0) (samples 1) (samples 2))
      (controls 0 (1/256) (1/64) (0 : Cells grid → ℝ) 0 0) i) ≤ residualDenominator (0 : ℝ) (1/256) (1/64)^2*48^2 := by
  have rc := residual_cast grid admitted (1/64) q control pressure i
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at rc
  rw [funext actual_controls, actual_pressure, actual_denominators.1, actual_denominators.2,
    rc, squaredNorm, face_squared_cast]
  exact_mod_cast consumer_numbers.2.1 i

theorem actual_velocity_controls (i : Fin 3) :
    squaredNorm grid (controls (0 : ℝ) (1/256) (1/64) (samples 0) (samples 1) (samples 2) i) ≤
      denominator (0 : ℝ) (1/256) (1/64)^2*4^2 := by
  rw [actual_controls, actual_denominators.1, squaredNorm, face_squared_cast]
  exact_mod_cast consumer_numbers.1 i

theorem actual_divergence_controls (i : Fin 3) :
    Navier.Semantics.PressureBounds.squareSum (divergenceMap grid admitted c
      (controls (0 : ℝ) (1/256) (1/64) (samples 0) (samples 1) (samples 2) i)) ≤
      denominator (0 : ℝ) (1/256) (1/64)^2*PressureGap.ell grid c*0^2 := by
  apply divergence_lower_gap grid admitted c 1 (denominator 0 (1/256) (1/64)) 0 (by norm_num)
  · norm_num [grid, TrajectoryFlowRegressions.flowGrid, thinOne, nx, nz, component, triple, Aeneas.Std.Array.make, c, CenteredSourceRegressions.spacings]
  · norm_num [grid, TrajectoryFlowRegressions.flowGrid, thinOne, nx, nz, component, triple, Aeneas.Std.Array.make, c, CenteredSourceRegressions.spacings]
  · intro thick
    norm_num [grid, TrajectoryFlowRegressions.flowGrid, thinOne, ny, component, triple, Aeneas.Std.Array.make] at thick
  · have zero : divergenceMap grid admitted c (lift grid (control i)) = 0 := by
      funext cell
      change (FaceTable.model grid admitted c).divergence _ _ = 0
      rw [divergence_cast _ _ _ _ CenteredSourceRegressions.coefficients_exact, consumer_numbers.2.2.1 i cell]
      norm_num
    rw [actual_controls, zero]
    simp [Navier.Semantics.PressureBounds.squareSum]

theorem control_uniform (i : Fin 3) : lift grid (control i) =
    uniformTangential grid admitted ((![q,37/48*q,9/16*q] : Fin 3 → ℚ) i : ℝ) 0 := by
  rw [← TrajectoryFlowRegressions.mode_uniform]
  fin_cases i <;> funext face <;>
    norm_num [control, qControls, one, middle, last, q, lift, TrajectoryFlowRegressions.mode,
      Pi.smul_apply, smul_eq_mul, Rat.cast_mul] <;> ring

theorem actual_strain_controls (i : Fin 3) (row : Faces grid) :
    streamingPenalty grid admitted c (controls (0 : ℝ) (1/256) (1/64) (samples 0) (samples 1) (samples 2) i) row ≤
      denominator (0 : ℝ) (1/256) (1/64)*0 := by
  rw [actual_controls, control_uniform]
  simp [streamingPenalty, uniform_link_matrix, uniform_strain_matrix, offMass, offPart]

theorem actual_k_bound : 4*activeSquared grid c ≤ (16 : ℝ)^2 := by
  rw [active_formula]
  norm_num [
    grid, TrajectoryFlowRegressions.flowGrid, thinOne, ny, component, triple, Aeneas.Std.Array.make,
    c, CenteredSourceRegressions.spacings]

def bounds := quadraticBounds grid admitted c positive rate 0 (1/256) (1/64)
  (samples 0) (samples 1) (samples 2) 0 0 0 (by norm_num) (by norm_num)
  48 4 0 0 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  actual_k_bound (by simpa only [sub_zero] using actual_raw_controls) actual_velocity_controls actual_divergence_controls actual_strain_controls

theorem full_consumer : ∀ t ∈ Set.Icc (0 : ℝ) (1/64), countedNorm grid
    (TrajectorySlab.error grid admitted c positive (TrajectoryFlowRegressions.decaying 0)
      (TrajectoryPath.quadratic grid 0 (1/256) (1/64) (samples 0) (samples 1) (samples 2)) t) ≤
      TrajectorySlab.propagate 0 (-28) 48 t := by
  have initial : countedNorm grid (TrajectorySlab.error grid admitted c positive
      (TrajectoryFlowRegressions.decaying 0)
      (TrajectoryPath.quadratic grid 0 (1/256) (1/64) (samples 0) (samples 1) (samples 2)) 0) ≤ 0 := by
    rw [TrajectorySlab.error, TrajectorySlab.center, quadratic_start]
    have same : samples 0 = mode := rfl
    simp [same, TrajectoryFlowRegressions.decaying, Projection.P_solenoidal grid admitted c positive mode TrajectoryFlowRegressions.mode_closed, counted_zero]
  have result := TrajectorySlab.slab_radius (TrajectoryFlowRegressions.decaying_reference 0 (1/64))
    (TrajectorySlab.quadratic_curve grid 0 (1/256) (1/64) (samples 0) (samples 1) (samples 2)) bounds 0 initial
  simpa [TrajectorySlab.Bounds.growth, TrajectorySlab.Bounds.eta, TrajectorySlab.Bounds.epsilon,
    bounds, quadraticBounds, WallRegressions.exact_bound_constants.1] using result

theorem knot_numbers :
    qControls 0 (1/4) 1 (fun _ => 0) one (fun _ => 0) 1 0 = 1 ∧
    (2*(1/4)*(1-1/4) : ℚ) = 3/8 ∧ (1/(3/8) : ℚ) = 8/3 ∧ (8/3 : ℚ).den = 3 := by
  decide +kernel

theorem nominal_fraction_is_wrong :
    TrajectoryPath.quadratic grid 0 (1/4) 1 0 mode 0 (1/4) = mode ∧
    TrajectoryPath.quadratic grid 0 (1/3) 1 0 mode 0 (1/4) ⟨0,by decide⟩ = 27/32 ∧
    mode ⟨0,by decide⟩ = 1 := by
  have value : mode ⟨0,by decide⟩ = 1 := by
    change (WallFinite.uniformX grid 0 : ℝ) = 1
    rw [TrajectoryFlowRegressions.thin_numbers.2.2.2.2.2.2]
    norm_num
  refine ⟨quadratic_middle grid 0 (1/4) 1 0 mode 0 (by norm_num) (by norm_num), ?_, value⟩
  norm_num [TrajectoryPath.quadratic, lagrange1, lagrange2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, value]

abbrev cubicGrid := TrajectoryRegressions.cubicGrid
abbrev cubicAdmitted := TrajectoryRegressions.cubicAdmitted
abbrev cubicC := TrajectoryRegressions.cubicC
abbrev cubicCoefficients := TrajectoryRegressions.cubicCoefficients
abbrev direction := TrajectoryRegressions.cubicDirection

def bump (s : ℚ) (f : Nat) : ℚ := 4*s*(1-s)*direction f

theorem bump_numbers :
    qConvection cubicGrid cubicCoefficients (bump 0) 0 = 0 ∧
    qConvection cubicGrid cubicCoefficients (bump 1) 0 = 0 ∧
    qConvection cubicGrid cubicCoefficients (bump (1/2)) 0 = 1 := by
  decide +kernel

def peakControls : Fin 5 → Unit → ℝ := fun i _ => if i.val=2 then 8/3 else 0

theorem split_control_numbers :
    peakControls 2 () = 8/3 ∧
    (∀ i : Fin 5, left4 peakControls i () ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ i : Fin 5, right4 peakControls i () ∈ Set.Icc (0 : ℝ) 1) := by
  refine ⟨by norm_num [peakControls], ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [left4,peakControls]
  · intro i
    fin_cases i <;> norm_num [right4,peakControls]

theorem split_tightening (s : ℝ) (inside : s ∈ Set.Icc (0 : ℝ) 1) :
    eval4 peakControls s ()^2 ≤ 1 := by
  have squareBound (a : ℝ) (h : a ∈ Set.Icc (0 : ℝ) 1) : a^2≤1 := by
    nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
  have bound := split4_squared peakControls s 1 inside
    (by intro i; simpa only [Fintype.sum_unique] using squareBound _ (split_control_numbers.2.1 i))
    (by intro i; simpa only [Fintype.sum_unique] using squareBound _ (split_control_numbers.2.2 i))
  simpa only [Fintype.sum_unique] using bound

theorem source_peak_between_nodes :
    CenteredTransport.convection cubicGrid cubicAdmitted cubicC (lift cubicGrid (bump 0)) ⟨0,by decide⟩ = 0 ∧
    CenteredTransport.convection cubicGrid cubicAdmitted cubicC (lift cubicGrid (bump 1)) ⟨0,by decide⟩ = 0 ∧
    CenteredTransport.convection cubicGrid cubicAdmitted cubicC (lift cubicGrid (bump (1/2))) ⟨0,by decide⟩ = 1 := by
  rw [convection_cast _ _ _ _ CenteredCutRegressions.coefficients_exact,
    convection_cast _ _ _ _ CenteredCutRegressions.coefficients_exact,
    convection_cast _ _ _ _ CenteredCutRegressions.coefficients_exact,
    bump_numbers.1, bump_numbers.2.1, bump_numbers.2.2]
  norm_num

theorem source_peak_polynomial (s : ℝ) :
    CenteredTransport.convection cubicGrid cubicAdmitted cubicC
      ((4*s*(1-s)) • lift cubicGrid direction) ⟨0,by decide⟩ = eval4 peakControls s () := by
  rw [TrajectoryFlowRegressions.scaled_convection]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [TrajectoryRegressions.cubic_cancellation.2.2,eval4_expand]
  norm_num [peakControls,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem source_split_tightening (s : ℝ) (inside : s ∈ Set.Icc (0 : ℝ) 1) :
    (CenteredTransport.convection cubicGrid cubicAdmitted cubicC
      ((4*s*(1-s)) • lift cubicGrid direction) ⟨0,by decide⟩)^2 ≤ 1 := by
  rw [source_peak_polynomial]
  exact split_tightening s inside

theorem nine_cross_terms : ∀ component direction : Fin 3,
    let record := CenteredCoordinates.description noncubicLayout
      (BoundsRegressions.origin component).val (SourceBridge.axisOf direction) true
    Regressions.value Regressions.firstIndex Regressions.secondIndex record +
      Regressions.value Regressions.secondIndex Regressions.firstIndex record > 0 := by
  decide +kernel

theorem both_normal_cuts (forward : Bool) :
    CenteredCoordinates.description thinTwo 30 .Y forward = .normalCut forward 30 ∧
      Regressions.value Regressions.normalTwo Regressions.normalThree
        (CenteredCoordinates.description thinTwo 30 .Y forward) = 3/2 := by
  cases forward <;> decide +kernel

abbrev repairGrid := TrajectoryRegressions.repairGrid
abbrev repairAdmitted := TrajectoryRegressions.repairAdmitted
abbrev pressurePoint := TrajectoryRegressions.pointPressure
abbrev gradientDirection := TrajectoryRegressions.gradientDirection

def g := gradientMap repairGrid repairAdmitted c (pressureLift repairGrid pressurePoint)

theorem pressure_numbers :
    qFaceSquared repairGrid gradientDirection = 67 ∧
    qDivergence repairGrid coefficients gradientDirection 0 = -67 ∧
    qWork repairGrid WallFinite.counter (WallFinite.qPositive repairGrid WallFinite.qRate gradientDirection) = -84 := by
  decide +kernel

theorem pressure_g_squared : squaredNorm repairGrid g = 67 := by
  have cast : g = lift repairGrid gradientDirection := funext
    (gradient_cast repairGrid repairAdmitted c coefficients CenteredSourceRegressions.coefficients_exact pressurePoint)
  rw [cast, squaredNorm, face_squared_cast, pressure_numbers.1]
  norm_num

theorem pressure_cancellation :
    squaredNorm repairGrid (rawResidual repairGrid repairAdmitted c rate 0 (-g) 0) = 67 ∧
    rawResidual repairGrid repairAdmitted c rate 0 (-g) (-gradientMap repairGrid repairAdmitted c (pressureLift repairGrid pressurePoint)) = 0 ∧
    pair repairGrid (lift repairGrid WallFinite.counter) (viscousMap repairGrid repairAdmitted rate g) = -84 := by
  have zero : CenteredTransport.convection repairGrid repairAdmitted c 0 = 0 := by
    simpa only [zero_smul, zero_mul] using TrajectoryFlowRegressions.scaled_convection repairGrid repairAdmitted c 0 g
  refine ⟨?_, ?_, ?_⟩
  · simp only [rawResidual, map_zero, zero, add_zero, sub_zero]
    simpa only [squaredNorm, Pi.neg_apply, neg_sq] using pressure_g_squared
  · simp only [rawResidual, map_zero, zero, add_zero, g, sub_self]
  · have negative := TrajectoryRegressions.viscous_repair_sign.1
    rw [TrajectoryAlgebra.pair_neg_right] at negative
    change -pair repairGrid (lift repairGrid WallFinite.counter) (viscousMap repairGrid repairAdmitted rate g) = 84 at negative
    linarith

theorem pressure_lift_is_retained :
    divergenceMap repairGrid repairAdmitted c ((-1/64 : ℝ) • g) ⟨0,by decide⟩ = 67/64 := by
  rw [map_smul]
  have value := TrajectoryRegressions.viscous_repair_sign.2
  change divergenceMap repairGrid repairAdmitted c g ⟨0,by decide⟩ = -67 at value
  change (-1/64 : ℝ)*(divergenceMap repairGrid repairAdmitted c g ⟨0,by decide⟩) = _
  rw [value]
  norm_num

theorem end_sample : samples 2 = (9/16 : ℝ) • mode := by
  funext face
  simp [samples,last,one,lift,TrajectoryFlowRegressions.mode,Pi.smul_apply,smul_eq_mul,Rat.cast_mul]

theorem mode_scale_squared (a : ℝ) : squaredNorm grid (a • mode) = 15*a^2 := by
  rw [← counted_squared, counted_smul, mul_pow, sq_abs, counted_squared, TrajectoryFlowRegressions.mode_squared]
  ring

theorem affine_residual_control_values (i : Fin 3) :
    affineResidualControls grid admitted c rate (1/64) (samples 0) (samples 2) 0 0 i =
      ((1/32 : ℝ)*(![0,-49/8,-49/4] : Fin 3 → ℝ) i) • mode := by
  have bzero : B grid admitted c mode mode = 0 := by rw [self_eq,TrajectoryFlowRegressions.mode_convection]
  have first : samples 0 = mode := rfl
  rw [first,end_sample]
  fin_cases i <;> funext face <;>
    norm_num [affineResidualControls,map_smul,map_zero,smul_left,smul_right,bzero,
      TrajectoryFlowRegressions.mode_viscous,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,Pi.neg_apply,Pi.zero_apply,smul_eq_mul] <;> ring

theorem affine_raw_controls (i : Fin 3) :
    squaredNorm grid (affineResidualControls grid admitted c rate (1/64) (samples 0) (samples 2) 0 0 i) ≤
      (2*(1/64 : ℝ))^2*48^2 := by
  rw [affine_residual_control_values,mode_scale_squared]
  fin_cases i <;> norm_num

def affine_bounds := affineBounds grid admitted c positive rate 0 (1/64) (samples 0) (samples 2) 0 0 (by norm_num)
  48 4 0 0 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) actual_k_bound
  (by simpa only [sub_zero] using affine_raw_controls)
  (by change squaredNorm grid mode ≤ 4^2; rw [TrajectoryFlowRegressions.mode_squared]; norm_num)
  (by rw [end_sample,mode_scale_squared]; norm_num)
  (by have zero : divergenceMap grid admitted c (samples 0) = 0 := funext TrajectoryFlowRegressions.mode_closed
      rw [zero]; simp [Navier.Semantics.PressureBounds.squareSum])
  (by have zero : divergenceMap grid admitted c (samples 2) = 0 := by
        rw [end_sample]; exact funext (TrajectoryFlowRegressions.scaled_mode_closed _)
      rw [zero]; simp [Navier.Semantics.PressureBounds.squareSum])
  (by intro row
      have first : samples 0 = mode := rfl
      rw [first,show mode = uniformTangential grid admitted 1 0 by simpa only [one_smul] using TrajectoryFlowRegressions.mode_uniform 1]
      simp [streamingPenalty,uniform_link_matrix,uniform_strain_matrix,offMass,offPart])
  (by intro row
      rw [end_sample,TrajectoryFlowRegressions.mode_uniform]
      simp [streamingPenalty,uniform_link_matrix,uniform_strain_matrix,offMass,offPart])

theorem full_affine_consumer : ∀ t ∈ Set.Icc (0 : ℝ) (1/64), countedNorm grid
    (TrajectorySlab.error grid admitted c positive (TrajectoryFlowRegressions.decaying 0)
      (affine grid 0 (1/64) (samples 0) (samples 2)) t) ≤ TrajectorySlab.propagate 0 (-28) 48 t := by
  have initial : countedNorm grid (TrajectorySlab.error grid admitted c positive (TrajectoryFlowRegressions.decaying 0)
      (affine grid 0 (1/64) (samples 0) (samples 2)) 0) ≤ 0 := by
    rw [TrajectorySlab.error,TrajectorySlab.center,affine_start]
    have same : samples 0 = mode := rfl
    simp [same,TrajectoryFlowRegressions.decaying,Projection.P_solenoidal grid admitted c positive mode TrajectoryFlowRegressions.mode_closed,counted_zero]
  have result := TrajectorySlab.slab_radius (TrajectoryFlowRegressions.decaying_reference 0 (1/64))
    (TrajectorySlab.affine_curve grid 0 (1/64) (samples 0) (samples 2)) affine_bounds 0 initial
  simpa [TrajectorySlab.Bounds.growth,TrajectorySlab.Bounds.eta,TrajectorySlab.Bounds.epsilon,
    affine_bounds,affineBounds,WallRegressions.exact_bound_constants.1] using result

theorem pressure_path (t : ℝ) :
    rawResidual repairGrid repairAdmitted c rate ((-t) • g) (-g)
        (-gradientMap repairGrid repairAdmitted c (pressureLift repairGrid pressurePoint)) =
      (-t) • viscousMap repairGrid repairAdmitted rate g + t^2 • CenteredTransport.convection repairGrid repairAdmitted c g := by
  rw [rawResidual,map_smul,TrajectoryFlowRegressions.scaled_convection]
  funext face
  simp only [g,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem projected_pressure_path (t : ℝ) :
    Projection.P repairGrid repairAdmitted c positive ((-t) • g) = 0 := by
  rw [map_smul,show Projection.P repairGrid repairAdmitted c positive g = 0 from
    StageResidual.P_gradient repairGrid repairAdmitted c positive _,smul_zero]

theorem uncompensated_witness_stagnates (h R : ℝ) (duration : 0≤h)
    (bound : ∀ t ∈ Set.Icc (0 : ℝ) h,
      countedNorm repairGrid (rawResidual repairGrid repairAdmitted c rate ((-t) • g) (-g) 0) ≤ R) :
    Real.sqrt 67 ≤ R := by
  have at_zero := bound 0 ⟨le_rfl,duration⟩
  simp only [neg_zero,zero_smul] at at_zero
  have norm : countedNorm repairGrid (rawResidual repairGrid repairAdmitted c rate 0 (-g) 0) = Real.sqrt 67 := by
    rw [countedNorm,pressure_cancellation.1]
  rwa [norm] at at_zero

theorem curvature_numbers :
    (middle 0-one 0)/(1/256) = (-29 : ℚ) ∧
    (last 0-middle 0)/(3/256) = (-83/3 : ℚ) ∧ (-29 : ℚ) ≠ -83/3 := by
  decide +kernel

theorem unequal_secants :
    (samples 1 ⟨0,by decide⟩-samples 0 ⟨0,by decide⟩)/(1/256 : ℝ) ≠
      (samples 2 ⟨0,by decide⟩-samples 1 ⟨0,by decide⟩)/(3/256 : ℝ) := by
  change ((middle 0 : ℝ)-(one 0 : ℝ))/(1/256 : ℝ) ≠ ((last 0 : ℝ)-(middle 0 : ℝ))/(3/256 : ℝ)
  have first_real := congrArg (fun value : ℚ => (value : ℝ)) curvature_numbers.1
  have last_real := congrArg (fun value : ℚ => (value : ℝ)) curvature_numbers.2.1
  norm_num only [Rat.cast_sub,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one] at first_real last_real
  rw [first_real,last_real]
  norm_num

end
end Navier.Channel3.Certificate.TrajectoryWitnessRegressions
