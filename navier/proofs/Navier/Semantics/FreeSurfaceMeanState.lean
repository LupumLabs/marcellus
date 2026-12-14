import Navier.Semantics.FreeSurfaceHilbert
import Navier.Semantics.FreeSurfaceHilbertWeakEnergy
import Navier.Semantics.FreeSurfaceImplicitHilbertStep

/-! The horizontal mean on the normalized 2π torus. The two coordinates are
Cartesian velocity components, not Fourier phases. Body force and kinematic
input are zero in this fixed-volume model. No pressure endpoint is asserted. -/

namespace Navier.Semantics.FreeSurfaceMeanState

open Set Filter MeasureTheory FreeSurfacePhysical FreeSurfacePrimitive FreeSurfaceVertical
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev Point := PositivePoint
abbrev Cartesian := PiLp 2 (fun _ : Fin 2 => ℝ)
abbrev Data := PiLp 2 (fun _ : Fin 2 => L2)
/-- Mass-weighted Cartesian horizontal velocities. L² entry has no bottom trace. -/
abbrev H (_p : Point) := Data
/-- Dissipation-weighted y derivatives; the primitive enforces the bottom condition. -/
abbrev V (_p : Point) := Data
abbrev W (p : Point) := V p

def velocityScale (p : Point) : ℝ := Real.sqrt (p.1.density * p.1.depth)
def derivativeScale (p : Point) : ℝ := Real.sqrt (p.1.depth / p.1.viscosity)
def heightScale (p : Point) : ℝ := Real.sqrt (p.1.density * p.1.gravity)

theorem velocityScale_pos (p : Point) : 0 < velocityScale p :=
  Real.sqrt_pos.2 (mul_pos p.2.density p.2.depth)
theorem derivativeScale_pos (p : Point) : 0 < derivativeScale p :=
  Real.sqrt_pos.2 (div_pos p.2.depth p.2.viscosity)
theorem heightScale_pos (p : Point) : 0 < heightScale p :=
  Real.sqrt_pos.2 (mul_pos p.2.density p.2.gravity)

theorem velocityScale_sq (p : Point) : velocityScale p ^ 2 = p.1.density * p.1.depth :=
  Real.sq_sqrt (mul_pos p.2.density p.2.depth).le
theorem derivativeScale_sq (p : Point) : derivativeScale p ^ 2 = p.1.depth / p.1.viscosity :=
  Real.sq_sqrt (div_pos p.2.depth p.2.viscosity).le
theorem heightScale_sq (p : Point) : heightScale p ^ 2 = p.1.density * p.1.gravity :=
  Real.sq_sqrt (mul_pos p.2.density p.2.gravity).le

def stateInclusion (p : Point) : W p →L[ℝ] H p :=
  (velocityScale p * derivativeScale p) • FreeSurfaceHilbert.primitiveData

theorem stateInclusion_apply (p : Point) (d : W p) (i : Fin 2) :
    stateInclusion p d i = (velocityScale p * derivativeScale p) • K (d i) := rfl

theorem stateInclusion_injective (p : Point) : Function.Injective (stateInclusion p) := by
  intro x y same
  apply FreeSurfaceHilbert.primitiveData_injective
  have cancelled := congrArg (fun z : Data => (velocityScale p * derivativeScale p)⁻¹ • z) same
  simpa only [stateInclusion, smul_apply, smul_smul,
    inv_mul_cancel₀ (mul_pos (velocityScale_pos p) (derivativeScale_pos p)).ne', one_smul] using cancelled

theorem stateInclusion_dense (p : Point) : DenseRange (stateInclusion p) := by
  let c := velocityScale p * derivativeScale p
  have nonzero : c ≠ 0 := (mul_pos (velocityScale_pos p) (derivativeScale_pos p)).ne'
  have onto : Function.Surjective (fun x : Data => c • x) := by
    intro x
    exact ⟨c⁻¹ • x, by change c • (c⁻¹ • x) = x; rw [smul_smul, mul_inv_cancel₀ nonzero, one_smul]⟩
  exact onto.denseRange.comp FreeSurfaceHilbert.primitiveData_dense (by fun_prop)

def formVelocity (p : Point) : W p →L[ℝ] V p := ContinuousLinearMap.id ℝ (V p)
def coupledForm (p : Point) : W p →L[ℝ] StrongDual ℝ (W p) :=
  (InnerProductSpace.toDual ℝ (W p)).toContinuousLinearEquiv.toContinuousLinearMap

theorem coupledForm_apply (p : Point) (u v : W p) : coupledForm p u v = inner ℝ u v := rfl
theorem coupledForm_self (p : Point) (u : W p) :
    coupledForm p u u = ‖formVelocity p u‖ ^ 2 := real_inner_self_eq_norm_sq u

theorem shifted (p : Point) (u : W p) :
    ‖u‖ ^ 2 ≤ ‖formVelocity p u‖ ^ 2 + ‖stateInclusion p u‖ ^ 2 :=
  le_add_of_nonneg_right (sq_nonneg _)

def pivot (p : Point) : H p →L[ℝ] StrongDual ℝ (W p) :=
  FreeSurfaceHilbertTimeRegularization.pivot (stateInclusion p)
def momentumInsert (p : Point) : StrongDual ℝ (V p) →L[ℝ] StrongDual ℝ (W p) :=
  FreeSurfaceImplicitHilbertStep.momentum (formVelocity p)

theorem pivot_apply (p : Point) (x : H p) (w : W p) :
    pivot p x w = inner ℝ x (stateInclusion p w) := rfl

theorem pivot_injective (p : Point) : Function.Injective (pivot p) := by
  intro x y same
  have evaluations : (fun z : H p => inner ℝ x z) = (fun z => inner ℝ y z) :=
    (stateInclusion_dense p).equalizer (by fun_prop) (by fun_prop) (by
      funext w
      change inner ℝ x (stateInclusion p w) = inner ℝ y (stateInclusion p w)
      simpa only [pivot_apply] using congrArg (fun f : StrongDual ℝ (W p) => f w) same)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left, congrFun evaluations (x - y), sub_self]

theorem momentumInsert_norm_le (p : Point) (f : StrongDual ℝ (V p)) :
    ‖momentumInsert p f‖ ≤ ‖f‖ := le_rfl

def physicalVelocity (p : Point) : H p →L[ℝ] Data :=
  (velocityScale p)⁻¹ • ContinuousLinearMap.id ℝ Data

def formValue (p : Point) (d : W p) (i : Fin 2) (y : ℝ) : ℝ :=
  derivativeScale p * primitive (d i) y

theorem formValue_bottom (p : Point) (d : W p) (i : Fin 2) : formValue p d i 0 = 0 := by
  simp only [formValue, primitive_zero, mul_zero]

/-- All derivative data give actual absolutely continuous bottom-zero representatives. -/
theorem formValue_derivative (p : Point) (d : W p) (i : Fin 2) :
    ∀ᵐ y ∂unitMeasure, HasDerivAt (formValue p d i) (derivativeScale p * d i y) y := by
  filter_upwards [primitive_derivative (d i), zeroExtend_ae (d i)] with y hy hz
  change HasDerivAt (fun z => derivativeScale p * primitive (d i) z) (derivativeScale p * d i y) y
  rw [← hz]
  convert! hy.const_mul (derivativeScale p) using 1

def formPhysicalVelocity (p : Point) : W p →L[ℝ] Data :=
  derivativeScale p • FreeSurfaceHilbert.primitiveData

theorem physicalVelocity_stateInclusion (p : Point) (d : W p) :
    physicalVelocity p (stateInclusion p d) = formPhysicalVelocity p d := by
  change (velocityScale p)⁻¹ • ((velocityScale p * derivativeScale p) •
    FreeSurfaceHilbert.primitiveData d) = derivativeScale p • FreeSurfaceHilbert.primitiveData d
  rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ (velocityScale_pos p).ne', one_mul]

theorem formPhysicalVelocity_ae (p : Point) (d : W p) (i : Fin 2) :
    (formPhysicalVelocity p d i) =ᵐ[unitMeasure] formValue p d i := by
  filter_upwards [K_coe (d i), Lp.coeFn_smul (derivativeScale p) (K (d i))] with y hy hz
  change (derivativeScale p • K (d i)) y = _
  rw [hz]
  change derivativeScale p * (K (d i)) y = derivativeScale p * primitive (d i) y
  rw [hy]

/-- The weak kinetic carrier has exactly the normalized physical mass. -/
theorem form_mass_energy (p : Point) (d : W p) :
    ‖stateInclusion p d‖ ^ 2 = p.1.density * p.1.depth * ‖formPhysicalVelocity p d‖ ^ 2 := by
  have identity : stateInclusion p d = velocityScale p • formPhysicalVelocity p d := by
    change (velocityScale p * derivativeScale p) • FreeSurfaceHilbert.primitiveData d =
      velocityScale p • (derivativeScale p • FreeSurfaceHilbert.primitiveData d)
    rw [smul_smul]
  rw [identity, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, velocityScale_sq]

/-- μ∫|∂z v_h|² dz equals the derivative-coordinate squared norm. -/
theorem form_physical_dissipation (p : Point) (d : W p) :
    (p.1.viscosity / p.1.depth) * ‖derivativeScale p • d‖ ^ 2 = ‖d‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, derivativeScale_sq]
  field_simp [p.2.viscosity.ne', p.2.depth.ne']

def top (p : Point) : V p →L[ℝ] Cartesian :=
  derivativeScale p • ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => trace.comp (PiLp.proj 2 (fun _ : Fin 2 => L2) i)))

theorem top_apply (p : Point) (d : V p) (i : Fin 2) :
    top p d i = derivativeScale p * trace (d i) := rfl

theorem top_eq_formValue (p : Point) (d : W p) (i : Fin 2) :
    top p d i = formValue p d i 1 := by rw [top_apply, formValue, trace_primitive]

theorem top_norm_sq (p : Point) (d : V p) :
    ‖top p d‖ ^ 2 ≤ (p.1.depth / p.1.viscosity) * ‖d‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [top_apply, Real.norm_eq_abs, sq_abs, mul_pow, derivativeScale_sq]
  have traceSq : trace (d i) ^ 2 ≤ ‖d i‖ ^ 2 := by
    have squared := (sq_le_sq₀ (abs_nonneg (trace (d i))) (norm_nonneg (d i))).mpr (trace_bound (d i))
    simpa only [sq_abs] using squared
  exact mul_le_mul_of_nonneg_left traceSq (div_pos p.2.depth p.2.viscosity).le

/-- Prescribed Cartesian traction paired with the actual mean top velocity. -/
def tractionLoad (p : Point) : Cartesian →L[ℝ] StrongDual ℝ (V p) :=
  ((ContinuousLinearMap.compL ℝ (V p) Cartesian ℝ).flip (top p)).comp
    (InnerProductSpace.toDual ℝ Cartesian).toContinuousLinearEquiv.toContinuousLinearMap

theorem tractionLoad_apply (p : Point) (τ : Cartesian) (d : V p) :
    tractionLoad p τ d = inner ℝ τ (top p d) := rfl

theorem tractionLoad_norm_sq (p : Point) (τ : Cartesian) :
    ‖tractionLoad p τ‖ ^ 2 ≤ (p.1.depth / p.1.viscosity) * ‖τ‖ ^ 2 := by
  have bound : ‖tractionLoad p τ‖ ≤ derivativeScale p * ‖τ‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (derivativeScale_pos p).le (norm_nonneg _))
    intro d
    rw [tractionLoad_apply]
    have topBound : ‖top p d‖ ≤ derivativeScale p * ‖d‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (derivativeScale_pos p).le (norm_nonneg _))).mp
      rw [mul_pow, derivativeScale_sq]
      exact top_norm_sq p d
    exact (norm_inner_le_norm _ _).trans (by nlinarith [norm_nonneg τ, norm_nonneg d])
  have squared := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (derivativeScale_pos p).le (norm_nonneg _))).mpr bound
  simpa only [mul_pow, derivativeScale_sq, mul_comm] using squared

abbrev StateComponent (_p : Point) : Bool → Type
  | false => Data
  | true => ℝ
instance stateComponentNormedAddCommGroup (p : Point) (b : Bool) :
    NormedAddCommGroup (StateComponent p b) := by cases b <;> infer_instance
instance stateComponentInnerProductSpace (p : Point) (b : Bool) :
    InnerProductSpace ℝ (StateComponent p b) := by cases b <;> infer_instance
instance stateComponentCompleteSpace (p : Point) (b : Bool) :
    CompleteSpace (StateComponent p b) := by cases b <;> infer_instance

abbrev State (p : Point) := PiLp 2 (StateComponent p)

def velocity (p : Point) : State p →L[ℝ] H p := PiLp.proj 2 (StateComponent p) false
def heightEnergy (p : Point) : State p →L[ℝ] ℝ := PiLp.proj 2 (StateComponent p) true
def physicalHeight (p : Point) : State p →L[ℝ] ℝ := (heightScale p)⁻¹ • heightEnergy p

def state (p : Point) (u : H p) (z : ℝ) : State p :=
  WithLp.toLp 2 (fun | false => u | true => z)
def encodeState (p : Point) (v : Data) (m : ℝ) : State p :=
  state p (velocityScale p • v) (heightScale p * m)

theorem state_norm_sq (p : Point) (x : State p) :
    ‖x‖ ^ 2 = ‖velocity p x‖ ^ 2 + |heightEnergy p x| ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_bool]
  exact add_comm _ _

theorem encodeState_physicalHeight (p : Point) (v : Data) (m : ℝ) :
    physicalHeight p (encodeState p v m) = m := by
  change (heightScale p)⁻¹ * (heightScale p * m) = m
  rw [← mul_assoc, inv_mul_cancel₀ (heightScale_pos p).ne', one_mul]

theorem encodeState_energy (p : Point) (v : Data) (m : ℝ) :
    ‖encodeState p v m‖ ^ 2 = p.1.density * p.1.depth * ‖v‖ ^ 2 +
      p.1.density * p.1.gravity * m ^ 2 := by
  rw [state_norm_sq]
  change ‖velocityScale p • v‖ ^ 2 + |heightScale p * m| ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, velocityScale_sq,
    sq_abs, mul_pow, heightScale_sq]

/-- Normal load is retained independently of the zero normal velocity work. -/
structure Input (p : Point) (a b : ℝ) where
  tangential : ℝ → Cartesian
  normal : ℝ → ℝ
  tangential_memL2 : MemLp tangential 2 (timeMeasure a b)
  normal_memL2 : MemLp normal 2 (timeMeasure a b)

def volumeForce (_p : Point) (_a _b : ℝ) : ℝ → Fin 3 → L2 := fun _ _ => 0
def kinematicRate (_p : Point) (_a _b : ℝ) : ℝ → ℝ := fun _ => 0
def normalVelocity (_p : Point) : ℝ → ℝ := fun _ => 0

/-- An a.e. representative, not an endpoint pressure trace. -/
def pressure {p : Point} {a b : ℝ} (f : Input p a b) (m : ℝ) : ℝ → ℝ :=
  fun t => p.1.density * p.1.gravity * m - f.normal t

theorem pressure_normal_stress {p : Point} {a b : ℝ} (f : Input p a b) (m : ℝ) :
    (fun t => -pressure f m t + p.1.density * p.1.gravity * m) =ᵐ[timeMeasure a b] f.normal := by
  apply Filter.Eventually.of_forall
  intro t
  simp only [pressure]
  ring

theorem pressure_memL2 {p : Point} {a b : ℝ} (f : Input p a b) (m : ℝ) :
    MemLp (pressure f m) 2 (timeMeasure a b) := (memLp_const _).sub f.normal_memL2

end
end Navier.Semantics.FreeSurfaceMeanState
