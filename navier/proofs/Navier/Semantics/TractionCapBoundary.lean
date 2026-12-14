import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Complete stationary boundary caps for actual-area Cartesian traction.

The effective scalar stress is `b = bζ - P`. Stress acts on the graph normal
`(-p,1)`, while the prescribed Cartesian load carries the surface Jacobian.
The envelope covers every two-component slope in the admitted ball. Sampling
height is immaterial for this stationary scalar-stress specialization.

The measure and slope field are supplied explicitly. These results do not
authenticate an exact graph tube, a gradient, a physical solution or Korn's
inequality, and do not assert invariance of the separated cap under pressure
changes.
-/

namespace Navier.Semantics.TractionCapBoundary

open MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev Horizontal := EuclideanSpace ℝ (Fin 2)
abbrev Cartesian := EuclideanSpace ℝ (Fin 3)

def horizontal (v : Cartesian) : Horizontal := WithLp.toLp 2 ![v 0, v 1]

def normal (p : Horizontal) : Cartesian := WithLp.toLp 2 ![-p 0, -p 1, 1]

def radiusJacobian (r : ℝ) : ℝ := Real.sqrt (1 + r ^ 2)

def jacobian (p : Horizontal) : ℝ := radiusJacobian ‖p‖

def boundary (b : ℝ) (tau : Cartesian) (p : Horizontal) : Cartesian :=
  b • normal p - jacobian p • tau

/-- Scalar stress and a Cartesian load independent of sampled height leave
no height dependence in this boundary vector. -/
def stationaryBoundary (restoring pressure : ℝ) (tau : Cartesian)
    (_height : ℝ) (p : Horizontal) : Cartesian := boundary (restoring - pressure) tau p

def capSquared (M b : ℝ) (tau : Cartesian) : ℝ :=
  (M * |b| + radiusJacobian M * ‖horizontal tau‖) ^ 2 +
    (b - radiusJacobian M * tau 2) ^ 2

theorem radiusJacobian_nonneg (r : ℝ) : 0 ≤ radiusJacobian r := Real.sqrt_nonneg _

theorem radiusJacobian_sq (r : ℝ) : radiusJacobian r ^ 2 = 1 + r ^ 2 := by
  exact Real.sq_sqrt (by positivity)

theorem one_le_radiusJacobian (r : ℝ) : 1 ≤ radiusJacobian r := by
  have square := radiusJacobian_sq r
  have nonnegative := radiusJacobian_nonneg r
  nlinarith [sq_nonneg r]

theorem radiusJacobian_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    radiusJacobian r ≤ radiusJacobian s := by
  apply Real.sqrt_le_sqrt
  nlinarith

theorem cartesian_norm_sq (v : Cartesian) :
    ‖v‖ ^ 2 = ‖horizontal v‖ ^ 2 + v 2 ^ 2 := by
  simp [PiLp.norm_sq_eq_of_L2, horizontal, Fin.sum_univ_succ,
    Real.norm_eq_abs, sq_abs]
  ring

theorem boundary_horizontal (b : ℝ) (tau : Cartesian) (p : Horizontal) :
    horizontal (boundary b tau p) = -(b • p + jacobian p • horizontal tau) := by
  ext i
  fin_cases i <;> simp [horizontal, boundary, normal] <;> ring

theorem boundary_vertical (b : ℝ) (tau : Cartesian) (p : Horizontal) :
    boundary b tau p 2 = b - jacobian p * tau 2 := by
  simp [boundary, normal]

theorem boundary_norm_sq (b : ℝ) (tau : Cartesian) (p : Horizontal) :
    ‖boundary b tau p‖ ^ 2 =
      ‖b • p + jacobian p • horizontal tau‖ ^ 2 +
        (b - jacobian p * tau 2) ^ 2 := by
  rw [cartesian_norm_sq, boundary_horizontal, norm_neg, boundary_vertical]

theorem capSquared_nonneg (M b : ℝ) (tau : Cartesian) : 0 ≤ capSquared M b tau := by
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The cross term is nonnegative and retains horizontal load together with
the effective stress; the vertical component keeps its physical sign. -/
theorem capSquared_expand (M b : ℝ) (tau : Cartesian) :
    capSquared M b tau =
      radiusJacobian M ^ 2 * (b ^ 2 + ‖horizontal tau‖ ^ 2 + tau 2 ^ 2) +
        2 * M * radiusJacobian M * |b| * ‖horizontal tau‖ -
        2 * b * radiusJacobian M * tau 2 := by
  simp only [capSquared, add_sq, sub_sq, mul_pow, sq_abs]
  rw [radiusJacobian_sq]
  ring

theorem capSquared_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (b : ℝ) (tau : Cartesian) : capSquared r b tau ≤ capSquared s b tau := by
  let A := b ^ 2 + ‖horizontal tau‖ ^ 2 + tau 2 ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAb : 0 ≤ A - b * tau 2 := by
    dsimp [A]
    nlinarith [sq_nonneg (b - tau 2), sq_nonneg b, sq_nonneg (tau 2),
      sq_nonneg ‖horizontal tau‖]
  have jacobian_order := radiusJacobian_mono hr hrs
  have bracket : 0 ≤ (radiusJacobian s + radiusJacobian r) * A - 2 * b * tau 2 := by
    have two_le : 2 ≤ radiusJacobian s + radiusJacobian r := by
      linarith [one_le_radiusJacobian r, one_le_radiusJacobian s]
    have lower : 2 * A ≤ (radiusJacobian s + radiusJacobian r) * A :=
      mul_le_mul_of_nonneg_right two_le hA
    linarith
  have product_order : r * radiusJacobian r ≤ s * radiusJacobian s :=
    mul_le_mul hrs jacobian_order (radiusJacobian_nonneg r) (hr.trans hrs)
  have difference : capSquared s b tau - capSquared r b tau =
      (radiusJacobian s - radiusJacobian r) *
        ((radiusJacobian s + radiusJacobian r) * A - 2 * b * tau 2) +
      2 * |b| * ‖horizontal tau‖ * (s * radiusJacobian s - r * radiusJacobian r) := by
    rw [capSquared_expand, capSquared_expand]
    dsimp [A]
    ring
  have nonnegative : 0 ≤ capSquared s b tau - capSquared r b tau := by
    rw [difference]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr jacobian_order) bracket)
      (mul_nonneg (by positivity) (sub_nonneg.mpr product_order))
  linarith

/-- A whole slope-ball bound, without restricting the direction of the exact
slope or imposing any transverse symmetry. -/
theorem boundary_norm_sq_le_cap {M : ℝ} (_hM : 0 ≤ M) (b : ℝ)
    (tau : Cartesian) (p : Horizontal) (hp : ‖p‖ ≤ M) :
    ‖boundary b tau p‖ ^ 2 ≤ capSquared M b tau := by
  have horizontal_bound : ‖b • p + jacobian p • horizontal tau‖ ≤
      |b| * ‖p‖ + jacobian p * ‖horizontal tau‖ := by
    calc
      _ ≤ ‖b • p‖ + ‖jacobian p • horizontal tau‖ := norm_add_le _ _
      _ = _ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, jacobian,
          abs_of_nonneg (radiusJacobian_nonneg ‖p‖)]
  have squared := pow_le_pow_left₀ (norm_nonneg _) horizontal_bound 2
  have own_radius : ‖boundary b tau p‖ ^ 2 ≤ capSquared ‖p‖ b tau := by
    rw [boundary_norm_sq]
    calc
      _ ≤ (|b| * ‖p‖ + jacobian p * ‖horizontal tau‖) ^ 2 +
          (b - jacobian p * tau 2) ^ 2 := add_le_add_left squared _
      _ = _ := by unfold capSquared jacobian; ring
  exact own_radius.trans (capSquared_mono (norm_nonneg p) hp b tau)

theorem stationaryBoundary_height_independent (restoring pressure : ℝ)
    (tau : Cartesian) (first second : ℝ) (p : Horizontal) :
    stationaryBoundary restoring pressure tau first p =
      stationaryBoundary restoring pressure tau second p := rfl

theorem boundary_norm_sq_le_cap_ae {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {M : ℝ} (hM : 0 ≤ M) (b : X → ℝ)
    (tau : X → Cartesian) (slope : X → Horizontal)
    (admitted : ∀ᵐ x ∂μ, ‖slope x‖ ≤ M) :
    ∀ᵐ x ∂μ, ‖boundary (b x) (tau x) (slope x)‖ ^ 2 ≤ capSquared M (b x) (tau x) := by
  filter_upwards [admitted] with x hx
  exact boundary_norm_sq_le_cap hM (b x) (tau x) (slope x) hx

theorem integral_boundary_norm_sq_le_cap {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {M : ℝ} (hM : 0 ≤ M) (b : X → ℝ)
    (tau : X → Cartesian) (slope : X → Horizontal)
    (admitted : ∀ᵐ x ∂μ, ‖slope x‖ ≤ M)
    (boundary_integrable : Integrable (fun x => ‖boundary (b x) (tau x) (slope x)‖ ^ 2) μ)
    (cap_integrable : Integrable (fun x => capSquared M (b x) (tau x)) μ) :
    (∫ x, ‖boundary (b x) (tau x) (slope x)‖ ^ 2 ∂μ) ≤
      ∫ x, capSquared M (b x) (tau x) ∂μ := by
  exact integral_mono_ae boundary_integrable cap_integrable
    (boundary_norm_sq_le_cap_ae hM b tau slope admitted)

/-- One cap covers all admitted slope fields and all sampled heights. For the
physical application `μ` is the declared normalized projected-area measure;
identifying a supplied slope field with an exact graph gradient is separate.
Spatially varying pressure is permitted for this boundary-only estimate; zero
bulk residual is not a conclusion. -/
theorem stationary_all_graphs_cap {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {M G : ℝ} (hM : 0 ≤ M)
    (restoring pressure : X → ℝ) (tau : X → Cartesian)
    (cap_integrable : Integrable (fun x => capSquared M (restoring x - pressure x) (tau x)) μ)
    (cap_bound : (∫ x, capSquared M (restoring x - pressure x) (tau x) ∂μ) ≤ G ^ 2)
    (height : X → ℝ) (slope : X → Horizontal)
    (admitted : ∀ᵐ x ∂μ, ‖slope x‖ ≤ M)
    (boundary_integrable : Integrable
      (fun x => ‖stationaryBoundary (restoring x) (pressure x) (tau x) (height x) (slope x)‖ ^ 2) μ) :
    (∫ x, ‖stationaryBoundary (restoring x) (pressure x) (tau x) (height x) (slope x)‖ ^ 2 ∂μ) ≤
      G ^ 2 := by
  exact (integral_boundary_norm_sq_le_cap hM (fun x => restoring x - pressure x)
    tau slope admitted boundary_integrable cap_integrable).trans cap_bound

end

end Navier.Semantics.TractionCapBoundary

/-- info: 'Navier.Semantics.TractionCapBoundary.radiusJacobian_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundary.radiusJacobian_nonneg

/-- info: 'Navier.Semantics.TractionCapBoundary.radiusJacobian_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundary.radiusJacobian_sq

/-- info: 'Navier.Semantics.TractionCapBoundary.one_le_radiusJacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundary.one_le_radiusJacobian

/-- info: 'Navier.Semantics.TractionCapBoundary.radiusJacobian_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundary.radiusJacobian_mono

/-- info: 'Navier.Semantics.TractionCapBoundary.cartesian_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundary.cartesian_norm_sq

/-- info: 'Navier.Semantics.TractionCapBoundary.boundary_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundary.boundary_horizontal

/-- info: 'Navier.Semantics.TractionCapBoundary.boundary_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundary.boundary_vertical

/-- info: 'Navier.Semantics.TractionCapBoundary.boundary_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundary.boundary_norm_sq

/-- info: 'Navier.Semantics.TractionCapBoundary.capSquared_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundary.capSquared_nonneg

/-- info: 'Navier.Semantics.TractionCapBoundary.capSquared_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundary.capSquared_expand

/-- info: 'Navier.Semantics.TractionCapBoundary.capSquared_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundary.capSquared_mono

/-- info: 'Navier.Semantics.TractionCapBoundary.boundary_norm_sq_le_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundary.boundary_norm_sq_le_cap

/-- info: 'Navier.Semantics.TractionCapBoundary.stationaryBoundary_height_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundary.stationaryBoundary_height_independent

/-- info: 'Navier.Semantics.TractionCapBoundary.boundary_norm_sq_le_cap_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundary.boundary_norm_sq_le_cap_ae

/-- info: 'Navier.Semantics.TractionCapBoundary.integral_boundary_norm_sq_le_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundary.integral_boundary_norm_sq_le_cap

/-- info: 'Navier.Semantics.TractionCapBoundary.stationary_all_graphs_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundary.stationary_all_graphs_cap
