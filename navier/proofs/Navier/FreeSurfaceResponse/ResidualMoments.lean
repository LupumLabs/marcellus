import Navier.FreeSurfaceResponse.ResidualDualBound
import Navier.FreeSurfaceResponse.Clock
import Navier.Semantics.FreeSurfacePolynomialDenotation

/-! Exact tensor moments on one stored-duration chart. Time differentiation
uses 1/dt and integration uses dt. These are single-cell identities; rounded
absolute timestamps and an external force history are not substituted for
the original chart and affine endpoint load. -/

namespace Navier.FreeSurfaceResponse.ResidualMoments

open Polynomial MeasureTheory
open Navier.Semantics FreeSurfaceVertical FreeSurfacePrimitive
open FreeSurfacePolynomialDenotation
open scoped RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def path {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : Fin 3 → F) (theta : ℝ) : F := ∑ i, theta^i.val • c i

def gram (c : Fin 3 → E) : ℝ :=
  ∑ i, ∑ j, inner ℝ (c i) (c j)/((i.val+j.val+1 : ℕ) : ℝ)

theorem path_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : Fin 3 → F) : Continuous (path c) := by
  unfold path
  fun_prop

theorem inner_monomial_integral (a b : E) (i j : ℕ) :
    (∫ theta in (0 : ℝ)..1, inner ℝ (theta^i • a) (theta^j • b)) =
      inner ℝ a b/((i+j+1 : ℕ) : ℝ) := by
  have shape : (fun theta : ℝ => inner ℝ (theta^i • a) (theta^j • b)) =
      (fun theta => inner ℝ a b*theta^(i+j)) := by
    funext theta
    simp only [real_inner_smul_left, inner_smul_right, pow_add]
    ring
  rw [shape, intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one]
  ring

theorem norm_square_integral (c : Fin 3 → E) :
    (∫ theta in (0 : ℝ)..1, ‖path c theta‖^2) = gram c := by
  have expand (theta : ℝ) : ‖path c theta‖^2 =
      ∑ i, ∑ j, inner ℝ (theta^i.val • c i) (theta^j.val • c j) := by
    simp only [path, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
    rw [Finset.sum_comm]
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl (fun j _ => inner_monomial_integral _ _ _ _)
    · intro j _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro i _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem gram_nonnegative (c : Fin 3 → E) : 0 ≤ gram c := by
  rw [← norm_square_integral]
  exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)

/-- Exact physical-time Jacobian on the stored duration. -/
theorem physical_norm_square_integral (dt : ℝ) (positive : 0 < dt) (c : Fin 3 → E) :
    (∫ time in (0 : ℝ)..dt, ‖path c (time/dt)‖^2) = dt*gram c := by
  have rescale := intervalIntegral.integral_comp_div (fun theta => ‖path c theta‖^2)
    (a := 0) (b := dt) positive.ne'
  simpa only [zero_div, div_self positive.ne', norm_square_integral, smul_eq_mul] using rescale

def eulerCoefficients (old next : E) : Fin 3 → E := ![old, next-old, 0]

def radauCoefficients (old first last : E) : Fin 3 → E :=
  ![old, (-4 : ℝ) • old+(9/2 : ℝ) • first-(1/2 : ℝ) • last,
    (3 : ℝ) • old-(9/2 : ℝ) • first+(3/2 : ℝ) • last]

def rateCoefficients (dt : ℝ) (c : Fin 3 → E) : Fin 3 → E :=
  ![dt⁻¹ • c 1, (2/dt) • c 2, 0]

theorem euler_path (old next : E) (theta : ℝ) :
    path (eulerCoefficients old next) theta = (1-theta) • old+theta • next := by
  simp [path, eulerCoefficients, Fin.sum_univ_three]
  module

theorem radau_path (old first last : ℝ) (theta : ℝ) :
    path (radauCoefficients old first last) theta = Temporal.quadratic old first last theta := by
  simp [path, radauCoefficients, Fin.sum_univ_three, Temporal.quadratic]
  ring

theorem rate_path (dt : ℝ) (c : Fin 3 → E) (theta : ℝ) :
    path (rateCoefficients dt c) theta = dt⁻¹ • c 1+(2*theta/dt) • c 2 := by
  simp [path, rateCoefficients, Fin.sum_univ_three, smul_smul]
  module

theorem path_derivative (dt : ℝ) (nonzero : dt ≠ 0) (c : Fin 3 → E) (theta : ℝ) :
    HasDerivAt (path c) (dt • path (rateCoefficients dt c) theta) theta := by
  have shape : path c = fun t : ℝ => c 0+t • c 1+t^2 • c 2 := by
    funext t
    simp [path, Fin.sum_univ_three]
  have value : dt • path (rateCoefficients dt c) theta = c 1+(2*theta) • c 2 := by
    rw [rate_path, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ nonzero, one_smul]
    congr 1
    congr 1
    field_simp
  rw [shape, value]
  convert! (((hasDerivAt_id theta).smul_const (c 1)).const_add (c 0)).add
    (((hasDerivAt_id theta).pow 2).smul_const (c 2)) using 1
  simp

def spatial {n : ℕ} (c : Fin n → ℚ) : Polynomial ℚ :=
  ∑ i, monomial i.val (c i)

theorem moment_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    moment (∑ i ∈ s, f i) = ∑ i ∈ s, moment (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [moment_zero]
  | @insert i s notIn ih => simp only [Finset.sum_insert notIn, FreeSurfacePolynomial.moment_add, ih]

theorem spatial_cross {n : ℕ} (a b : Fin n → ℚ) :
    moment (spatial a*spatial b) =
      ∑ i, ∑ j, a i*b j/((i.val+j.val+1 : ℕ) : ℚ) := by
  simp only [spatial, Finset.sum_mul, Finset.mul_sum, moment_sum,
    Polynomial.monomial_mul_monomial, moment_monomial]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_comm]

def tensorGram {n : ℕ} (c : Fin 3 → Fin n → ℚ) : ℚ :=
  ∑ i, ∑ j, ∑ a, ∑ b,
    c i a*c j b/(((i.val+j.val+1 : ℕ) : ℚ)*((a.val+b.val+1 : ℕ) : ℚ))

theorem spatial_path_integral {n : ℕ} (c : Fin 3 → Fin n → ℚ) :
    (∫ theta in (0 : ℝ)..1, ‖path (fun i => rational (spatial (c i))) theta‖^2) =
      (tensorGram c : ℝ) := by
  rw [norm_square_integral]
  simp only [gram, rational_inner, spatial_cross, tensorGram, Rat.cast_sum,
    Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Finset.sum_div, div_mul_eq_div_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- BE has an interstage kinematic defect even if its endpoint row vanishes:
the native chart interpolates the velocity as well as the height. -/
theorem euler_zero_stage_kinematic (dt oldEta lastEta oldE lastE theta : ℝ)
    (endpoint : (lastEta-oldEta)/dt = lastE) :
    (lastEta-oldEta)/dt-((1-theta)*oldE+theta*lastE) =
      (1-theta)*(lastE-oldE) := by
  rw [endpoint]
  ring

theorem euler_kinematic_square_integral (dt c : ℝ) (positive : 0 < dt) :
    (∫ time in (0 : ℝ)..dt, ((1-time/dt)*c)^2) = dt*c^2/3 := by
  have unit : (∫ theta in (0 : ℝ)..1, ((1-theta)*c)^2) = c^2/3 := by
    have shape : (fun theta : ℝ => ((1-theta)*c)^2) =
        fun theta => c^2-2*c^2*theta+c^2*theta^2 := by funext theta; ring
    rw [shape, intervalIntegral.integral_add, intervalIntegral.integral_sub]
    all_goals try exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    norm_num [integral_pow, integral_id]
    ring
  have rescale := intervalIntegral.integral_comp_div (fun theta : ℝ => ((1-theta)*c)^2)
    (a := 0) (b := dt) positive.ne'
  simpa only [zero_div, div_self positive.ne', unit, smul_eq_mul, mul_div_assoc] using rescale

end
end Navier.FreeSurfaceResponse.ResidualMoments
