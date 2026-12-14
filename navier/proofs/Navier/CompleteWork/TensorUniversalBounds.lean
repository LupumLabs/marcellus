import Navier.CompleteWork.TensorMomentIndex
import Navier.CompleteWork.ConvectionLeaves

/-! Universal sufficient arithmetic bounds for the fixed immutable U64
input surface. These are bounds on the finite producing expressions, not
physical energy or trajectory admissions. -/
namespace Navier.CompleteWork.TensorUniversalBounds

open Aeneas Aeneas.Std Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 4000000
-- These closed capacity comparisons contain powers up to 4096 bits. This
-- permits their numeral elaboration; compiler time and memory caps stay fixed.
set_option exponentiation.threshold 4096

theorem mul_lt_pow_add (a b m n : ℕ) (ha : a<2^m) (hb : b<2^n) :
    a*b<2^(m+n) := by
  calc
    a*b≤a*2^n := Nat.mul_le_mul_left a (Nat.le_of_lt hb)
    _<2^m*2^n := Nat.mul_lt_mul_of_pos_right ha (by positivity)
    _=_ := (pow_add 2 m n).symm

theorem add_lt_pow_succ (a b m : ℕ) (ha : a<2^m) (hb : b<2^m) :
    a+b<2^(m+1) := by
  calc
    a+b<2^m+2^m := Nat.add_lt_add ha hb
    _=2^(m+1) := by rw [pow_succ]; omega

theorem rateDen_lt_pow389 (D : ℕ) (small : D<2^192) :
    FreeSurfaceTriadScaling.rateDen D<2^389 := by
  have square := mul_lt_pow_add D D 192 192 small small
  have scaled := mul_lt_pow_add 20 (D*D) 5 384 (by decide +kernel) square
  simpa only [FreeSurfaceTriadScaling.rateDen,pow_two] using scaled

theorem affineDen_lt_pow453 (D dtDen : ℕ) (small : D<2^192) (time_small : dtDen<2^64) :
    FreeSurfaceTriadScaling.affineDen D dtDen<2^453 :=
  mul_lt_pow_add _ _ 389 64 (rateDen_lt_pow389 D small) time_small

theorem velocityFactor_lt_pow847 (R Q : ℕ) (r_small : R<2^389) (q_small : Q<2^453) :
    24*R*Q<2^847 := by
  have scaled := mul_lt_pow_add 24 R 5 389 (by decide +kernel) r_small
  exact mul_lt_pow_add _ _ 394 453 scaled q_small

theorem tensorDen_lt_pow1300 (D dtDen : ℕ) (small : D<2^192) (time_small : dtDen<2^64) :
    FreeSurfaceTriadScaling.tensorDen D dtDen<2^1300 := by
  have r_small := rateDen_lt_pow389 D small
  have q_small := affineDen_lt_pow453 D dtDen small time_small
  have square := mul_lt_pow_add _ _ 453 453 q_small q_small
  have scaled := mul_lt_pow_add 24 _ 5 389 (by decide +kernel) r_small
  have total := mul_lt_pow_add _ _ 394 906 scaled square
  simpa only [FreeSurfaceTriadScaling.tensorDen,pow_two] using total

theorem linearProduct_lt_pow915 (affine : Fin 3 → Fin 2 → ℤ)
    (bounded : ∀ i t,(affine i t).natAbs<2^457) (i j : Fin 3) (time : Fin 3) :
    (FreeSurfaceTriadScaling.linearProduct (affine i) (affine j) time).natAbs<2^915 := by
  have product_bound (t u : Fin 2) : (affine i t*affine j u).natAbs<2^914 := by
    rw [Int.natAbs_mul]
    exact mul_lt_pow_add _ _ 457 457 (bounded i t) (bounded j u)
  have first := product_bound 0 0
  have left := product_bound 0 1
  have right := product_bound 1 0
  have last := product_bound 1 1
  fin_cases time
  · change (affine i 0*affine j 0).natAbs<2^915
    exact lt_of_lt_of_le first (by norm_num : (2:ℕ)^914≤2^915)
  · change (affine i 0*affine j 1+affine i 1*affine j 0).natAbs<2^915
    exact lt_of_le_of_lt (Int.natAbs_add_le _ _) (add_lt_pow_succ _ _ 914 left right)
  · change (affine i 1*affine j 1).natAbs<2^915
    exact lt_of_lt_of_le last (by norm_num : (2:ℕ)^914≤2^915)

theorem convection_lt_pow918 (affine : Fin 3 → Fin 2 → ℤ)
    (bounded : ∀ i t,(affine i t).natAbs<2^457) (mode : Fin 6) (component time : Fin 3) :
    (FreeSurfaceTriadScaling.convection affine mode component time).natAbs<2^918 := by
  have scaled (i j : Fin 3) (factor : ℤ) (small : factor.natAbs≤8) :
      (factor*FreeSurfaceTriadScaling.linearProduct (affine i) (affine j) time).natAbs<2^918 := by
    rw [Int.natAbs_mul]
    calc
      _≤8*(FreeSurfaceTriadScaling.linearProduct (affine i) (affine j) time).natAbs :=
        Nat.mul_le_mul_right _ small
      _<8*2^915 := Nat.mul_lt_mul_of_pos_left (linearProduct_lt_pow915 affine bounded i j time) (by decide)
      _=_ := by norm_num
  have ab4 := scaled 0 1 (-4) (by decide +kernel)
  have ab2 := scaled 0 1 (-2) (by decide +kernel)
  have abp2 := scaled 0 1 2 (by decide +kernel)
  have ac4 := scaled 0 2 (-4) (by decide +kernel)
  have acp4 := scaled 0 2 4 (by decide +kernel)
  have bc8 := scaled 1 2 (-8) (by decide +kernel)
  have bc2 := scaled 1 2 (-2) (by decide +kernel)
  have bcp2 := scaled 1 2 2 (by decide +kernel)
  fin_cases mode <;> fin_cases component
  all_goals
    first
    | exact ab4
    | exact ab2
    | exact abp2
    | exact ac4
    | exact acp4
    | exact bc8
    | exact bc2
    | exact bcp2
    | norm_num [FreeSurfaceTriadScaling.convection]

def tensorCoefficientBound : ℕ := 2^1840
def tensorStepBound : ℕ := 2^1833

theorem tensor_step_capacity :
    3*tensorStepBound+tensorStepBound<tensorCoefficientBound ∧
    tensorCoefficientBound<Navier.FreeSurface.ResidualArithmetic.capacity := by
  norm_num [tensorStepBound,tensorCoefficientBound,Navier.FreeSurface.ResidualArithmetic.capacity,
    Navier.SourceProofs.Inventory.radix]

theorem moment_prefix_capacity :
    6*(9*(225*(tensorCoefficientBound*tensorCoefficientBound*151200)))<
      Navier.FreeSurface.ResidualArithmetic.capacity := by
  norm_num [tensorCoefficientBound,Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix]

theorem complete_moment_lt_pow3712 :
    6*(9*(225*(tensorCoefficientBound*tensorCoefficientBound*151200)))<2^3712 := by
  norm_num [tensorCoefficientBound]

theorem budget_numerator_lt_pow3776 (moment dtNum : ℕ)
    (moment_small : moment<2^3712) (time_small : dtNum<2^64) :
    moment*dtNum<2^3776 := mul_lt_pow_add _ _ 3712 64 moment_small time_small

theorem tolerance_left_lt_pow3840 (numerator toleranceDen : ℕ)
    (numerator_small : numerator<2^3776) (tolerance_small : toleranceDen<2^64) :
    numerator*toleranceDen<2^3840 := mul_lt_pow_add _ _ 3776 64 numerator_small tolerance_small

theorem budget_denominator_lt_pow2684 (tensorDen dtDen : ℕ)
    (tensor_small : tensorDen<2^1300) (time_small : dtDen<2^64) :
    (tensorDen*tensorDen*dtDen)*604800<2^2684 := by
  have square := mul_lt_pow_add _ _ 1300 1300 tensor_small tensor_small
  have time := mul_lt_pow_add _ _ 2600 64 square time_small
  exact mul_lt_pow_add _ _ 2664 20 time (by decide +kernel)

theorem tolerance_right_lt_pow2748 (denominator toleranceNum : ℕ)
    (denominator_small : denominator<2^2684) (tolerance_small : toleranceNum<2^64) :
    denominator*toleranceNum<2^2748 := mul_lt_pow_add _ _ 2684 64 denominator_small tolerance_small

end Navier.CompleteWork.TensorUniversalBounds
