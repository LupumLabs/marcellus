import Navier.Endpoint.Cap

/-! Tail evidence is tied to the degree actually evaluated. -/

namespace Navier.Endpoint.Uniformization

inductive TailBound (theta : Stiffness) where
  | geometric (degree : TailDegree theta)
  | dyadic (bits : TailBits) (degree : Nat) (attained : capDegree theta bits ≤ degree)

def TailBound.degree {theta : Stiffness} : TailBound theta → Nat
  | .geometric degree => degree.val
  | .dyadic _ degree _ => degree

def TailBound.fraction {theta : Stiffness} : TailBound theta → ℚ
  | .geometric degree => degree.fraction
  | .dyadic bits _ _ => bits.fraction

theorem TailBound.fraction_nonneg {theta : Stiffness} (tail : TailBound theta) : 0 ≤ tail.fraction := by
  cases tail with
  | geometric degree => exact degree.fraction_nonneg
  | dyadic bits _ _ => exact bits.fraction_positive.le

theorem TailBound.retained_error {theta : Stiffness} (tail : TailBound theta) :
    1 - retainedWeight theta tail.degree ≤ (tail.fraction : ℝ) := by
  cases tail with
  | geometric degree => exact degree.retained_error
  | dyadic bits degree attained => exact cap_retained_error_of_le theta bits degree attained

theorem Kernel.center_tail_bound (kernel : Kernel) (duration : ℚ) (time : 0 ≤ duration)
    (q : Vector kernel) (nonnegative : ∀ i, 0 ≤ q i) (tail : TailBound (kernel.stiffness duration time)) :
    distance (fun i => (kernel.center (kernel.stiffness duration time) q tail.degree i : ℝ))
      (kernel.val.endpoint duration (fun i => (q i : ℝ))) ≤
      (2 * (∑ i, q i) * tail.fraction : ℚ) := by
  have mass : (0 : ℝ) ≤ 2 * (∑ i, (q i : ℝ)) := by
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => by exact_mod_cast nonnegative i)
  have bound := mul_le_mul_of_nonneg_left tail.retained_error mass
  push_cast
  exact (kernel.center_tail duration time q nonnegative tail.degree).trans bound

end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.TailBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailBound

/-- info: 'Navier.Endpoint.Uniformization.TailBound.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailBound.degree

/-- info: 'Navier.Endpoint.Uniformization.TailBound.fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailBound.fraction

/-- info: 'Navier.Endpoint.Uniformization.TailBound.fraction_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailBound.fraction_nonneg

/-- info: 'Navier.Endpoint.Uniformization.TailBound.retained_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailBound.retained_error

/-- info: 'Navier.Endpoint.Uniformization.Kernel.center_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.center_tail_bound
