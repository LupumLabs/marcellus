import Navier.Endpoint.Bounds

/-! Exact finite uniformization. A positive outgoing rate excludes the separate
zero-operator path before any division. -/

namespace Navier.Endpoint.Uniformization

abbrev Kernel := { ring : Ring // 0 < ring.outgoing }
abbrev Vector (kernel : Kernel) := Fin kernel.val.cells → ℚ

def Kernel.right (kernel : Kernel) : ℚ := decode kernel.val.right.val / kernel.val.outgoing
def Kernel.left (kernel : Kernel) : ℚ := decode kernel.val.left.val / kernel.val.outgoing

theorem Kernel.right_nonneg (kernel : Kernel) : 0 ≤ kernel.right :=
  div_nonneg (decode_nonneg _) kernel.property.le

theorem Kernel.left_nonneg (kernel : Kernel) : 0 ≤ kernel.left :=
  div_nonneg (decode_nonneg _) kernel.property.le

theorem Kernel.coefficients (kernel : Kernel) : kernel.right + kernel.left = 1 := by
  rw [Kernel.right, Kernel.left, ← add_div]
  exact div_self (ne_of_gt kernel.property)

def Kernel.step (kernel : Kernel) (q : Vector kernel) : Vector kernel := fun i =>
  kernel.right * q ((finRotate kernel.val.cells).symm i) +
    kernel.left * q (finRotate kernel.val.cells i)

theorem Kernel.step_nonnegative (kernel : Kernel) (q : Vector kernel) (nonnegative : ∀ i, 0 ≤ q i) :
    ∀ i, 0 ≤ kernel.step q i := fun _ =>
  add_nonneg (mul_nonneg kernel.right_nonneg (nonnegative _))
    (mul_nonneg kernel.left_nonneg (nonnegative _))

theorem Kernel.step_monotone (kernel : Kernel) {q r : Vector kernel} (below : ∀ i, q i ≤ r i) :
    ∀ i, kernel.step q i ≤ kernel.step r i := fun _ =>
  add_le_add (mul_le_mul_of_nonneg_left (below _) kernel.right_nonneg)
    (mul_le_mul_of_nonneg_left (below _) kernel.left_nonneg)

theorem Kernel.step_mass (kernel : Kernel) (q : Vector kernel) :
    ∑ i, kernel.step q i = ∑ i, q i := by
  simp only [Kernel.step, Finset.sum_add_distrib, ← Finset.mul_sum, Equiv.sum_comp]
  rw [← add_mul, kernel.coefficients, one_mul]

def Kernel.iterate (kernel : Kernel) (q : Vector kernel) : Nat → Vector kernel
  | 0 => q
  | k + 1 => kernel.step (kernel.iterate q k)

theorem Kernel.iterate_nonnegative (kernel : Kernel) (q : Vector kernel)
    (nonnegative : ∀ i, 0 ≤ q i) (k : Nat) : ∀ i, 0 ≤ kernel.iterate q k i := by
  induction k with
  | zero => exact nonnegative
  | succ k ih => exact kernel.step_nonnegative _ ih

theorem Kernel.iterate_mass (kernel : Kernel) (q : Vector kernel) (k : Nat) :
    ∑ i, kernel.iterate q k i = ∑ i, q i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Kernel.iterate, kernel.step_mass, ih]

theorem Kernel.iterate_scale (kernel : Kernel) (q : Vector kernel) (scale : ℚ) (k : Nat) :
    kernel.iterate (fun i => scale * q i) k = fun i => scale * kernel.iterate q k i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Kernel.iterate, ih]
    funext i
    dsimp [Kernel.step]
    ring

abbrev Stiffness := { theta : ℚ // 0 ≤ theta }

def weight (theta : Stiffness) (k : Nat) : ℚ := theta.val ^ k / k.factorial
def weightSum (theta : Stiffness) (k : Nat) : ℚ := ∑ j ∈ Finset.range (k + 1), weight theta j
def lastWeight (theta : Stiffness) (k : Nat) : ℚ := weight theta k / weightSum theta k

theorem weight_nonneg (theta : Stiffness) (k : Nat) : 0 ≤ weight theta k := by
  exact div_nonneg (pow_nonneg theta.property _) (Nat.cast_nonneg _)

theorem weight_zero (theta : Stiffness) : weight theta 0 = 1 := by simp [weight]

theorem weight_succ (theta : Stiffness) (k : Nat) :
    weight theta (k + 1) = theta.val * weight theta k / (k + 1) := by
  simp only [weight, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem weightSum_succ (theta : Stiffness) (k : Nat) :
    weightSum theta (k + 1) = weightSum theta k + weight theta (k + 1) :=
  Finset.sum_range_succ _ _

theorem weightSum_positive (theta : Stiffness) (k : Nat) : 0 < weightSum theta k := by
  induction k with
  | zero => simp [weightSum, weight_zero]
  | succ k ih => rw [weightSum_succ]; exact add_pos_of_pos_of_nonneg ih (weight_nonneg _ _)

theorem lastWeight_bounds (theta : Stiffness) (k : Nat) :
    0 ≤ lastWeight theta k ∧ lastWeight theta k ≤ 1 := by
  refine ⟨div_nonneg (weight_nonneg _ _) (weightSum_positive _ _).le, ?_⟩
  apply (div_le_one (weightSum_positive _ _)).mpr
  exact Finset.single_le_sum (fun j _ => weight_nonneg theta j) (by simp)

theorem lastWeight_zero (theta : Stiffness) : lastWeight theta 0 = 1 := by
  simp [lastWeight, weightSum, weight_zero]

theorem lastWeight_succ (theta : Stiffness) (k : Nat) :
    lastWeight theta (k + 1) =
      theta.val * lastWeight theta k / ((k + 1) + theta.val * lastWeight theta k) := by
  have total := ne_of_gt (weightSum_positive theta k)
  have nextTotal := ne_of_gt (weightSum_positive theta (k + 1))
  have degree : (0 : ℚ) < k + 1 := by positivity
  have denominator : (0 : ℚ) < (k + 1) + theta.val * lastWeight theta k :=
    add_pos_of_pos_of_nonneg degree (mul_nonneg theta.property (lastWeight_bounds theta k).1)
  unfold lastWeight
  rw [weightSum_succ, weight_succ]
  have next_nonzero : weightSum theta k + theta.val * weight theta k / (k + 1) ≠ 0 := by
    simpa [weightSum_succ, weight_succ] using nextTotal
  field_simp

def Kernel.weighted (kernel : Kernel) (theta : Stiffness) (q : Vector kernel) (k : Nat) :
    Vector kernel := fun i => ∑ j ∈ Finset.range (k + 1), weight theta j * kernel.iterate q j i

def Kernel.center (kernel : Kernel) (theta : Stiffness) (q : Vector kernel) (k : Nat) :
    Vector kernel := fun i => kernel.weighted theta q k i / weightSum theta k

theorem Kernel.center_nonnegative (kernel : Kernel) (theta : Stiffness) (q : Vector kernel)
    (nonnegative : ∀ i, 0 ≤ q i) (k : Nat) : ∀ i, 0 ≤ kernel.center theta q k i := by
  intro i
  apply div_nonneg _ (weightSum_positive _ _).le
  exact Finset.sum_nonneg fun j _ => mul_nonneg (weight_nonneg _ _)
    (kernel.iterate_nonnegative q nonnegative j i)

theorem Kernel.center_mass (kernel : Kernel) (theta : Stiffness) (q : Vector kernel) (k : Nat) :
    ∑ i, kernel.center theta q k i = ∑ i, q i := by
  simp only [Kernel.center, div_eq_mul_inv, ← Finset.sum_mul, Kernel.weighted]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, kernel.iterate_mass, ← Finset.sum_mul]
  change (weightSum theta k * ∑ i, q i) * (weightSum theta k)⁻¹ = _
  field_simp [ne_of_gt (weightSum_positive theta k)]

theorem Kernel.center_scale (kernel : Kernel) (theta : Stiffness) (q : Vector kernel)
    (scale : ℚ) (k : Nat) :
    kernel.center theta (fun i => scale * q i) k = fun i => scale * kernel.center theta q k i := by
  funext i
  simp only [Kernel.center, Kernel.weighted, kernel.iterate_scale]
  simp [mul_left_comm, ← Finset.mul_sum, mul_div_assoc]

theorem Kernel.center_zero (kernel : Kernel) (theta : Stiffness) (q : Vector kernel) :
    kernel.center theta q 0 = q := by
  funext i
  simp [Kernel.center, Kernel.weighted, weightSum, weight_zero, Kernel.iterate]

theorem Kernel.center_succ (kernel : Kernel) (theta : Stiffness) (q : Vector kernel) (k : Nat) :
    kernel.center theta q (k + 1) = fun i =>
      (1 - lastWeight theta (k + 1)) * kernel.center theta q k i +
        lastWeight theta (k + 1) * kernel.iterate q (k + 1) i := by
  funext i
  have total := ne_of_gt (weightSum_positive theta k)
  have nextTotal := ne_of_gt (weightSum_positive theta (k + 1))
  have nextSum : weightSum theta k + weight theta (k + 1) ≠ 0 := by
    rwa [weightSum_succ] at nextTotal
  simp only [Kernel.center, Kernel.weighted, lastWeight, Finset.sum_range_succ, weightSum_succ]
  field_simp
  ring

end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.Kernel.right_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.right_nonneg

/-- info: 'Navier.Endpoint.Uniformization.Kernel.left_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.left_nonneg

/-- info: 'Navier.Endpoint.Uniformization.Kernel.coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.coefficients

/-- info: 'Navier.Endpoint.Uniformization.Kernel.step_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.step_nonnegative

/-- info: 'Navier.Endpoint.Uniformization.Kernel.step_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.step_monotone

/-- info: 'Navier.Endpoint.Uniformization.Kernel.step_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.step_mass

/-- info: 'Navier.Endpoint.Uniformization.Kernel.iterate_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.iterate_nonnegative

/-- info: 'Navier.Endpoint.Uniformization.Kernel.iterate_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.iterate_mass

/-- info: 'Navier.Endpoint.Uniformization.Kernel.iterate_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.iterate_scale

/-- info: 'Navier.Endpoint.Uniformization.weight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.weight_nonneg

/-- info: 'Navier.Endpoint.Uniformization.weight_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.weight_zero

/-- info: 'Navier.Endpoint.Uniformization.weight_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.weight_succ

/-- info: 'Navier.Endpoint.Uniformization.weightSum_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.weightSum_succ

/-- info: 'Navier.Endpoint.Uniformization.weightSum_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.weightSum_positive

/-- info: 'Navier.Endpoint.Uniformization.lastWeight_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.lastWeight_bounds

/-- info: 'Navier.Endpoint.Uniformization.lastWeight_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.lastWeight_zero

/-- info: 'Navier.Endpoint.Uniformization.lastWeight_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.lastWeight_succ

/-- info: 'Navier.Endpoint.Uniformization.Kernel.center_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.center_nonnegative

/-- info: 'Navier.Endpoint.Uniformization.Kernel.center_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.center_mass

/-- info: 'Navier.Endpoint.Uniformization.Kernel.center_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.center_scale

/-- info: 'Navier.Endpoint.Uniformization.Kernel.center_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.center_zero

/-- info: 'Navier.Endpoint.Uniformization.Kernel.center_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.center_succ
