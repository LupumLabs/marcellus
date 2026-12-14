import Navier.Endpoint.Bounds

/-! Exact flow stability. No accuracy premise about the numerical provider is used. -/

namespace Navier.Endpoint

noncomputable section

private theorem exp_add {n : Nat} {left right : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (commute : Commute left right) :
    NormedSpace.exp (left + right) = NormedSpace.exp left * NormedSpace.exp right :=
  Transport.exponential_add left right commute

def Ring.incoming (ring : Ring) : State ring →L[ℝ] State ring :=
  ring.generator + (ring.outgoing : ℝ) • 1

theorem Ring.incoming_apply (ring : Ring) (q : State ring) (i : Fin ring.cells) :
    ring.incoming q i =
      (decode ring.right.val : ℝ) * q ((finRotate ring.cells).symm i) +
      (decode ring.left.val : ℝ) * q (finRotate ring.cells i) := by
  change ring.generator q i + (ring.outgoing : ℝ) * q i = _
  rw [ring.generator_apply]
  ring

theorem Ring.incoming_nonnegative (ring : Ring) (q : State ring)
    (nonnegative : ∀ i, 0 ≤ q i) : ∀ i, 0 ≤ ring.incoming q i := by
  intro i
  rw [ring.incoming_apply]
  exact add_nonneg (mul_nonneg (by exact_mod_cast decode_nonneg ring.right.val) (nonnegative _))
    (mul_nonneg (by exact_mod_cast decode_nonneg ring.left.val) (nonnegative _))

private theorem exp_nonnegative {n : Nat} (operator : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (positive : ∀ q, (∀ i, 0 ≤ q i) → ∀ i, 0 ≤ operator q i)
    (q : Fin n → ℝ) (nonnegative : ∀ i, 0 ≤ q i) :
    ∀ i, 0 ≤ (NormedSpace.exp operator) q i :=
  Transport.exponential_nonnegative operator positive q nonnegative

theorem Ring.exp_factor (ring : Ring) (duration : ℝ) :
    NormedSpace.exp (duration • ring.generator) =
      Real.exp (-(duration * (ring.outgoing : ℝ))) •
        NormedSpace.exp (duration • ring.incoming) := by
  let theta := duration * (ring.outgoing : ℝ)
  have exponent : duration • ring.generator = (-theta) • 1 + duration • ring.incoming := by
    dsimp [Ring.incoming, theta]
    module
  have commute : Commute ((-theta) • (1 : State ring →L[ℝ] State ring))
      (duration • ring.incoming) := ((Commute.one_left ring.incoming).smul_left _).smul_right _
  have scalar : NormedSpace.exp ((-theta) • (1 : State ring →L[ℝ] State ring)) =
      Real.exp (-theta) • (1 : State ring →L[ℝ] State ring) := by
    simpa only [Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] using
      (NormedSpace.algebraMap_exp_comm (𝔸 := State ring →L[ℝ] State ring) (-theta)).symm
  rw [exponent, exp_add commute, scalar, smul_mul_assoc, one_mul]

theorem Ring.endpoint_nonnegative (ring : Ring) (duration : ℝ) (time : 0 ≤ duration)
    (q : State ring) (nonnegative : ∀ i, 0 ≤ q i) : ∀ i, 0 ≤ ring.endpoint duration q i := by
  intro i
  rw [Ring.endpoint, ring.exp_factor]
  change 0 ≤ Real.exp _ * (NormedSpace.exp (duration • ring.incoming)) q i
  apply mul_nonneg (le_of_lt (Real.exp_pos _))
  apply exp_nonnegative _ _ q nonnegative i
  intro r admitted j
  exact mul_nonneg time (ring.incoming_nonnegative r admitted j)

theorem Ring.endpoint_monotone (ring : Ring) (duration : ℝ) (time : 0 ≤ duration)
    {q r : State ring} (below : ∀ i, q i ≤ r i) :
    ∀ i, ring.endpoint duration q i ≤ ring.endpoint duration r i := by
  have nonnegative := ring.endpoint_nonnegative duration time (r - q)
    (fun i => sub_nonneg.mpr (below i))
  intro i
  simpa only [Ring.endpoint, map_sub, Pi.sub_apply, sub_nonneg] using nonnegative i

theorem Ring.endpoint_sub (ring : Ring) (duration : ℝ) (q r : State ring) :
    ring.endpoint duration (q - r) = ring.endpoint duration q - ring.endpoint duration r :=
  map_sub _ q r

theorem Ring.endpoint_abs (ring : Ring) (duration : ℝ) (time : 0 ≤ duration) (q : State ring) :
    ∀ i, |ring.endpoint duration q i| ≤ ring.endpoint duration (fun j => |q j|) i := by
  have upper := ring.endpoint_monotone duration time (fun i => le_abs_self (q i))
  have lower := ring.endpoint_monotone duration time (q := -q) (r := fun j => |q j|)
    (fun i => neg_le_abs (q i))
  intro i
  apply abs_le.mpr
  constructor
  · have bound := lower i
    simp only [Ring.endpoint, map_neg, Pi.neg_apply] at bound
    exact neg_le.mp bound
  · exact upper i

theorem Ring.endpoint_contracts (ring : Ring) (duration : ℝ) (time : 0 ≤ duration)
    (q r : State ring) :
    distance (ring.endpoint duration q) (ring.endpoint duration r) ≤ distance q r := by
  have bounded := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    ring.endpoint_abs duration time (q - r) i)
  rw [ring.endpoint_mass] at bounded
  simpa only [distance, ring.endpoint_sub, Pi.sub_apply] using bounded

theorem Ring.endpoint_add (ring : Ring) (first second : ℝ) (q : State ring) :
    ring.endpoint (first + second) q = ring.endpoint second (ring.endpoint first q) := by
  have commute : Commute (second • ring.generator) (first • ring.generator) :=
    ((Commute.refl ring.generator).smul_left _).smul_right _
  rw [Ring.endpoint, add_comm first second, add_smul, exp_add commute]
  rfl

theorem Ring.endpoint_error (ring : Ring) (duration : ℝ) (time : 0 ≤ duration)
    (actual reference candidate : State ring) (localError accumulated : ℝ)
    (step : distance candidate (ring.endpoint duration actual) ≤ localError)
    (prior : distance actual reference ≤ accumulated) :
    distance candidate (ring.endpoint duration reference) ≤ localError + accumulated := by
  exact (distance_triangle candidate (ring.endpoint duration actual)
    (ring.endpoint duration reference)).trans
      (add_le_add step ((ring.endpoint_contracts duration time actual reference).trans prior))

end
end Navier.Endpoint

/-- info: 'Navier.Endpoint.Ring.endpoint_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_nonnegative

/-- info: 'Navier.Endpoint.Ring.endpoint_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_monotone

/-- info: 'Navier.Endpoint.Ring.endpoint_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_sub

/-- info: 'Navier.Endpoint.Ring.endpoint_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_abs

/-- info: 'Navier.Endpoint.Ring.endpoint_contracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_contracts

/-- info: 'Navier.Endpoint.Ring.endpoint_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_add

/-- info: 'Navier.Endpoint.Ring.endpoint_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_error

/-- info: 'Navier.Endpoint.Ring.incoming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.incoming

/-- info: 'Navier.Endpoint.Ring.incoming_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.incoming_apply

/-- info: 'Navier.Endpoint.Ring.incoming_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.incoming_nonnegative

/-- info: 'Navier.Endpoint.Ring.exp_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.exp_factor
