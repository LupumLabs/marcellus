import Max.Remeshing.RemeshingWhitneyAnnulusMemory

/-!
# Joint errors of two signed observations

The diagonal mass measures a two-coordinate hidden field. A retained linear
combination of the reads fixes the minimum-energy lift along its mass dual.
The two output errors are bounded together by a rational principal-minor check
on their full residual Gram matrix.
-/

namespace Max.RemeshingAnnulusJointObservation

set_option autoImplicit false

abbrev Pair := Fin 2 → ℚ

structure Mass where
  electric : ℚ
  magnetic : ℚ
  electric_pos : 0 < electric
  magnetic_pos : 0 < magnetic

def read (r x : Pair) : ℚ := r 0 * x 0 + r 1 * x 1

def energy (H : Mass) (x : Pair) : ℚ :=
  H.electric * x 0 ^ 2 + H.magnetic * x 1 ^ 2

/-- Inverse-mass pairing of two observation rows. -/
def pair (H : Mass) (r s : Pair) : ℚ :=
  r 0 * s 0 / H.electric + r 1 * s 1 / H.magnetic

def dual (H : Mass) (u : Pair) : Pair := ![u 0 / H.electric, u 1 / H.magnetic]

def combination (r s : Pair) (a b : ℚ) : Pair := fun i => a * r i + b * s i

theorem read_combination (r s x : Pair) (a b : ℚ) :
    read (combination r s a b) x = a * read r x + b * read s x := by
  simp only [read, combination]
  ring

theorem energy_nonneg (H : Mass) (x : Pair) : 0 ≤ energy H x :=
  add_nonneg (mul_nonneg H.electric_pos.le (sq_nonneg _))
    (mul_nonneg H.magnetic_pos.le (sq_nonneg _))

theorem pair_nonneg (H : Mass) (r : Pair) : 0 ≤ pair H r r :=
  add_nonneg (div_nonneg (mul_self_nonneg _) H.electric_pos.le)
    (div_nonneg (mul_self_nonneg _) H.magnetic_pos.le)

theorem pair_pos (H : Mass) {u : Pair} (nonzero : u ≠ 0) : 0 < pair H u u := by
  have coord : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra! zero
    exact nonzero (by funext i; fin_cases i <;> simp [zero])
  unfold pair
  rcases coord with electric | magnetic
  · exact add_pos_of_pos_of_nonneg (div_pos (mul_self_pos.mpr electric) H.electric_pos)
      (div_nonneg (mul_self_nonneg _) H.magnetic_pos.le)
  · exact add_pos_of_nonneg_of_pos (div_nonneg (mul_self_nonneg _) H.electric_pos.le)
      (div_pos (mul_self_pos.mpr magnetic) H.magnetic_pos)

theorem read_dual (H : Mass) (r s : Pair) : read r (dual H s) = pair H r s := by
  simp [read, dual, pair, mul_div_assoc]

private theorem read_sq_le (H : Mass) (r x : Pair) :
    read r x ^ 2 ≤ pair H r r * energy H x := by
  have identity : pair H r r * energy H x - read r x ^ 2 =
      (r 0 * H.magnetic * x 1 - r 1 * H.electric * x 0) ^ 2 /
      (H.electric * H.magnetic) := by
    unfold pair energy read
    field_simp [H.electric_pos.ne', H.magnetic_pos.ne']
    ring
  exact sub_nonneg.mp (identity.symm ▸
    div_nonneg (sq_nonneg _) (mul_pos H.electric_pos H.magnetic_pos).le)

/-- Independent entries of a symmetric two-output Gram matrix. -/
structure Gram where
  first : ℚ
  cross : ℚ
  second : ℚ
  deriving DecidableEq

def Gram.quadratic (g : Gram) (a b : ℚ) : ℚ :=
  g.first * a ^ 2 + 2 * g.cross * a * b + g.second * b ^ 2

def gram (H : Mass) (r s : Pair) : Gram := ⟨pair H r r, pair H r s, pair H s s⟩

/-- The two diagonal minors and the determinant of
    `squaredTolerance I - remaining g` are nonnegative. -/
def Admits (g : Gram) (remaining squaredTolerance : ℚ) : Prop :=
  0 ≤ squaredTolerance - remaining * g.first ∧
  0 ≤ squaredTolerance - remaining * g.second ∧
  (remaining * g.cross) ^ 2 ≤ (squaredTolerance - remaining * g.first) *
    (squaredTolerance - remaining * g.second)

instance (g : Gram) (remaining squaredTolerance : ℚ) :
    Decidable (Admits g remaining squaredTolerance) := by unfold Admits; infer_instance

private theorem quadratic_nonneg {p q d : ℚ} (hp : 0 ≤ p) (hd : 0 ≤ d)
    (det : q ^ 2 ≤ p * d) (a b : ℚ) : 0 ≤ p * a ^ 2 + 2 * q * a * b + d * b ^ 2 := by
  rcases hp.eq_or_lt with zero | pos
  · rw [← zero, zero_mul] at det
    have cross : q = 0 := by nlinarith only [det, sq_nonneg q]
    simpa only [← zero, cross, zero_mul, mul_zero, add_zero, zero_add] using
      mul_nonneg hd (sq_nonneg b)
  · have multiplied : 0 ≤ p * (p * a ^ 2 + 2 * q * a * b + d * b ^ 2) := calc
      0 ≤ (p * a + q * b) ^ 2 + (p * d - q ^ 2) * b ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr det) (sq_nonneg _))
      _ = _ := by ring
    exact nonneg_of_mul_nonneg_right multiplied pos

theorem Admits.quadratic_le {g : Gram} {remaining squaredTolerance : ℚ}
    (check : Admits g remaining squaredTolerance) (a b : ℚ) :
    remaining * g.quadratic a b ≤ squaredTolerance * (a ^ 2 + b ^ 2) := by
  have nonneg := quadratic_nonneg check.1 check.2.1
    (show (-(remaining * g.cross)) ^ 2 ≤ _ by simpa only [neg_sq] using check.2.2) a b
  unfold Gram.quadratic
  nlinarith only [nonneg]

theorem Admits.mono {g : Gram} {remaining small large : ℚ} (check : Admits g remaining small)
    (increase : small ≤ large) : Admits g remaining large := by
  have first := sub_le_sub_right increase (remaining * g.first)
  have second := sub_le_sub_right increase (remaining * g.second)
  exact ⟨check.1.trans first, check.2.1.trans second,
    check.2.2.trans (mul_le_mul first second check.2.1 (check.1.trans first))⟩

private theorem gram_combination (H : Mass) (r s : Pair) (a b : ℚ) :
    pair H (combination r s a b) (combination r s a b) = (gram H r s).quadratic a b := by
  simp only [pair, combination, gram, Gram.quadratic]
  ring

/-- Squared error in both signed reads under a total original-energy bound
    with the known orthogonal part already charged to `base`. -/
theorem omitted_joint_error_le (H : Mass) (r s x : Pair) {base budget squaredTolerance : ℚ}
    (total : base + energy H x ≤ budget)
    (check : Admits (gram H r s) (budget - base) squaredTolerance) :
    read r x ^ 2 + read s x ^ 2 ≤ squaredTolerance := by
  let a := read r x
  let b := read s x
  let u := combination r s a b
  have radius : energy H x ≤ budget - base := by linarith only [total]
  have eval : read u x = a ^ 2 + b ^ 2 := by
    rw [show u = combination r s a b from rfl, read_combination]
    change a * a + b * b = _
    ring
  have square : (a ^ 2 + b ^ 2) ^ 2 ≤ squaredTolerance * (a ^ 2 + b ^ 2) := calc
    _ = read u x ^ 2 := by rw [eval]
    _ ≤ pair H u u * energy H x := read_sq_le H u x
    _ ≤ pair H u u * (budget - base) := mul_le_mul_of_nonneg_left radius (pair_nonneg H u)
    _ = (budget - base) * (gram H r s).quadratic a b := by rw [mul_comm, gram_combination]
    _ ≤ _ := check.quadratic_le a b
  change a ^ 2 + b ^ 2 ≤ _
  rcases (add_nonneg (sq_nonneg a) (sq_nonneg b)).eq_or_lt with zero | pos
  · rw [← zero]
    exact (mul_nonneg ((energy_nonneg H x).trans radius) (pair_nonneg H r)).trans
      (sub_nonneg.mp check.1)
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using square) pos

def charge (H : Mass) (u : Pair) (v : ℚ) : ℚ := v ^ 2 / pair H u u

def prediction (H : Mass) (r u : Pair) (v : ℚ) : ℚ :=
  pair H r u * v / pair H u u

def minimumLift (H : Mass) (u : Pair) (v : ℚ) : Pair :=
  (v / pair H u u) • dual H u

def residualPair (H : Mass) (r s u : Pair) : ℚ :=
  pair H r s - pair H r u * pair H s u / pair H u u

def residualGram (H : Mass) (r s u : Pair) : Gram :=
  ⟨residualPair H r r u, residualPair H r s u, residualPair H s s u⟩

private def residualRow (H : Mass) (r u : Pair) : Pair := r - (pair H r u / pair H u u) • u

theorem minimumLift_read (H : Mass) (r u : Pair) (v : ℚ) :
    read r (minimumLift H u v) = prediction H r u v := by
  have scale (a : ℚ) (y : Pair) : read r (a • y) = a * read r y := by
    simp only [read, Pi.smul_apply, smul_eq_mul]
    ring
  rw [minimumLift, scale, read_dual, prediction]
  ring

theorem retained_read_exact (H : Mass) {u : Pair} (hu : 0 < pair H u u) (v : ℚ) :
    prediction H u u v = v := by
  unfold prediction
  field_simp

private theorem energy_sub_dual (H : Mass) (u x : Pair) (a : ℚ) :
    energy H (x - a • dual H u) =
      energy H x - 2 * a * read u x + a ^ 2 * pair H u u := by
  simp [energy, dual, read, pair]
  field_simp [H.electric_pos.ne', H.magnetic_pos.ne']
  ring

/-- The available energy is reduced by the exact charge of the retained value. -/
theorem retained_energy_split (H : Mass) {u : Pair} (hu : 0 < pair H u u) (x : Pair) :
    energy H x = charge H u (read u x) + energy H (x - minimumLift H u (read u x)) := by
  rw [minimumLift, energy_sub_dual, charge]
  field_simp [hu.ne']
  ring

private theorem gram_residual_rows (H : Mass) (r s : Pair) {u : Pair} (hu : 0 < pair H u u) :
    gram H (residualRow H r u) (residualRow H s u) = residualGram H r s u := by
  have expand (v w : Pair) (a b : ℚ) :
      pair H (v - a • u) (w - b • u) =
        pair H v w - a * pair H w u - b * pair H v u + a * b * pair H u u := by
    simp only [pair, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have entry (v w : Pair) :
      pair H (residualRow H v u) (residualRow H w u) = residualPair H v w u := by
    rw [residualRow, residualRow, expand, residualPair]
    field_simp [hu.ne']
    ring
  unfold gram residualGram
  rw [entry, entry, entry]

private theorem residualRow_read (H : Mass) (r x : Pair) {u : Pair} (hu : 0 < pair H u u) :
    read (residualRow H r u) (x - minimumLift H u (read u x)) =
      read r x - prediction H r u (read u x) := by
  have sub_right (w y z : Pair) : read w (y - z) = read w y - read w z := by
    simp only [read, Pi.sub_apply]
    ring
  have sub_left (y : Pair) (a : ℚ) : read (r - a • u) y = read r y - a * read u y := by
    simp only [read, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [residualRow, sub_left, sub_right, minimumLift_read, retained_read_exact H hu,
    sub_self, mul_zero, sub_zero]

/-- The two residual errors after storing one nonzero row use the Schur
    complement Gram and the energy left after the base and the stored value. -/
theorem retained_joint_error_le (H : Mass) (r s u x : Pair) (hu : 0 < pair H u u)
    {base budget squaredTolerance : ℚ} (total : base + energy H x ≤ budget)
    (check : Admits (residualGram H r s u)
      (budget - base - charge H u (read u x)) squaredTolerance) :
    (read r x - prediction H r u (read u x)) ^ 2 +
      (read s x - prediction H s u (read u x)) ^ 2 ≤ squaredTolerance := by
  let remainder := x - minimumLift H u (read u x)
  have split := retained_energy_split H hu x
  change energy H x = charge H u (read u x) + energy H remainder at split
  have fits : (base + charge H u (read u x)) + energy H remainder ≤ budget := by
    linarith only [total, split]
  have bound := omitted_joint_error_le H (residualRow H r u) (residualRow H s u) remainder fits
    (squaredTolerance := squaredTolerance) (by
      rwa [gram_residual_rows H _ _ hu, ← sub_sub])
  simpa only [remainder, residualRow_read H _ _ hu] using bound

theorem minimumLift_charge (H : Mass) {u : Pair} (hu : 0 < pair H u u) (v : ℚ) :
    energy H (minimumLift H u v) = charge H u v := by
  have split := retained_energy_split H hu (minimumLift H u v)
  rw [minimumLift_read, retained_read_exact H hu, sub_self] at split
  simpa [energy] using split

/-- The charged value really is the minimum across the compatible original fields. -/
theorem charge_isLeast (H : Mass) {u : Pair} (hu : 0 < pair H u u) (base v : ℚ) :
    IsLeast {e : ℚ | ∃ x, read u x = v ∧ base + energy H x = e} (base + charge H u v) := by
  refine ⟨⟨minimumLift H u v, (minimumLift_read H u u v).trans (retained_read_exact H hu v),
    congrArg (base + ·) (minimumLift_charge H hu v)⟩, ?_⟩
  rintro _ ⟨x, reaches, rfl⟩
  have split := retained_energy_split H hu x
  rw [reaches] at split
  linarith only [split, energy_nonneg H (x - minimumLift H u v)]

/-- Combining the two predictions with the declared weights reproduces the stored value. -/
theorem retained_combination_exact (H : Mass) (r s : Pair) (a b v : ℚ)
    (hu : 0 < pair H (combination r s a b) (combination r s a b)) :
    a * prediction H r (combination r s a b) v +
      b * prediction H s (combination r s a b) v = v := by
  let u := combination r s a b
  have combined : pair H u u = a * pair H r u + b * pair H s u := by
    change pair H (combination r s a b) u = _
    simp only [pair, combination]
    ring
  calc
    _ = (a * pair H r u + b * pair H s u) * v / pair H u u := by unfold prediction; ring
    _ = prediction H u u v := by rw [← combined, prediction]
    _ = v := retained_read_exact H hu v

/-- Storing the first signed read eliminates its own error and its cross term. -/
theorem exact_first_read (H : Mass) (r s x : Pair) (hr : 0 < pair H r r) :
    prediction H r r (read r x) = read r x ∧
      residualGram H r s r = ⟨0, 0, residualPair H s s r⟩ := by
  refine ⟨retained_read_exact H hr _, ?_⟩
  have self : residualPair H r r r = 0 := by unfold residualPair; field_simp; ring
  have mixed : residualPair H r s r = 0 := by
    have symm : pair H s r = pair H r s := by unfold pair; ring
    unfold residualPair
    rw [symm]
    field_simp
    ring
  simp only [residualGram, self, mixed]

/-- With both reads in memory their errors vanish for every input, including
    a dependent pair of reads and a nonzero known part at either time. -/
theorem both_reads_exact (r s x : Pair) (visible₀ visible₁ held₀ held₁ : ℚ)
    (current : held₀ = read r x) (future : held₁ = read s x) :
    (visible₀ + read r x - (visible₀ + held₀)) ^ 2 +
      (visible₁ + read s x - (visible₁ + held₁)) ^ 2 = 0 := by
  simp [current, future]

theorem zero_gram_admits (remaining squaredTolerance : ℚ) :
    Admits ⟨0, 0, 0⟩ remaining squaredTolerance ↔ 0 ≤ squaredTolerance := by
  simp [Admits, mul_self_nonneg]

namespace Controls

open Matrix RemeshingWhitneyAnnulusMemory RemeshingWhitneyAnnulusTimeEdge
open RemeshingWhitneyControls (squaredEnergy)

def mass : Mass := ⟨720 / 53, 2, by norm_num, by norm_num⟩
def current : Pair := ![-9 / 53, 0]
def future : Pair := ![333 / 7579, -9 / 143]
def difference : Pair := combination current future 1 (-1)

/-- These rows read the actual two fine loop values across the unit-duration
    assembled midpoint, and the mass charges the original fine hidden field. -/
theorem assembled_control (x : Pair) :
    energy mass x = fineSquaredEnergy (hiddenState x) ∧
      read current x = loopRead (hiddenState x) ∧
      read future x = loopRead (hiddenState (hiddenStep 1 *ᵥ x)) := by
  have row₀ : hiddenLoopRow 0 = current := by decide +kernel
  have row₁ : (hiddenLoopRow * hiddenStep 1) 0 = future := by
    rw [hidden_step_one]
    decide +kernel
  have eval (A : RemeshingWhitneyControls.Mat 1 2) : (A *ᵥ x) 0 = read (A 0) x := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, read]
  rw [hidden_original_energy, hidden_loop_read, hidden_loop_read, mulVec_mulVec,
    eval, eval, row₀, row₁]
  refine ⟨?_, rfl, rfl⟩
  simp [energy, mass, squaredEnergy, hiddenMetric, mulVec_diagonal, dotProduct, Fin.sum_univ_two]
  ring

theorem residual_grams :
    gram mass current future = ⟨9 / 4240, -333 / 606320, 9 / 4240⟩ ∧
    residualGram mass current future current = ⟨0, 0, 81 / 40898⟩ ∧
    residualGram mass current future difference = ⟨9 / 11440, 9 / 11440, 9 / 11440⟩ := by
  decide +kernel

private theorem least_unit_tolerance (g : Gram) (a b factor : ℚ)
    (nonzero : 0 < a ^ 2 + b ^ 2) (sharp : g.quadratic a b = factor * (a ^ 2 + b ^ 2))
    (fits : Admits g 1 factor) (t : ℚ) : Admits g 1 t ↔ factor ≤ t := by
  refine ⟨fun check => ?_, fits.mono⟩
  have bound := check.quadratic_le a b
  rw [one_mul, sharp] at bound
  exact le_of_mul_le_mul_right bound nonzero

/-- Least admitted squared tolerance per unit of energy left in the kernel. -/
theorem unit_budget_controls (t : ℚ) :
    (Admits (gram mass current future) 1 t ↔ 81 / 30316 ≤ t) ∧
    (Admits (residualGram mass current future current) 1 t ↔ 81 / 40898 ≤ t) ∧
    (Admits (residualGram mass current future difference) 1 t ↔ 9 / 5720 ≤ t) ∧
    (Admits ⟨0, 0, 0⟩ 1 t ↔ 0 ≤ t) := by
  rw [residual_grams.1, residual_grams.2.1, residual_grams.2.2]
  refine ⟨least_unit_tolerance _ 1 (-1) _ ?_ ?_ ?_ t,
    least_unit_tolerance _ 0 1 _ ?_ ?_ ?_ t,
    least_unit_tolerance _ 1 1 _ ?_ ?_ ?_ t, zero_gram_admits _ _⟩ <;> decide +kernel

/-- Rational original-field directions attaining each nonzero gain. The
    retained read vanishes in the two cases with one stored coordinate. -/
theorem attaining_fields :
    let gain := fun x => (read current x ^ 2 + read future x ^ 2) / energy mass x
    gain ![1, -2] = 81 / 30316 ∧
    (read current ![0, 1] = 0 ∧ gain ![0, 1] = 81 / 40898) ∧
    (read difference ![53, 180] = 0 ∧ gain ![53, 180] = 9 / 5720) := by
  decide +kernel

private theorem read_energy_floor (x : Pair) :
    9 / 5720 * energy mass x ≤ read current x ^ 2 + read future x ^ 2 := by
  have identity : read current x ^ 2 + read future x ^ 2 =
      9 / 5720 * energy mass x + 37 / 180 * read difference x ^ 2 := by
    simp [read, energy, mass, current, future, difference, combination]
    ring
  rw [identity]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))

/-- Opposite states hidden from any nonzero retained row force the unit-duration
    one-coordinate lower bound against every prediction at retained value zero. -/
theorem one_coordinate_lower (u predictionAtZero : Pair) (nonzero : u ≠ 0) :
    ∃ x : Pair, read u x = 0 ∧ 0 < energy mass x ∧
      9 / 5720 * energy mass x ≤
        (read current x - predictionAtZero 0) ^ 2 +
        (read future x - predictionAtZero 1) ^ 2 := by
  let x : Pair := ![u 1, -u 0]
  have hidden : read u x = 0 := by
    simp [read, x]
    ring
  have coordinates : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra! h
    exact nonzero (by funext i; fin_cases i <;> simp [h])
  have positive : 0 < energy mass x := by
    change 0 < 720 / 53 * u 1 ^ 2 + 2 * (-u 0) ^ 2
    rcases coordinates with h | h
    · exact add_pos_of_nonneg_of_pos (by positivity)
        (mul_pos (by norm_num) (sq_pos_of_ne_zero (neg_ne_zero.mpr h)))
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (by norm_num) (sq_pos_of_ne_zero h)) (by positivity)
  let error (z : Pair) := (read current z - predictionAtZero 0) ^ 2 +
    (read future z - predictionAtZero 1) ^ 2
  by_cases passes : 9 / 5720 * energy mass x ≤ error x
  · exact ⟨x, hidden, positive, passes⟩
  · have negativeHidden : read u (-x) = 0 := by
      simp [read, x]
      ring
    have sameEnergy : energy mass (-x) = energy mass x := by simp [energy]
    refine ⟨-x, negativeHidden, sameEnergy.symm ▸ positive, ?_⟩
    change 9 / 5720 * energy mass (-x) ≤ error (-x)
    rw [sameEnergy]
    have opposing : error x + error (-x) =
        2 * (read current x ^ 2 + read future x ^ 2 +
          predictionAtZero 0 ^ 2 + predictionAtZero 1 ^ 2) := by simp [error, read]; ring
    nlinarith only [opposing, passes, read_energy_floor x,
      sq_nonneg (predictionAtZero 0), sq_nonneg (predictionAtZero 1)]

end Controls

end Max.RemeshingAnnulusJointObservation

/-- info: 'Max.RemeshingAnnulusJointObservation.omitted_joint_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAnnulusJointObservation.omitted_joint_error_le

/-- info: 'Max.RemeshingAnnulusJointObservation.retained_joint_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAnnulusJointObservation.retained_joint_error_le

/-- info: 'Max.RemeshingAnnulusJointObservation.charge_isLeast' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAnnulusJointObservation.charge_isLeast

/-- info: 'Max.RemeshingAnnulusJointObservation.Controls.assembled_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAnnulusJointObservation.Controls.assembled_control

/-- info: 'Max.RemeshingAnnulusJointObservation.Controls.unit_budget_controls' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAnnulusJointObservation.Controls.unit_budget_controls
