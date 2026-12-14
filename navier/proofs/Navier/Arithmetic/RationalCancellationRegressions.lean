import Navier.Arithmetic.RationalCancellation

/-! Arithmetic controls exercise the actual residue fold and typed mathematical decision. -/

namespace Navier.Arithmetic.RationalCancellation.Regressions

private def integer (p : ℤ) : Term := ⟨p, 1, by decide⟩
private def third (p : ℤ) : Term := ⟨p, 3, by decide⟩
private def fifteenth (p : ℤ) : Term := ⟨p, 15, by decide⟩
private def small : List Term := [integer (-8), third 8, third 8]
private def collision : List Term := [fifteenth 1, fifteenth (-1)]

/-- A common-scale bound of three is correct at scale fifteen. Both raw replays still vanish. -/
theorem mixed_scale_collision :
    let d := commonScale collision (fifteenth 1) 15 (by decide) (by decide)
    d.integer = -1 ∧ d.integer.natAbs ≤ 3 ∧
      (productScale collision (fifteenth 1)).scale = 3375 ∧
      discrepancy ℤ collision (fifteenth 1) = -225 ∧
      discrepancy (ZMod 3) collision (fifteenth 1) = 0 ∧
      discrepancy (ZMod 5) collision (fifteenth 1) = 0 ∧
      3 < ([3, 5] : List ℕ).prod ∧
      total collision ≠ (fifteenth 1).value ∧
      check collision (fifteenth 1) [3, 5] = .insufficient := by
  decide +kernel

/-- At the verified common scale, fifty-five exceeds the triangle bound of forty-eight. -/
theorem small_common_scale_accepts : total small = (third (-8)).value := by
  let d := commonScale small (third (-8)) 3 (by decide) (by decide)
  apply d.accept [5, 11] 48
  all_goals decide +kernel

/-- The raw bound uses the larger scale. The exact product and its floor-log bound differ. -/
theorem small_product_schedules :
    (productScale small (third (-8))).scale = 27 ∧
      ([5, 11] : List ℕ).prod = 55 ∧ lowerBits [5, 11] = 5 ∧
      height small (third (-8)) = 12 ∧
      check small (third (-8)) [5, 11] = .insufficient ∧
      check small (third (-8)) [5, 11, 17, 19] = .equal := by
  decide +kernel

/-- A true and a false answer have the same one-prime transcript. Eleven detects the false one. -/
theorem short_agreement :
    total small = (third (-8)).value ∧ total small ≠ (third 7).value ∧
      discrepancy (ZMod 5) small (third (-8)) = 0 ∧
      discrepancy (ZMod 5) small (third 7) = 0 ∧
      check small (third (-8)) [5] = .insufficient ∧
      check small (third 7) [5] = .insufficient ∧
      discrepancy ℤ small (third 7) = -135 ∧
      discrepancy (ZMod 11) small (third 7) = 8 ∧
      check small (third 7) [5, 11] = .disproven 11 := by
  decide +kernel

/-- At the closed product threshold the nonzero integer fifteen has only zero residues. -/
theorem strict_product_threshold :
    ([3, 5] : List ℕ).Pairwise Nat.Coprime ∧ ([3, 5] : List ℕ).prod = 15 ∧
      (∀ m ∈ ([3, 5] : List ℕ), (m : ℤ) ∣ (15 : ℤ)) ∧
      (15 : ℤ).natAbs = 15 ∧ (15 : ℤ) ≠ 0 := by
  decide +kernel

theorem repeated_modulus :
    ([5, 5] : List ℕ).prod = 25 ∧
      (∀ m ∈ ([5, 5] : List ℕ), (m : ℤ) ∣ (5 : ℤ)) ∧
      ¬ ((25 : ℤ) ∣ (5 : ℤ)) ∧ check small (third 7) [5, 5] = .invalidSchedule := by
  decide +kernel

/-- The zero-test threshold leaves opposite signs possible. Equality at twice the bound also fails. -/
theorem signed_thresholds :
    (3 : ℕ) < 5 ∧ (2 : ℤ).natAbs ≤ 3 ∧ (-3 : ℤ).natAbs ≤ 3 ∧
      ((2 : ℤ) : ZMod 5) = ((-3 : ℤ) : ZMod 5) ∧
      (2 : ℕ) = 2 * 1 ∧ ((1 : ℤ) : ZMod 2) = ((-1 : ℤ) : ZMod 2) := by
  decide +kernel

/-- Nine shares a factor with the denominators. Four and nine are admitted coprime composites. -/
theorem composite_denominator_moduli :
    validSchedule [4, 9] ∧ check [third 1, third (-1)] (integer 0) [4, 9] = .equal := by
  decide +kernel

/-- Repetitions count separately. A zero numerator still supplies its raw denominator scale. -/
theorem repeated_height :
    let xs := [third 4, third 4, third 4]
    maxExponent xs = 7 ∧ height xs (integer 0) = 9 ∧
      height (xs ++ [fifteenth 0]) (integer 0) = 13 := by
  decide +kernel

theorem zero_without_moduli :
    height [fifteenth 0, third 0] (integer 0) = 0 ∧
      check [fifteenth 0, third 0] (integer 0) [] = .equal := by
  decide +kernel

/-- Replacing one ordinal by another equal-valued ordinal violates source coverage. -/
theorem identity_coverage :
    ¬ ([0, 0] : List ℕ).Perm [0, 1] ∧
      total (([0, 0] : List ℕ).map (fun _ => third 1)) =
        total (([0, 1] : List ℕ).map (fun _ => third 1)) := by
  decide +kernel

private def primeSchedule : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
    157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]

/-- Both 256-bit controls attain the exact same 264-bit floor-log and height exponents. -/
theorem obstruction_height_and_coverage :
    let H : ℤ := 2 ^ 255
    let xs := [integer (-H), third H, third H]
    primeSchedule.length = 48 ∧ lowerBits primeSchedule = 264 ∧
      height xs (third (-H)) = 264 ∧ height (xs ++ [third H]) (integer 0) = 264 ∧
      check xs (third (-H)) primeSchedule = .equal ∧
      check (xs ++ [third H]) (integer 0) primeSchedule = .equal := by
  decide +kernel

end Navier.Arithmetic.RationalCancellation.Regressions

/-- info: 'Navier.Arithmetic.RationalCancellation.Regressions.mixed_scale_collision'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.RationalCancellation.Regressions.mixed_scale_collision

/-- info: 'Navier.Arithmetic.RationalCancellation.Regressions.short_agreement'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.RationalCancellation.Regressions.short_agreement

/-- info: 'Navier.Arithmetic.RationalCancellation.Regressions.obstruction_height_and_coverage'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.RationalCancellation.Regressions.obstruction_height_and_coverage
