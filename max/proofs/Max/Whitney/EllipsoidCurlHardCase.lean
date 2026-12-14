import Max.Whitney.EllipsoidCurlHardCaseData
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A rank-three ellipsoid whose sharp upper budget has an irrational multiplier. -/

namespace Max.EllipsoidCurlHardCase

set_option autoImplicit false

variable {R : Type*} [Field R]

/-- The squared parameter norm defining the unit ellipsoid. -/
def parameterEnergy (x y z : R) : R :=
  (6 * x ^ 2 - 8 * x * y + 14 * y ^ 2) / 17 + z ^ 2

/-- Squared curl energy in normalized coordinates. -/
def normalizedEnergy (x y z : R) : R :=
  x ^ 2 + y ^ 2 + (z + 1 / 2) ^ 2

/-- Homogeneous upper pencil at the exact normalized budget `17 / 4`. -/
def upperQuadratic (multiplier x y z s : R) : R :=
  multiplier * parameterEnergy x y z + (17 / 4 - multiplier) * s ^ 2 -
    x ^ 2 - y ^ 2 - (z + s / 2) ^ 2

private theorem upperQuadratic_at_one (multiplier x y z : R) :
    upperQuadratic multiplier x y z 1 =
      17 / 4 - normalizedEnergy x y z - multiplier * (1 - parameterEnergy x y z) := by
  unfold upperQuadratic normalizedEnergy
  ring

private theorem upperQuadratic_blocks [CharZero R] (multiplier x y z s : R) :
    upperQuadratic multiplier x y z s =
      ((14 * multiplier / 17 - 1) * y ^ 2 + 2 * (-(4 * multiplier / 17)) * y * x +
        (6 * multiplier / 17 - 1) * x ^ 2) +
      ((multiplier - 1) * z ^ 2 + 2 * (-(1 / 2)) * z * s + (4 - multiplier) * s ^ 2) := by
  unfold upperQuadratic parameterEnergy
  ring

private theorem quadratic_eq_div_sq {a b c u v : R} (ha : a ≠ 0) (det : a * c - b ^ 2 = 0) :
    a * u ^ 2 + 2 * b * u * v + c * v ^ 2 = (a * u + b * v) ^ 2 / a := by
  apply (eq_div_iff ha).mpr
  calc
    _ = (a * u + b * v) ^ 2 + (a * c - b ^ 2) * v ^ 2 := by ring
    _ = _ := by rw [det, zero_mul, add_zero]

section OrderedField

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- The quadratic parameter norm is positive on every nonzero direction. -/
theorem parameterEnergy_pos {x y z : R} (nonzero : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < parameterEnergy x y z := by
  unfold parameterEnergy
  have difference := sq_nonneg (x - y)
  rcases nonzero with hx | hy | hz
  · nlinarith only [difference, sq_pos_of_ne_zero hx, sq_nonneg y, sq_nonneg z]
  · nlinarith only [difference, sq_nonneg x, sq_pos_of_ne_zero hy, sq_nonneg z]
  · nlinarith only [difference, sq_nonneg x, sq_nonneg y, sq_pos_of_ne_zero hz]

private theorem determinant_nonnegative {a b c : R} (ha : 0 < a)
    (positive : ∀ u v : R, 0 ≤ a * u ^ 2 + 2 * b * u * v + c * v ^ 2) :
    0 ≤ a * c - b ^ 2 := by
  apply nonneg_of_mul_nonneg_right _ ha
  convert positive (-b) a using 1
  ring

private theorem multiplier_constraints {multiplier : R}
    (positive : ∀ x y z s : R, 0 ≤ upperQuadratic multiplier x y z s) :
    5 / 2 ≤ multiplier ∧ multiplier ^ 2 - 5 * multiplier + 17 / 4 = 0 := by
  have first := positive 1 0 0 0
  norm_num [upperQuadratic, parameterEnergy] at first
  have lower : 17 / 6 ≤ multiplier := by linarith only [first]
  have leadingPivot : 0 < 14 * multiplier / 17 - 1 := by linarith only [lower]
  have trailingPivot : 0 < multiplier - 1 := by linarith only [lower]
  have leadingDet :
      0 ≤ (14 * multiplier / 17 - 1) * (6 * multiplier / 17 - 1) -
        (-(4 * multiplier / 17)) ^ 2 := by
    apply determinant_nonnegative leadingPivot
    intro u v
    simpa [upperQuadratic_blocks] using positive v u 0 0
  have trailingDet : 0 ≤ (multiplier - 1) * (4 - multiplier) - (-(1 / 2)) ^ 2 := by
    apply determinant_nonnegative trailingPivot
    intro u v
    simpa [upperQuadratic_blocks] using positive 0 0 u v
  -- The leading determinant is a positive multiple of the negated trailing determinant.
  exact ⟨by linarith only [lower], by nlinarith only [leadingDet, trailingDet]⟩

end OrderedField

/-- The unique real multiplier at the exact upper budget. -/
noncomputable def optimalMultiplier : ℝ := 5 / 2 + Real.sqrt 2

private theorem sqrtTwoSq : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

private theorem optimalMultiplier_root :
    optimalMultiplier ^ 2 - 5 * optimalMultiplier + 17 / 4 = 0 := by
  unfold optimalMultiplier
  nlinarith only [sqrtTwoSq]

private theorem leadingPivot_pos : 0 < 14 * optimalMultiplier / 17 - 1 := by
  unfold optimalMultiplier
  linarith only [Real.sqrt_nonneg 2]

private theorem trailingPivot_pos : 0 < optimalMultiplier - 1 := by
  unfold optimalMultiplier
  linarith only [Real.sqrt_nonneg 2]

private theorem real_multiplier_eq {multiplier : ℝ} (lower : 5 / 2 ≤ multiplier)
    (root : multiplier ^ 2 - 5 * multiplier + 17 / 4 = 0) : multiplier = optimalMultiplier := by
  have square : (multiplier - 5 / 2) ^ 2 = Real.sqrt 2 ^ 2 := by
    rw [sqrtTwoSq]
    nlinarith only [root]
  have diff := (sq_eq_sq₀ (sub_nonneg.mpr lower) (Real.sqrt_nonneg 2)).mp square
  unfold optimalMultiplier
  linarith only [diff]

private theorem upperQuadratic_eq_squares (x y z s : ℝ) :
    upperQuadratic optimalMultiplier x y z s =
      ((14 * optimalMultiplier / 17 - 1) * y - (4 * optimalMultiplier / 17) * x) ^ 2 /
        (14 * optimalMultiplier / 17 - 1) +
      ((optimalMultiplier - 1) * z - s / 2) ^ 2 / (optimalMultiplier - 1) := by
  have leadingDet :
      (14 * optimalMultiplier / 17 - 1) * (6 * optimalMultiplier / 17 - 1) -
        (-(4 * optimalMultiplier / 17)) ^ 2 = 0 := by
    nlinarith only [optimalMultiplier_root]
  have trailingDet :
      (optimalMultiplier - 1) * (4 - optimalMultiplier) - (-(1 / 2)) ^ 2 = 0 := by
    nlinarith only [optimalMultiplier_root]
  rw [upperQuadratic_blocks,
    quadratic_eq_div_sq (u := y) (v := x) leadingPivot_pos.ne' leadingDet,
    quadratic_eq_div_sq (u := z) (v := s) trailingPivot_pos.ne' trailingDet]
  ring

/-- The homogeneous upper pencil is nonnegative at exactly the larger root. -/
theorem upperQuadratic_nonneg_iff {multiplier : ℝ} :
    (∀ x y z s : ℝ, 0 ≤ upperQuadratic multiplier x y z s) ↔ multiplier = optimalMultiplier := by
  constructor
  · intro positive
    obtain ⟨lower, root⟩ := multiplier_constraints positive
    exact real_multiplier_eq lower root
  · rintro rfl x y z s
    rw [upperQuadratic_eq_squares]
    exact add_nonneg (div_nonneg (sq_nonneg _) leadingPivot_pos.le)
      (div_nonneg (sq_nonneg _) trailingPivot_pos.le)

theorem optimalMultiplier_irrational : Irrational optimalMultiplier := by
  simpa only [optimalMultiplier, Rat.cast_div, Rat.cast_ofNat] using
    irrational_sqrt_two.ratCast_add (5 / 2)

/-- Even testing the upper quadratic only on rational coordinates excludes every rational
multiplier at the sharp budget. -/
theorem no_rational_upper_multiplier :
    ¬ ∃ multiplier : ℚ, ∀ x y z s : ℚ, 0 ≤ upperQuadratic multiplier x y z s := by
  rintro ⟨q, positive⟩
  obtain ⟨lower, root⟩ := multiplier_constraints positive
  have lowerReal : ((5 / 2 : ℚ) : ℝ) ≤ (q : ℝ) := Rat.cast_le.mpr lower
  have rootReal := congrArg (fun value : ℚ => (value : ℝ)) root
  refine optimalMultiplier_irrational ⟨q, real_multiplier_eq ?_ ?_⟩
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using lowerReal
  · simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_div,
      Rat.cast_ofNat, Rat.cast_zero] using rootReal

/-- The algebraic upper multiplier certifies the energy bound throughout the ellipsoid. -/
theorem normalizedEnergy_le_budget {x y z : ℝ} (inside : parameterEnergy x y z ≤ 1) :
    normalizedEnergy x y z ≤ 17 / 4 := by
  have upper := (upperQuadratic_nonneg_iff.mpr rfl) x y z 1
  rw [upperQuadratic_at_one] at upper
  have positive : 0 ≤ optimalMultiplier := by linarith only [trailingPivot_pos]
  have slack := mul_nonneg positive (sub_nonneg.mpr inside)
  linarith only [upper, slack]

/-- A point on the ellipsoid boundary lies in the upper pencil kernel and attains budget. -/
theorem normalizedEnergy_attains_budget :
    ∃ x y z : ℝ, parameterEnergy x y z = 1 ∧ normalizedEnergy x y z = 17 / 4 := by
  let z := 3 - 2 * Real.sqrt 2
  have sqrtLower : (1 : ℝ) < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (show (1 : ℝ) ^ 2 < 2 by norm_num)
  have sqrtUpper : Real.sqrt 2 < (3 / 2 : ℝ) :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have zNonnegative : 0 ≤ z := by
    dsimp only [z]
    linarith only [sqrtUpper]
  have zUpper : z ≤ 1 := by
    dsimp only [z]
    linarith only [sqrtLower]
  have radius : 0 ≤ 1 - z ^ 2 := by
    apply sub_nonneg.mpr
    simpa only [one_pow] using (sq_le_sq₀ zNonnegative zero_le_one).mpr zUpper
  let a := 14 * optimalMultiplier / 17 - 1
  let b := 4 * optimalMultiplier / 17
  let d := parameterEnergy a b 0
  have dPositive : 0 < d := parameterEnergy_pos (Or.inl leadingPivot_pos.ne')
  let k := Real.sqrt ((1 - z ^ 2) / d)
  let x := a * k
  let y := b * k
  have kSq : k ^ 2 = (1 - z ^ 2) / d := Real.sq_sqrt (div_nonneg radius dPositive.le)
  have onBoundary : parameterEnergy x y z = 1 := by
    calc
      parameterEnergy x y z = d * k ^ 2 + z ^ 2 := by
        dsimp only [x, y, d, parameterEnergy]
        ring
      _ = 1 := by rw [kSq, mul_comm d, div_mul_cancel₀ _ dPositive.ne', sub_add_cancel]
  have leadingKernel :
      (14 * optimalMultiplier / 17 - 1) * y - (4 * optimalMultiplier / 17) * x = 0 := by
    change a * (b * k) - b * (a * k) = 0
    ring
  have trailingKernel : (optimalMultiplier - 1) * z - 1 / 2 = 0 := by
    dsimp only [z, optimalMultiplier]
    nlinarith only [sqrtTwoSq]
  have kernel : upperQuadratic optimalMultiplier x y z 1 = 0 := by
    rw [upperQuadratic_eq_squares, leadingKernel, trailingKernel]
    simp
  refine ⟨x, y, z, onBoundary, ?_⟩
  rw [upperQuadratic_at_one, onBoundary] at kernel
  linarith only [kernel]

/-- The Whitney fixture scales the normalized modal energy by two thirds.
Its exact budget still has no rational upper scalar multiplier. -/
theorem physical_budget_control :
    (∀ x y z : ℝ, parameterEnergy x y z ≤ 1 → (2 / 3) * normalizedEnergy x y z ≤ 17 / 6) ∧
    (∃ x y z : ℝ, parameterEnergy x y z ≤ 1 ∧ (2 / 3) * normalizedEnergy x y z = 17 / 6) ∧
    ¬ ∃ multiplier : ℚ, ∀ x y z s : ℚ,
      0 ≤ multiplier * parameterEnergy x y z + (17 / 6 - multiplier) * s ^ 2 -
        (2 / 3) * (x ^ 2 + y ^ 2 + (z + s / 2) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z inside
    linarith only [normalizedEnergy_le_budget inside]
  · obtain ⟨x, y, z, boundary, energy⟩ := normalizedEnergy_attains_budget
    refine ⟨x, y, z, boundary.le, ?_⟩
    rw [energy]
    norm_num
  · rintro ⟨q, positive⟩
    apply no_rational_upper_multiplier
    refine ⟨(3 / 2) * q, fun x y z s => ?_⟩
    have scale :
        upperQuadratic ((3 / 2) * q) x y z s =
          (3 / 2) * (q * parameterEnergy x y z + (17 / 6 - q) * s ^ 2 -
            (2 / 3) * (x ^ 2 + y ^ 2 + (z + s / 2) ^ 2)) := by
      unfold upperQuadratic
      ring
    rw [scale]
    exact mul_nonneg (by norm_num) (positive x y z s)

section AssembledFixture

open scoped Matrix

/-- Signed work of the full coarse field in the six recorded target modes. -/
def targetWork (v : Fin 6 → R) : Fin 3 → R :=
  (EllipsoidCurlHardCaseData.work.map (fun q => (q : R))) *ᵥ v

/-- Curl energy of the full coarse field from the recorded Gram. -/
def targetCurlEnergy (v : Fin 6 → R) : R :=
  v ⬝ᵥ ((EllipsoidCurlHardCaseData.gram.map (fun q => (q : R))) *ᵥ v)

/-- The recorded source center and directions give a homogeneous signed-work frame. -/
def signedWorkFrame (p : Fin 3 → R) (s : R) : Fin 3 → R :=
  fun i => s * (EllipsoidCurlHardCaseData.center i : R) +
    ((EllipsoidCurlHardCaseData.directions.map (fun q => (q : R))) *ᵥ p) i

/-- Parameter energy from the recorded metric. -/
def assembledParameterEnergy (p : Fin 3 → R) : R :=
  p ⬝ᵥ ((EllipsoidCurlHardCaseData.metric.map (fun q => (q : R))) *ᵥ p)

/-- Lift a signed work vector to full field coordinates with zero constant modes. -/
def workLift (b : Fin 3 → R) : Fin 6 → R := ![0, 0, 0, b 0, b 1, b 2]

/-- All energies of full coarse fields with the declared original signed work. -/
def workFiberEnergies (p : Fin 3 → R) : Set R :=
  {e | ∃ v : Fin 6 → R, targetWork v = signedWorkFrame p 1 ∧ targetCurlEnergy v = e}

private theorem cons_val_five {α : Type*} (x : α) (u : Fin 5 → α) :
    Matrix.vecCons x u 5 = u 4 := rfl

private theorem targetWork_eq (v : Fin 6 → R) : targetWork v = ![v 3, v 4, v 5] := by
  funext i
  fin_cases i <;>
    norm_num [targetWork, EllipsoidCurlHardCaseData.work, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, cons_val_five]

/-- Every prescribed signed work vector is realized by a full coarse field. -/
theorem targetWork_lift (b : Fin 3 → R) : targetWork (workLift b) = b := by
  rw [targetWork_eq]
  funext i
  fin_cases i <;> rfl

variable [CharZero R]

private theorem gram_mulVec_eq (v : Fin 6 → R) :
    (EllipsoidCurlHardCaseData.gram.map (fun q => (q : R))) *ᵥ v =
      ![0, 0, 0, (2 / 3) * v 3, (2 / 3) * v 4, (2 / 3) * v 5] := by
  funext i
  fin_cases i <;>
    norm_num [EllipsoidCurlHardCaseData.gram, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      cons_val_five, Rat.cast_div]

private theorem targetCurlEnergy_eq (v : Fin 6 → R) :
    targetCurlEnergy v = (2 / 3) * ((v 3) ^ 2 + (v 4) ^ 2 + (v 5) ^ 2) := by
  unfold targetCurlEnergy
  rw [gram_mulVec_eq]
  norm_num [dotProduct, Fin.sum_univ_six, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, cons_val_five]
  ring

theorem signedWorkFrame_eq (p : Fin 3 → R) (s : R) :
    signedWorkFrame p s = ![p 0, p 1, p 2 + s / 2] := by
  funext i
  fin_cases i <;>
    norm_num [signedWorkFrame, EllipsoidCurlHardCaseData.center, EllipsoidCurlHardCaseData.directions,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.cons_val, Rat.cast_div]
  ring

theorem assembledParameterEnergy_eq (p : Fin 3 → R) :
    assembledParameterEnergy p = parameterEnergy (p 0) (p 1) (p 2) := by
  norm_num [assembledParameterEnergy, parameterEnergy, EllipsoidCurlHardCaseData.metric,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_two,
    Rat.cast_div]
  ring

/-- The signed work fixes the curl energy of every realizing full coarse field. -/
theorem realizing_curl_energy {v : Fin 6 → R} {p : Fin 3 → R} {s : R}
    (realizes : targetWork v = signedWorkFrame p s) :
    targetCurlEnergy v = (2 / 3) * ((p 0) ^ 2 + (p 1) ^ 2 + (p 2 + s / 2) ^ 2) := by
  rw [targetWork_eq, signedWorkFrame_eq] at realizes
  have x : v 3 = p 0 := congrFun realizes 0
  have y : v 4 = p 1 := congrFun realizes 1
  have z : v 5 = p 2 + s / 2 := congrFun realizes 2
  rw [targetCurlEnergy_eq, x, y, z]

/-- Minimum curl energy over the entire coarse field fiber at the original signed datum. -/
theorem assembled_work_minimum [LinearOrder R] (p : Fin 3 → R) :
    IsLeast (workFiberEnergies p) ((2 / 3) * normalizedEnergy (p 0) (p 1) (p 2)) := by
  refine ⟨⟨workLift (signedWorkFrame p 1), targetWork_lift _, ?_⟩, ?_⟩
  · exact realizing_curl_energy (targetWork_lift _)
  · rintro e ⟨v, realizes, energy⟩
    rw [← energy, realizing_curl_energy realizes]
    exact le_rfl

/-- The maximum of the full coarse field minima is attained at the exact physical budget. -/
theorem assembled_work_maximum :
    IsGreatest {e : ℝ | ∃ p : Fin 3 → ℝ, assembledParameterEnergy p ≤ 1 ∧
      IsLeast (workFiberEnergies p) e} (17 / 6) := by
  obtain ⟨upper, attained, _⟩ := physical_budget_control
  constructor
  · obtain ⟨x, y, z, inside, energy⟩ := attained
    let p : Fin 3 → ℝ := ![x, y, z]
    refine ⟨p, ?_, ?_⟩
    · rw [assembledParameterEnergy_eq]
      exact inside
    · rw [← energy]
      exact assembled_work_minimum p
  · rintro e ⟨p, inside, minimum⟩
    rw [minimum.unique (assembled_work_minimum p)]
    rw [assembledParameterEnergy_eq] at inside
    exact upper _ _ _ inside

/-- The upper pencil of the recorded affine field lift requires an irrational multiplier
at the sharp physical budget. -/
theorem no_rational_assembled_upper_multiplier :
    ¬ ∃ multiplier : ℚ, ∀ (p : Fin 3 → ℚ) (s : ℚ),
      0 ≤ multiplier * assembledParameterEnergy p + (17 / 6 - multiplier) * s ^ 2 -
        targetCurlEnergy (workLift (signedWorkFrame p s)) := by
  rintro ⟨q, positive⟩
  apply physical_budget_control.2.2
  refine ⟨q, fun x y z s => ?_⟩
  have pencil := positive ![x, y, z] s
  rw [assembledParameterEnergy_eq, realizing_curl_energy (targetWork_lift _)] at pencil
  exact pencil

end AssembledFixture

end Max.EllipsoidCurlHardCase

/-- info: 'Max.EllipsoidCurlHardCase.parameterEnergy_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlHardCase.parameterEnergy_pos

/-- info: 'Max.EllipsoidCurlHardCase.upperQuadratic_nonneg_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlHardCase.upperQuadratic_nonneg_iff

/-- info: 'Max.EllipsoidCurlHardCase.optimalMultiplier_irrational' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlHardCase.optimalMultiplier_irrational

/-- info: 'Max.EllipsoidCurlHardCase.no_rational_upper_multiplier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlHardCase.no_rational_upper_multiplier

/-- info: 'Max.EllipsoidCurlHardCase.normalizedEnergy_le_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlHardCase.normalizedEnergy_le_budget

/-- info: 'Max.EllipsoidCurlHardCase.normalizedEnergy_attains_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlHardCase.normalizedEnergy_attains_budget

/-- info: 'Max.EllipsoidCurlHardCase.physical_budget_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlHardCase.physical_budget_control

/-- info: 'Max.EllipsoidCurlHardCase.signedWorkFrame_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlHardCase.signedWorkFrame_eq

/-- info: 'Max.EllipsoidCurlHardCase.assembledParameterEnergy_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlHardCase.assembledParameterEnergy_eq

/-- info: 'Max.EllipsoidCurlHardCase.targetWork_lift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlHardCase.targetWork_lift

/-- info: 'Max.EllipsoidCurlHardCase.realizing_curl_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlHardCase.realizing_curl_energy

/-- info: 'Max.EllipsoidCurlHardCase.assembled_work_minimum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlHardCase.assembled_work_minimum

/-- info: 'Max.EllipsoidCurlHardCase.assembled_work_maximum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlHardCase.assembled_work_maximum

/-- info: 'Max.EllipsoidCurlHardCase.no_rational_assembled_upper_multiplier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlHardCase.no_rational_assembled_upper_multiplier
