import Max.Fracture.FrozenPatchRationalHeatWords
import Max.Fracture.FrozenPatchThreeDrive

/-! # Exact cross-trace parameters and direct endpoint rows

The cross-trace check recognizes an arithmetic heat image by two rational square tests. A
recognized parameter is separate from a physical witness. The endpoint
specialization gives checked rows directly throughout the indicated subinterval.
-/

namespace Max.FrozenPatchThreeDrive.CrossTrace

open Max.FrozenPatchRationalHeatWitness
set_option autoImplicit false

def heatDelta (target : ℚ) : ℚ := 2871 - 1024 * target

def parameterDelta (t : ℚ) : ℚ := 256 * t ^ 2 * (29 - 16 * t ^ 2) / (25 - 16 * t ^ 2)

def targetAt (t : ℚ) : ℚ := (2871 - parameterDelta t) / 1024

/-- Only positive representatives are needed because the heat map is even. -/
def AdmissibleParameter (target t : ℚ) : Prop :=
  0 < heatDelta target ∧ heatDelta target < 4900 / 9 ∧
    0 < t ∧ t ≠ 5 / 4 ∧ targetAt t = target

def InImage (target : ℚ) : Prop := ∃ t : ℚ, AdmissibleParameter target t

theorem heatDelta_bounds_iff (target : ℚ) :
    (0 < heatDelta target ∧ heatDelta target < 4900 / 9) ↔
      20939 / 9216 < target ∧ target < 2871 / 1024 := by
  unfold heatDelta
  constructor <;> rintro ⟨lo, hi⟩ <;> constructor <;> linarith only [lo, hi]

private def discriminant (d : ℚ) : ℚ := (d - 336) ^ 2 + 102400

private def lowerBranch (d root : ℚ) : ℚ := (d + 464 - root) / 512

private def upperBranch (d root : ℚ) : ℚ := (d + 464 + root) / 512

private def squareRoot? (q : ℚ) : Option ℚ :=
  let root := Rat.sqrt q
  if root ^ 2 = q then some root else none

/-- Return the positive parameter from the first exact square branch, if one exists. -/
def recognizeParameter (target : ℚ) : Option ℚ :=
  let d := heatDelta target
  let root := Rat.sqrt (discriminant d)
  if (0 < d ∧ d < 4900 / 9) ∧ root ^ 2 = discriminant d then
    (squareRoot? (lowerBranch d root)).or (squareRoot? (upperBranch d root))
  else none

private theorem sqrt_sq_iff (q : ℚ) : (Rat.sqrt q) ^ 2 = q ↔ ∃ t : ℚ, t ^ 2 = q := by
  simpa only [pow_two] using (Rat.exists_mul_self q).symm

private theorem squareRoot?_sound {q r : ℚ} (ok : squareRoot? q = some r) :
    0 ≤ r ∧ r ^ 2 = q := by
  unfold squareRoot? at ok
  dsimp only at ok
  split at ok
  · rename_i h
    obtain rfl := Option.some.inj ok
    exact ⟨Rat.sqrt_nonneg _, h⟩
  · simp at ok

private theorem squareRoot?_isSome (q : ℚ) :
    (squareRoot? q).isSome = true ↔ ∃ r : ℚ, r ^ 2 = q := by
  rw [← sqrt_sq_iff q]
  by_cases h : (Rat.sqrt q) ^ 2 = q <;> simp [squareRoot?, h]

private def parameterPolynomial (d z : ℚ) : ℚ :=
  4096 * z ^ 2 - (7424 + 16 * d) * z + 25 * d

private theorem complete_square (d z : ℚ) :
    (512 * z - (d + 464)) ^ 2 - discriminant d = 64 * parameterPolynomial d z := by
  unfold discriminant parameterPolynomial
  ring

private theorem polynomial_zero_iff {d z root : ℚ} (hs : root ^ 2 = discriminant d) :
    parameterPolynomial d z = 0 ↔ z = lowerBranch d root ∨ z = upperBranch d root := by
  have completed := complete_square d z
  have squared : parameterPolynomial d z = 0 ↔ (512 * z - (d + 464)) ^ 2 = root ^ 2 := by
    constructor <;> intro h <;> linarith only [completed, hs, h]
  rw [squared, sq_eq_sq_iff_eq_or_eq_neg]
  unfold lowerBranch upperBranch
  constructor <;> rintro (h | h)
  · exact Or.inr (by linarith only [h])
  · exact Or.inl (by linarith only [h])
  · exact Or.inr (by linarith only [h])
  · exact Or.inl (by linarith only [h])

private theorem denominator_ne_zero {t : ℚ} (ht : 0 < t) (hpole : t ≠ 5 / 4) :
    25 - 16 * t ^ 2 ≠ 0 := by
  intro hz
  have h : (4 * t - 5) * (4 * t + 5) = 0 := by linear_combination -hz
  rcases mul_eq_zero.mp h with h | h
  · exact hpole (by linarith only [h])
  · linarith only [ht, h]

private theorem targetAt_iff_polynomial {target t : ℚ} (den : 25 - 16 * t ^ 2 ≠ 0) :
    targetAt t = target ↔ parameterPolynomial (heatDelta target) (t ^ 2) = 0 := by
  have delta_eq : targetAt t = target ↔ parameterDelta t = heatDelta target := by
    unfold targetAt heatDelta
    constructor <;> intro h <;> linarith only [h]
  rw [delta_eq, parameterDelta, div_eq_iff den]
  unfold parameterPolynomial
  constructor <;> intro h <;> linear_combination -h

private theorem parameter_guards {d t : ℚ} (hd : 0 < d) (ht : 0 ≤ t)
    (h : parameterPolynomial d (t ^ 2) = 0) : 0 < t ∧ t ≠ 5 / 4 := by
  refine ⟨lt_of_le_of_ne ht ?_, ?_⟩
  · rintro rfl
    norm_num [parameterPolynomial] at h
    linarith only [hd, h]
  · rintro rfl
    norm_num [parameterPolynomial] at h
    linarith only [h]

theorem recognizeParameter_sound {target t : ℚ} (ok : recognizeParameter target = some t) :
    AdmissibleParameter target t := by
  unfold recognizeParameter at ok
  dsimp only at ok
  split at ok
  · rename_i guards
    let d := heatDelta target
    let root := Rat.sqrt (discriminant d)
    have branches := Option.or_eq_some_iff.mp ok
    have loc : 0 ≤ t ∧ (t ^ 2 = lowerBranch d root ∨ t ^ 2 = upperBranch d root) := by
      rcases branches with lo | ⟨_, hi⟩
      · obtain ⟨nonneg, eq⟩ := squareRoot?_sound lo
        exact ⟨nonneg, Or.inl eq⟩
      · obtain ⟨nonneg, eq⟩ := squareRoot?_sound hi
        exact ⟨nonneg, Or.inr eq⟩
    have poly := (polynomial_zero_iff guards.2).mpr loc.2
    obtain ⟨positive, not_pole⟩ := parameter_guards guards.1.1 loc.1 poly
    exact ⟨guards.1.1, guards.1.2, positive, not_pole,
      (targetAt_iff_polynomial (denominator_ne_zero positive not_pole)).mpr poly⟩
  · simp at ok

theorem recognizeParameter_iff (target : ℚ) :
    (recognizeParameter target).isSome = true ↔ InImage target := by
  constructor
  · intro ok
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨t, recognizeParameter_sound ht⟩
  · rintro ⟨t, lo, hi, positive, not_pole, eq⟩
    let d := heatDelta target
    let root := Rat.sqrt (discriminant d)
    have poly := (targetAt_iff_polynomial (denominator_ne_zero positive not_pole)).mp eq
    have hs : root ^ 2 = discriminant d := (sqrt_sq_iff _).mpr
      ⟨512 * t ^ 2 - (d + 464), by linarith only [complete_square d (t ^ 2), poly]⟩
    unfold recognizeParameter
    dsimp only
    rw [if_pos ⟨⟨lo, hi⟩, hs⟩, Option.isSome_or, Bool.or_eq_true]
    rcases (polynomial_zero_iff hs).mp poly with h | h
    · exact Or.inl ((squareRoot?_isSome _).mpr ⟨t, h⟩)
    · exact Or.inr ((squareRoot?_isSome _).mpr ⟨t, h⟩)

def left (t : ℚ) : ℚ := (432 * t ^ 2 - 275) / (24 * (16 * t ^ 2 - 25))

def middle (t : ℚ) : ℚ := (384 * t ^ 3 - 336 * t ^ 2 + 875) / (192 * t * (4 * t + 5))

def atoms (t : ℚ) : Fin 3 → Atom := interpolate (left t) (middle t) 1

/-- The endpoint chart lies on the prescribed quartic wherever its formulas are defined. -/
theorem endpoint_quartic {t : ℚ} (nonzero : t ≠ 0) (den : 25 - 16 * t ^ 2 ≠ 0) :
    quartic (left t) (middle t) 1 = 29 / 4 - 2 * targetAt t := by
  have factor : 16 * t ^ 2 - 25 = (4 * t - 5) * (4 * t + 5) := by ring
  have factor' : 25 - 16 * t ^ 2 = -((4 * t - 5) * (4 * t + 5)) := by ring
  have factors : (4 * t - 5) * (4 * t + 5) ≠ 0 := by simpa only [factor', neg_ne_zero] using den
  unfold quartic left middle targetAt parameterDelta
  rw [factor, factor']
  generalize hm : 4 * t - 5 = m at *
  generalize hp : 4 * t + 5 = p at *
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring_nf
  field_simp [nonzero, left_ne_zero_of_mul factors, right_ne_zero_of_mul factors]
  rw [← hm, ← hp]
  ring

private theorem left_bounds {t : ℚ} (ht : t ∈ Set.Icc (3 / 4 : ℚ) 1) :
    -157 / 216 ≤ left t ∧ left t ≤ 1 / 12 := by
  have sqLo : (3 / 4 : ℚ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht.1 2
  have sqHi : t ^ 2 ≤ (1 : ℚ) ^ 2 := pow_le_pow_left₀ (by linarith only [ht.1]) ht.2 2
  have den : 24 * (16 * t ^ 2 - 25) < 0 := by linarith only [sqHi]
  unfold left
  refine ⟨(le_div_iff_of_neg den).mpr ?_, (div_le_iff_of_neg den).mpr ?_⟩
  · linarith only [sqHi]
  · linarith only [sqLo]

private theorem middle_bounds {t : ℚ} (ht : t ∈ Set.Icc (3 / 4 : ℚ) 1) :
    923 / 1728 ≤ middle t ∧ middle t ≤ 53 / 72 := by
  have pos : 0 < t := by linarith only [ht.1]
  have sqHi : t ^ 2 ≤ (1 : ℚ) ^ 2 := pow_le_pow_left₀ pos.le ht.2 2
  have den : 0 < 192 * t * (4 * t + 5) := by positivity
  have loFactor : 3456 * t ^ 2 - 3260 * t - 7875 ≤ 0 := by
    linarith only [sqHi, pos.le]
  have loProduct : 0 ≤ (t - 1) * (3456 * t ^ 2 - 3260 * t - 7875) :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.2) loFactor
  have hiFactor : 0 ≤ -288 * t ^ 2 + 460 * t + 875 := by linarith only [sqHi, pos.le]
  have hiProduct : 0 ≤ (4 * t - 3) * (-288 * t ^ 2 + 460 * t + 875) :=
    mul_nonneg (by linarith only [ht.1]) hiFactor
  unfold middle
  refine ⟨(le_div_iff₀ den).mpr ?_, (div_le_iff₀ den).mpr ?_⟩
  · nlinarith only [loProduct]
  · nlinarith only [hiProduct]

private def rightNumerator (t : ℚ) : ℚ :=
  18432 * t ^ 5 - 34560 * t ^ 4 - 13440 * t ^ 3 + 14400 * t ^ 2 - 24000 * t + 21875

private theorem rightNumerator_neg {t : ℚ} (ht : t ∈ Set.Icc (3 / 4 : ℚ) 1) :
    rightNumerator t < 0 := by
  let z := 4 * t - 3
  have lo : 0 ≤ z := by dsimp only [z]; linarith only [ht.1]
  have hi : z ≤ 1 := by dsimp only [z]; linarith only [ht.2]
  have fourth : z ^ 4 ≤ z ^ 3 := pow_le_pow_of_le_one lo hi (by decide)
  have fifth : z ^ 5 ≤ z ^ 3 := pow_le_pow_of_le_one lo hi (by decide)
  have eq : rightNumerator t =
      18 * z ^ 5 + 135 * z ^ 4 - 210 * z ^ 3 - 3420 * z ^ 2 - 13560 * z - 256 := by
    unfold rightNumerator z
    ring
  rw [eq]
  linarith only [lo, sq_nonneg z, pow_nonneg lo 3, fourth, fifth]

private theorem right_positive {t : ℚ} (ht : t ∈ Set.Icc (3 / 4 : ℚ) 1) :
    0 < weightNumerator (left t) (middle t) := by
  have pos : 0 < t := by linarith only [ht.1]
  have minus : 4 * t - 5 < 0 := by linarith only [ht.2]
  have plus : 0 < 4 * t + 5 := by positivity
  have eq : weightNumerator (left t) (middle t) =
      rightNumerator t / (144 * t * (4 * t - 5) * (4 * t + 5) ^ 2) := by
    unfold weightNumerator left middle rightNumerator
    rw [show 16 * t ^ 2 - 25 = (4 * t - 5) * (4 * t + 5) by ring]
    generalize hm : 4 * t - 5 = m at *
    generalize hp : 4 * t + 5 = p at *
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring_nf
    field_simp [pos.ne', minus.ne, plus.ne']
    rw [← hm, ← hp]
    ring
  rw [eq]
  exact div_pos_of_neg_of_neg (rightNumerator_neg ht)
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) minus) (by positivity))

theorem endpoint_physical {t : ℚ} (ht : t ∈ Set.Icc (3 / 4 : ℚ) 1) :
    Physical (left t) (middle t) 1 := by
  obtain ⟨lo, hi⟩ := left_bounds ht
  obtain ⟨midLo, midHi⟩ := middle_bounds ht
  refine ⟨by linarith only [lo], by linarith only [hi, midLo], by linarith only [midHi],
    le_rfl, ?_, ?_, right_positive ht⟩
  · unfold weightNumerator
    linarith only [midLo]
  · unfold weightNumerator
    linarith only [hi]

/-- The direct construction accepts throughout the closed parameter interval. -/
theorem checked_at {t : ℚ} (ht : t ∈ Set.Icc (3 / 4 : ℚ) 1) :
    check (atoms t) (targetAt t) = true := by
  have pos : 0 < t := by linarith only [ht.1]
  have pole : t ≠ 5 / 4 := by linarith only [ht.2]
  exact interpolate_checked (endpoint_physical ht)
    (endpoint_quartic pos.ne' (denominator_ne_zero pos pole))

theorem direct_inImage {t : ℚ} (ht : t ∈ Set.Icc (3 / 4 : ℚ) 1) : InImage (targetAt t) := by
  have pos : 0 < t := by linarith only [ht.1]
  have pole : t ≠ 5 / 4 := by linarith only [ht.2]
  have sqHi : t ^ 2 ≤ (1 : ℚ) ^ 2 := pow_le_pow_left₀ pos.le ht.2 2
  have den : 0 < 25 - 16 * t ^ 2 := by linarith only [sqHi]
  have heat_eq : heatDelta (targetAt t) = parameterDelta t := by
    unfold heatDelta targetAt
    ring
  refine ⟨t, ?_, ?_, pos, pole, rfl⟩ <;> rw [heat_eq] <;> unfold parameterDelta
  · exact div_pos (mul_pos (by positivity) (by linarith only [sqHi])) den
  · apply (div_lt_iff₀ den).mpr
    nlinarith only [sqHi, sq_nonneg (1 - t ^ 2)]

theorem recognize_lower_control : recognizeParameter (118891 / 46080) = some (5 / 6) := by
  decide +kernel

theorem recognize_upper_control :
    let d := heatDelta (27549 / 11264)
    let root := Rat.sqrt (discriminant d)
    lowerBranch d root = 175 / 176 ∧ squareRoot? (lowerBranch d root) = none ∧
      upperBranch d root = 9 / 4 ∧ recognizeParameter (27549 / 11264) = some (3 / 2) ∧
      check (atoms (3 / 2)) (27549 / 11264) = false := by
  decide +kernel

theorem recognize_miss_control : recognizeParameter (13 / 5) = none := by decide +kernel

theorem recognize_heat_endpoints :
    recognizeParameter (20939 / 9216) = none ∧ recognizeParameter (2871 / 1024) = none := by
  decide +kernel

theorem direct_control_checked : check (atoms (5 / 6)) (118891 / 46080) = true := by
  decide +kernel

theorem direct_parameter_endpoints_checked :
    check (atoms (3 / 4)) (2691 / 1024) = true ∧
      check (atoms 1) (22511 / 9216) = true := by decide +kernel

/-- The archived producer evaluates the section at `8/9` and doubles once. -/
private def doubledProposal : Option (ℚ × ℚ × ℚ) :=
  let t : ℚ := 5 / 8
  let u : ℚ := 8 / 9
  let k := 8 * u - 5
  if k = 0 ∨ 25 - 16 * t ^ 2 = 0 ∨ 4 * t - 5 = 0 then none else
    let r := (40 * u - 29) / (8 * k)
    let e := u + 3 * r
    let fourth := 29 / 4 - 2 * targetAt t
    let h := (fourth - (841 / 512 + (u + r) ^ 2 / 2)) / k
    let ratio := (29 - 16 * t ^ 2) / (25 - 16 * t ^ 2)
    let offset := t / 2 - r
    let norm := offset ^ 2 - ((4 * t - 5) / 8) ^ 2 * ratio
    if norm = 0 ∨ h = 0 ∨ e ^ 3 = 27 * h then none else
      let slope := (10 * r - 4 * t ^ 2) / (4 * t - 5)
      let intercept := h * (4 * t + 5) / (4 * t - 5)
      let x := slope ^ 2 + e * slope - 2 * h * offset / norm
      let y := -(slope + e) * x - intercept - h
      let tangentDen := 2 * y + e * x + h
      if y ^ 2 + e * x * y + h * y ≠ x ^ 3 ∨ tangentDen = 0 then none else
        let tangent := (3 * x ^ 2 - e * y) / tangentDen
        let x₂ := tangent ^ 2 + e * tangent - 2 * x
        let y₂ := -(tangent + e) * x₂ - (y - tangent * x) - h
        if x₂ = 0 ∨ y₂ ^ 2 + e * x₂ * y₂ + h * y₂ ≠ x₂ ^ 3 then none else
          let a := r + y₂ / x₂
          let b := r + h / x₂
          some (min a b, max a b, u)

theorem multiplication_control_nodes :
    doubledProposal = some (-157161 / 451820, 8620523 / 13741560, 8 / 9) := by decide +kernel

theorem multiplication_control_recognized :
    recognizeParameter (8249 / 3072) = some (5 / 8) ∧
      check (atoms (5 / 8)) (8249 / 3072) = false := by decide +kernel

namespace MultiplicationControl

open FrozenPatchRationalHeatWords (AtomNumerators Denominator decodeAtoms)

def driveDenominator : Denominator := ⟨398505240, by decide⟩

def weightDenominator : Denominator := ⟨7024243667473147573637, by decide⟩

def heatNumerator : ℤ := 8249

def heatDenominator : Denominator := ⟨3072, by decide⟩

def words : Fin 3 → AtomNumerators := ![
  ⟨-138616002, 2940827008569961759120⟩,
  ⟨249995167, 42789780769685435385480⟩,
  ⟨354226880, 10463341561529783444496⟩]

theorem words_checked :
    FrozenPatchRationalHeatWords.check driveDenominator weightDenominator words
      heatNumerator heatDenominator = true := by decide +kernel

theorem decoded_drives (i : Fin 3) :
    (decodeAtoms driveDenominator weightDenominator words i).drive =
      nodes (-157161 / 451820) (8620523 / 13741560) (8 / 9) i := by
  fin_cases i <;> decide +kernel

theorem inputs_fit_i128 :
    let fits (word : ℤ) := -(2 ^ 127 : ℤ) ≤ word ∧ word < 2 ^ 127
    fits (driveDenominator : ℤ) ∧ fits (weightDenominator : ℤ) ∧
      fits heatNumerator ∧ fits (heatDenominator : ℤ) ∧
      ∀ i, fits (words i).drive ∧ fits (words i).weight := by
  decide +kernel

/-- Width of the left side of the direct scaled fourth-moment comparison. -/
theorem fourth_moment_width :
    let comparison := 4 * (heatDenominator : ℤ) * FrozenPatchRationalHeatWords.moment words 4
    2 ^ 201 ≤ comparison ∧ comparison < 2 ^ 202 := by decide +kernel

end MultiplicationControl

theorem multiplication_control_checked :
    check (interpolate (-157161 / 451820) (8620523 / 13741560) (8 / 9)) (8249 / 3072) = true := by
  have replay := (FrozenPatchRationalHeatWords.check_iff _ _ _ _ _).mp
    MultiplicationControl.words_checked
  have target : FrozenPatchRationalHeatWords.decodeHeat MultiplicationControl.heatNumerator
      MultiplicationControl.heatDenominator = 8249 / 3072 := by decide +kernel
  obtain ⟨_, _, rows⟩ := (fits_iff_quartic MultiplicationControl.decoded_drives).mp replay
  rw [rows, target] at replay
  exact check_iff.mpr replay

end Max.FrozenPatchThreeDrive.CrossTrace

/-- info: 'Max.FrozenPatchThreeDrive.CrossTrace.recognizeParameter_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchThreeDrive.CrossTrace.recognizeParameter_iff

/-- info: 'Max.FrozenPatchThreeDrive.CrossTrace.checked_at' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchThreeDrive.CrossTrace.checked_at

/-- info: 'Max.FrozenPatchThreeDrive.CrossTrace.multiplication_control_checked' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchThreeDrive.CrossTrace.multiplication_control_checked
