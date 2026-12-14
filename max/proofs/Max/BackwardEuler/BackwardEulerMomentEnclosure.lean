import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed dyadic enclosures for sparse moment replay

The input node is a rational in the unit interval. Scaled integer endpoints
enclose it before binary powering, and directed integer division keeps all
intermediate endpoints on a single dyadic grid. Exact nonnegative masses then
give a local moment enclosure with the same width budget as each node's power.
-/

namespace Max.BackwardEulerMomentEnclosure

open scoped BigOperators

set_option autoImplicit false

/-- The integer denominator of the precision grid. -/
def gridSize (precision : ℕ) : ℤ := 2 ^ precision

theorem gridSize_pos (precision : ℕ) : 0 < gridSize precision := by
  unfold gridSize
  positivity

private theorem gridSize_rat_pos (precision : ℕ) : (0 : ℚ) < (gridSize precision : ℚ) :=
  Int.cast_pos.mpr (gridSize_pos precision)

/-- The distance between adjacent grid points. -/
def spacing (precision : ℕ) : ℚ := 1 / (gridSize precision : ℚ)

theorem spacing_eq (precision : ℕ) : spacing precision = 1 / (2 : ℚ) ^ precision := by
  simp [spacing, gridSize]

theorem spacing_pos (precision : ℕ) : 0 < spacing precision :=
  div_pos zero_lt_one (gridSize_rat_pos precision)

/-- Grid numerators of an interval contained in the unit interval. -/
structure DyadicInterval (precision : ℕ) where
  lo : ℤ
  hi : ℤ
  lo_nonneg : 0 ≤ lo
  lo_le_hi : lo ≤ hi
  hi_le_gridSize : hi ≤ gridSize precision

namespace DyadicInterval

variable {precision : ℕ}

def lower (A : DyadicInterval precision) : ℚ := (A.lo : ℚ) / (gridSize precision : ℚ)

def upper (A : DyadicInterval precision) : ℚ := (A.hi : ℚ) / (gridSize precision : ℚ)

def width (A : DyadicInterval precision) : ℚ := A.upper - A.lower

def Contains (A : DyadicInterval precision) (x : ℚ) : Prop := A.lower ≤ x ∧ x ≤ A.upper

theorem lower_nonneg (A : DyadicInterval precision) : 0 ≤ A.lower :=
  div_nonneg (by exact_mod_cast A.lo_nonneg) (gridSize_rat_pos precision).le

theorem lower_le_upper (A : DyadicInterval precision) : A.lower ≤ A.upper :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr A.lo_le_hi) (gridSize_rat_pos precision).le

theorem upper_le_one (A : DyadicInterval precision) : A.upper ≤ 1 :=
  (div_le_one (gridSize_rat_pos precision)).mpr (Int.cast_le.mpr A.hi_le_gridSize)

private theorem floor_int_div (n d : ℤ) (hd : 0 < d) :
    ⌊(n : ℚ) / (d : ℚ)⌋ = n / d := by
  rw [Int.floor_div_cast_of_nonneg hd.le, Int.floor_intCast]

private theorem ceil_int_div (n d : ℤ) (hd : 0 < d) :
    ⌈(n : ℚ) / (d : ℚ)⌉ = (n + d - 1) / d := by
  let q := (n + d - 1) / d
  have hq : q * d ≤ n + d - 1 ∧ n + d - 1 < q * d + d :=
    (Int.ediv_eq_iff_of_pos hd).mp rfl
  have hd' : (0 : ℚ) < (d : ℚ) := Int.cast_pos.mpr hd
  apply Int.ceil_eq_iff.mpr
  constructor
  · rw [lt_div_iff₀ hd']
    have bound : (q - 1) * d < n := by rw [sub_mul, one_mul]; omega
    exact_mod_cast bound
  · rw [div_le_iff₀ hd']
    have bound : n ≤ q * d := by omega
    exact_mod_cast bound

/-- Round two scaled endpoints with a common positive denominator.
The lower bound is already nonnegative. Clip the upper bound to the grid. -/
private def round (precision : ℕ) (low high denominator : ℤ) (positive : 0 < denominator)
    (nonneg : 0 ≤ low) (ordered : low ≤ high) (bounded : high ≤ gridSize precision * denominator) :
    DyadicInterval precision where
  lo := low / denominator
  hi := min (gridSize precision) ((high + denominator - 1) / denominator)
  lo_nonneg := Int.ediv_nonneg nonneg positive.le
  lo_le_hi := by
    apply le_min
    · exact Int.ediv_le_of_le_mul positive (ordered.trans bounded)
    · rw [← floor_int_div _ _ positive, ← ceil_int_div _ _ positive]
      exact (Int.floor_mono (div_le_div_of_nonneg_right (Int.cast_le.mpr ordered)
        (by exact_mod_cast positive.le))).trans (Int.floor_le_ceil _)
  hi_le_gridSize := min_le_left _ _

private theorem round_hi (p : ℕ) (lo hi den : ℤ) (hd : 0 < den)
    (hlo : 0 ≤ lo) (horder : lo ≤ hi) (hhi : hi ≤ gridSize p * den) :
    (round p lo hi den hd hlo horder hhi).hi = ⌈(hi : ℚ) / (den : ℚ)⌉ := by
  rw [ceil_int_div _ _ hd]
  apply min_eq_right
  apply (Int.ediv_le_iff_le_mul hd).mpr
  omega

private theorem lower_rounds {A : DyadicInterval precision} {x : ℚ}
    (rounds : A.lo = ⌊(gridSize precision : ℚ) * x⌋) :
    A.lower ≤ x ∧ x - spacing precision < A.lower := by
  have hp := gridSize_rat_pos precision
  unfold lower spacing
  constructor
  · rw [div_le_iff₀ hp, rounds, mul_comm x]
    exact Int.floor_le _
  · rw [lt_div_iff₀ hp, rounds, sub_mul, div_mul_cancel₀ _ hp.ne', mul_comm x]
    exact Int.sub_one_lt_floor _

private theorem upper_rounds {A : DyadicInterval precision} {x : ℚ}
    (rounds : A.hi = ⌈(gridSize precision : ℚ) * x⌉) :
    x ≤ A.upper ∧ A.upper < x + spacing precision := by
  have hp := gridSize_rat_pos precision
  unfold upper spacing
  constructor
  · rw [le_div_iff₀ hp, rounds, mul_comm x]
    exact Int.le_ceil _
  · rw [div_lt_iff₀ hp, rounds, add_mul, div_mul_cancel₀ _ hp.ne', mul_comm x]
    exact Int.ceil_lt_add_one _

private theorem scaled_rat (precision : ℕ) (x : ℚ) :
    ((gridSize precision * x.num : ℤ) : ℚ) / x.den = (gridSize precision : ℚ) * x := by
  rw [Int.cast_mul, mul_div_assoc, Rat.num_div_den]

/-- Enclose a rational node by integer divisions of its scaled numerator. -/
def ofRat (precision : ℕ) (x : ℚ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : DyadicInterval precision := by
  have hden : 0 < (x.den : ℤ) := Int.natCast_pos.mpr x.den_pos
  apply round precision (gridSize precision * x.num) (gridSize precision * x.num) x.den hden
  · exact mul_nonneg (gridSize_pos precision).le (Rat.num_nonneg.mpr hx₀)
  · exact le_rfl
  · rw [← Int.cast_le (R := ℚ), Int.cast_mul (gridSize precision) (x.den : ℤ), Int.cast_natCast,
      ← div_le_iff₀ (Nat.cast_pos.mpr x.den_pos)]
    exact (scaled_rat precision x).trans_le
      (mul_le_of_le_one_right (gridSize_rat_pos precision).le hx₁)

theorem ofRat_lo (precision : ℕ) (x : ℚ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (ofRat precision x hx₀ hx₁).lo = ⌊(gridSize precision : ℚ) * x⌋ := by
  unfold ofRat
  change gridSize precision * x.num / (x.den : ℤ) = _
  rw [← floor_int_div _ _ (Int.natCast_pos.mpr x.den_pos), Int.cast_natCast, scaled_rat]

theorem ofRat_hi (precision : ℕ) (x : ℚ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (ofRat precision x hx₀ hx₁).hi = ⌈(gridSize precision : ℚ) * x⌉ := by
  unfold ofRat
  rw [round_hi, Int.cast_natCast, scaled_rat]

theorem ofRat_contains (precision : ℕ) (x : ℚ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (ofRat precision x hx₀ hx₁).Contains x :=
  ⟨(lower_rounds (ofRat_lo precision x hx₀ hx₁)).1,
    (upper_rounds (ofRat_hi precision x hx₀ hx₁)).1⟩

theorem ofRat_width (precision : ℕ) (x : ℚ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (ofRat precision x hx₀ hx₁).width ≤ spacing precision := by
  rw [width, upper, lower, ← sub_div, spacing, div_le_div_iff_of_pos_right
    (gridSize_rat_pos precision), ofRat_lo, ofRat_hi]
  have ticks : ⌈(gridSize precision : ℚ) * x⌉ - ⌊(gridSize precision : ℚ) * x⌋ ≤ 1 := by
    have bound := Int.ceil_le_floor_add_one ((gridSize precision : ℚ) * x)
    omega
  exact_mod_cast ticks

/-- Directed multiplication at fixed precision by scaled integer division. -/
def mul (A C : DyadicInterval precision) : DyadicInterval precision := by
  have hA := A.lo_nonneg.trans A.lo_le_hi
  apply round precision (A.lo * C.lo) (A.hi * C.hi) (gridSize precision) (gridSize_pos precision)
  · exact mul_nonneg A.lo_nonneg C.lo_nonneg
  · exact mul_le_mul A.lo_le_hi C.lo_le_hi C.lo_nonneg hA
  · exact mul_le_mul A.hi_le_gridSize C.hi_le_gridSize
      (C.lo_nonneg.trans C.lo_le_hi) (gridSize_pos precision).le

private theorem scaled_product (lo hi : ℤ) :
    ((lo * hi : ℤ) : ℚ) / (gridSize precision : ℚ) =
      (gridSize precision : ℚ) *
        ((lo : ℚ) / (gridSize precision : ℚ) * ((hi : ℚ) / (gridSize precision : ℚ))) := by
  rw [Int.cast_mul]
  field_simp [(gridSize_rat_pos precision).ne']

theorem mul_lo (A C : DyadicInterval precision) :
    (A.mul C).lo = ⌊(gridSize precision : ℚ) * (A.lower * C.lower)⌋ := by
  change A.lo * C.lo / gridSize precision = _
  rw [← floor_int_div _ _ (gridSize_pos precision), scaled_product, lower, lower]

theorem mul_hi (A C : DyadicInterval precision) :
    (A.mul C).hi = ⌈(gridSize precision : ℚ) * (A.upper * C.upper)⌉ := by
  unfold mul
  rw [round_hi, scaled_product, upper, upper]

theorem mul_contains (A C : DyadicInterval precision) {x y : ℚ}
    (hx : A.Contains x) (hy : C.Contains y) : (A.mul C).Contains (x * y) :=
  ⟨(lower_rounds (mul_lo A C)).1.trans
      (mul_le_mul hx.1 hy.1 C.lower_nonneg (A.lower_nonneg.trans hx.1)),
    (mul_le_mul hx.2 hy.2 (C.lower_nonneg.trans hy.1)
        (A.lower_nonneg.trans A.lower_le_upper)).trans (upper_rounds (mul_hi A C)).1⟩

theorem mul_width (A C : DyadicInterval precision) :
    (A.mul C).width ≤ A.width + C.width + 2 * spacing precision := by
  have raw : A.upper * C.upper - A.lower * C.lower ≤ A.width + C.width := by
    calc
      _ = (A.upper - A.lower) * C.upper + A.lower * (C.upper - C.lower) := by ring
      _ ≤ (A.upper - A.lower) * 1 + 1 * (C.upper - C.lower) :=
        add_le_add (mul_le_mul_of_nonneg_left C.upper_le_one (sub_nonneg.mpr A.lower_le_upper))
          (mul_le_mul_of_nonneg_right (A.lower_le_upper.trans A.upper_le_one)
            (sub_nonneg.mpr C.lower_le_upper))
      _ = _ := by simp [width]
  unfold width at raw ⊢
  linarith only [raw, (lower_rounds (mul_lo A C)).2, (upper_rounds (mul_hi A C)).2]

/-- The exact interval for grid point zero. -/
def zero (precision : ℕ) : DyadicInterval precision :=
  ⟨0, 0, le_rfl, le_rfl, (gridSize_pos precision).le⟩

/-- The exact interval for grid point one. -/
def one (precision : ℕ) : DyadicInterval precision :=
  ⟨gridSize precision, gridSize precision, (gridSize_pos precision).le, le_rfl, le_rfl⟩

@[simp] theorem zero_lower (precision : ℕ) : (zero precision).lower = 0 := by
  simp [zero, lower]

@[simp] theorem zero_upper (precision : ℕ) : (zero precision).upper = 0 := by
  simp [zero, upper]

@[simp] theorem zero_width (precision : ℕ) : (zero precision).width = 0 := by
  simp [width]

@[simp] theorem one_lower (precision : ℕ) : (one precision).lower = 1 := by
  simp [one, lower, (gridSize_rat_pos precision).ne']

@[simp] theorem one_upper (precision : ℕ) : (one precision).upper = 1 := by
  simp [one, upper, (gridSize_rat_pos precision).ne']

@[simp] theorem one_width (precision : ℕ) : (one precision).width = 0 := by
  simp [width]

/-- Reuse the interval computed for the half degree and count directed products. -/
def powWithCount (A : DyadicInterval precision) (degree : ℕ) : DyadicInterval precision × ℕ :=
  if degree = 0 then (one precision, 0)
  else if degree = 1 then (A, 0)
  else
    let half := A.powWithCount (degree / 2)
    let square := half.1.mul half.1
    if degree % 2 = 0 then (square, half.2 + 1)
    else (square.mul A, half.2 + 2)
termination_by degree
decreasing_by omega

@[simp] theorem powWithCount_zero (A : DyadicInterval precision) :
    A.powWithCount 0 = (one precision, 0) := by
  rw [powWithCount, if_pos rfl]

@[simp] theorem powWithCount_one (A : DyadicInterval precision) :
    A.powWithCount 1 = (A, 0) := by
  rw [powWithCount, if_neg (by decide : (1 : ℕ) ≠ 0), if_pos rfl]

private theorem powWithCount_step (A : DyadicInterval precision) {d : ℕ} (hd : 1 < d) :
    A.powWithCount d =
      let half := A.powWithCount (d / 2)
      let square := half.1.mul half.1
      if d % 2 = 0 then (square, half.2 + 1) else (square.mul A, half.2 + 2) := by
  rw [powWithCount, if_neg (by omega : d ≠ 0), if_neg (by omega : d ≠ 1)]

/-- One halving advances one binary digit and uses at most two products. -/
theorem powWithCount_multiplications (A : DyadicInterval precision) (degree : ℕ) :
    (A.powWithCount degree).2 ≤ 2 * Nat.log 2 degree := by
  induction degree using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : 1 < d
    · have half := ih (d / 2) (by omega)
      rw [powWithCount_step A hd, Nat.log_of_one_lt_of_le (by decide : 1 < 2)
        (show 2 ≤ d by omega)]
      split <;> dsimp only <;> omega
    · have small : d = 0 ∨ d = 1 := by omega
      rcases small with rfl | rfl <;> simp

private theorem powWithCount_spec (A : DyadicInterval precision) {x : ℚ} (hx : A.Contains x)
    (baseWidth : A.width ≤ spacing precision) {degree : ℕ} (positive : 0 < degree) :
    (A.powWithCount degree).1.Contains (x ^ degree) ∧
      (A.powWithCount degree).1.width ≤ (3 * (degree : ℚ) - 2) * spacing precision := by
  induction degree using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d = 1
    · subst d
      simpa [show (3 : ℚ) - 2 = 1 by norm_num] using And.intro hx baseWidth
    · have large : 1 < d := by omega
      let half := (A.powWithCount (d / 2)).1
      let square := half.mul half
      obtain ⟨halfContains, halfWidth⟩ := ih (d / 2) (by omega) (by omega)
      have squareContains : square.Contains (x ^ (2 * (d / 2))) := by
        rw [mul_comm 2, pow_mul, pow_two]
        exact half.mul_contains half halfContains halfContains
      have squareWidth : square.width ≤ (6 * ((d / 2 : ℕ) : ℚ) - 2) * spacing precision := by
        have step := half.mul_width half
        change half.width ≤ _ at halfWidth
        change square.width ≤ _ at step
        linarith only [step, halfWidth]
      by_cases even : d % 2 = 0
      · have result : (A.powWithCount d).1 = square := by rw [powWithCount_step A large, if_pos even]
        have degreeEq : d = 2 * (d / 2) := by omega
        have degreeCast : (d : ℚ) = 2 * ((d / 2 : ℕ) : ℚ) := by exact_mod_cast degreeEq
        rw [result]
        refine ⟨?_, ?_⟩
        · simpa only [← degreeEq] using squareContains
        · rw [degreeCast]
          linarith only [squareWidth]
      · have result : (A.powWithCount d).1 = square.mul A := by
          rw [powWithCount_step A large, if_neg even]
        have degreeEq : d = 2 * (d / 2) + 1 := by omega
        have degreeCast : (d : ℚ) = 2 * ((d / 2 : ℕ) : ℚ) + 1 := by exact_mod_cast degreeEq
        rw [result]
        refine ⟨?_, ?_⟩
        · have step := square.mul_contains A squareContains hx
          rwa [← pow_succ, ← degreeEq] at step
        · rw [degreeCast]
          linarith only [square.mul_width A, squareWidth, baseWidth]

end DyadicInterval

/-- Enclose the original rational node and compute the requested binary power.
The second component counts directed interval multiplications. -/
def powerWithCount (precision : ℕ) (x : ℚ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (degree : ℕ) :
    DyadicInterval precision × ℕ :=
  if degree = 0 then (DyadicInterval.one precision, 0)
  else if x = 0 then (DyadicInterval.zero precision, 0)
  else if x = 1 then (DyadicInterval.one precision, 0)
  else (DyadicInterval.ofRat precision x hx₀ hx₁).powWithCount degree

/-- The directed result evaluated for the exact input rational. -/
def power (precision : ℕ) (x : ℚ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (degree : ℕ) :
    DyadicInterval precision :=
  (powerWithCount precision x hx₀ hx₁ degree).1

@[simp] theorem power_zero (precision : ℕ) (x : ℚ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    power precision x hx₀ hx₁ 0 = DyadicInterval.one precision := by
  simp [power, powerWithCount]

theorem power_contains (precision : ℕ) (x : ℚ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (degree : ℕ) :
    (power precision x hx₀ hx₁ degree).Contains (x ^ degree) := by
  by_cases degreeZero : degree = 0
  · simp [degreeZero, DyadicInterval.Contains]
  · by_cases nodeZero : x = 0
    · subst x
      simp [power, powerWithCount, degreeZero, DyadicInterval.Contains]
    · by_cases nodeOne : x = 1
      · subst x
        simp [power, powerWithCount, degreeZero, DyadicInterval.Contains]
      · simpa only [power, powerWithCount, if_neg degreeZero, if_neg nodeZero, if_neg nodeOne] using
          ((DyadicInterval.ofRat precision x hx₀ hx₁).powWithCount_spec
            (DyadicInterval.ofRat_contains precision x hx₀ hx₁)
            (DyadicInterval.ofRat_width precision x hx₀ hx₁)
            (Nat.pos_of_ne_zero degreeZero)).1

/-- Each input enclosure has width at most one grid step.
Each directed product adds at most two grid steps. -/
theorem power_width (precision : ℕ) (x : ℚ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) {degree : ℕ}
    (positive : 0 < degree) :
    (power precision x hx₀ hx₁ degree).width ≤ (3 * (degree : ℚ) - 2) * spacing precision := by
  have degreeGe : (1 : ℚ) ≤ degree := by exact_mod_cast positive
  have bound : 0 ≤ (3 * (degree : ℚ) - 2) * spacing precision :=
    mul_nonneg (by linarith only [degreeGe]) (spacing_pos precision).le
  by_cases nodeZero : x = 0
  · simpa [power, powerWithCount, positive.ne', nodeZero] using bound
  · by_cases nodeOne : x = 1
    · simpa [power, powerWithCount, positive.ne', nodeZero, nodeOne] using bound
    · simpa only [power, powerWithCount, if_neg positive.ne', if_neg nodeZero, if_neg nodeOne] using
        ((DyadicInterval.ofRat precision x hx₀ hx₁).powWithCount_spec
          (DyadicInterval.ofRat_contains precision x hx₀ hx₁)
          (DyadicInterval.ofRat_width precision x hx₀ hx₁) positive).2

theorem power_multiplications (precision : ℕ) (x : ℚ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (degree : ℕ) :
    (powerWithCount precision x hx₀ hx₁ degree).2 ≤ 2 * Nat.log 2 degree := by
  unfold powerWithCount
  split
  · simp
  split
  · simp
  split
  · simp
  exact (DyadicInterval.ofRat precision x hx₀ hx₁).powWithCount_multiplications degree

section WeightedSums

variable {ι : Type*} [Fintype ι] {precision : ℕ}

/-- With nonnegative weights, each endpoint is the corresponding exact weighted sum. -/
def weightedBounds (mass : ι → ℚ) (A : ι → DyadicInterval precision) : ℚ × ℚ :=
  (∑ i, mass i * (A i).lower, ∑ i, mass i * (A i).upper)

theorem weightedBounds_contains (mass values : ι → ℚ) (A : ι → DyadicInterval precision)
    (massNonneg : ∀ i, 0 ≤ mass i) (contained : ∀ i, (A i).Contains (values i)) :
    (weightedBounds mass A).1 ≤ ∑ i, mass i * values i ∧
      (∑ i, mass i * values i) ≤ (weightedBounds mass A).2 := by
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (contained i).1 (massNonneg i),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (contained i).2 (massNonneg i)⟩

theorem weightedBounds_width (mass : ι → ℚ) (A : ι → DyadicInterval precision)
    (massNonneg : ∀ i, 0 ≤ mass i) (normalized : ∑ i, mass i = 1)
    {bound : ℚ} (widths : ∀ i, (A i).width ≤ bound) :
    (weightedBounds mass A).2 - (weightedBounds mass A).1 ≤ bound := by
  change (∑ i, mass i * (A i).upper) - (∑ i, mass i * (A i).lower) ≤ bound
  calc
    _ = ∑ i, mass i * (A i).width := by
      simp only [DyadicInterval.width, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ i, mass i * bound :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (widths i) (massNonneg i)
    _ = bound := by rw [← Finset.sum_mul, normalized, one_mul]

/-- Enclose one moment of the local law from its original rational nodes and exact masses. -/
def momentBounds (precision : ℕ) (nodes mass : ι → ℚ)
    (nodeNonneg : ∀ i, 0 ≤ nodes i) (nodeLeOne : ∀ i, nodes i ≤ 1) (degree : ℕ) : ℚ × ℚ :=
  weightedBounds mass fun i => power precision (nodes i) (nodeNonneg i) (nodeLeOne i) degree

theorem momentBounds_spec (precision : ℕ) (nodes mass : ι → ℚ)
    (nodeNonneg : ∀ i, 0 ≤ nodes i) (nodeLeOne : ∀ i, nodes i ≤ 1)
    (massNonneg : ∀ i, 0 ≤ mass i) (normalized : ∑ i, mass i = 1) (degree : ℕ) :
    let bounds := momentBounds precision nodes mass nodeNonneg nodeLeOne degree
    0 ≤ bounds.1 ∧ bounds.1 ≤ (∑ i, mass i * nodes i ^ degree) ∧
      (∑ i, mass i * nodes i ^ degree) ≤ bounds.2 ∧ bounds.2 ≤ 1 := by
  let A i := power precision (nodes i) (nodeNonneg i) (nodeLeOne i) degree
  have contained := weightedBounds_contains mass (fun i => nodes i ^ degree) A massNonneg
    (fun i => power_contains precision (nodes i) (nodeNonneg i) (nodeLeOne i) degree)
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (massNonneg i) (A i).lower_nonneg,
    contained.1, contained.2, ?_⟩
  change (∑ i, mass i * (A i).upper) ≤ 1
  rw [← normalized]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (massNonneg i) (A i).upper_le_one

theorem momentBounds_width (precision : ℕ) (nodes mass : ι → ℚ)
    (nodeNonneg : ∀ i, 0 ≤ nodes i) (nodeLeOne : ∀ i, nodes i ≤ 1)
    (massNonneg : ∀ i, 0 ≤ mass i) (normalized : ∑ i, mass i = 1) {degree : ℕ}
    (positive : 0 < degree) :
    let bounds := momentBounds precision nodes mass nodeNonneg nodeLeOne degree
    bounds.2 - bounds.1 ≤ (3 * (degree : ℚ) - 2) * spacing precision :=
  weightedBounds_width mass _ massNonneg normalized fun i =>
    power_width precision (nodes i) (nodeNonneg i) (nodeLeOne i) positive

@[simp] theorem momentBounds_zero (precision : ℕ) (nodes mass : ι → ℚ)
    (nodeNonneg : ∀ i, 0 ≤ nodes i) (nodeLeOne : ∀ i, nodes i ≤ 1)
    (normalized : ∑ i, mass i = 1) :
    momentBounds precision nodes mass nodeNonneg nodeLeOne 0 = (1, 1) := by
  simp [momentBounds, weightedBounds, normalized]

end WeightedSums

/-- An off-grid base enclosure can attain one full step of width. -/
example : (DyadicInterval.ofRat 2 (3 / 5) (by norm_num) (by norm_num)).width = 1 / 4 := by
  decide +kernel

/-- The coarsest grid retains both endpoints for the square of an off-grid node. -/
example : let A := power 0 (1 / 2) (by norm_num) (by norm_num) 2
    A.lo = 0 ∧ A.hi = 1 := by
  decide +kernel

/-- Taking the nearest precision-two grid point to `3/5` as the exact input misses its square. -/
example : (power 2 (1 / 2) (by norm_num) (by norm_num) 2).upper < (3 / 5 : ℚ) ^ 2 := by
  decide +kernel

/-- Degree zero represents mass one, including for a node at zero. -/
example : (power 0 0 (by norm_num) (by norm_num) 0).lower = 1 := by
  simp

end Max.BackwardEulerMomentEnclosure
