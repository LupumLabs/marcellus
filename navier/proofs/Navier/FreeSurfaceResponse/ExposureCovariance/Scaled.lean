import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Integer primitives of the exposure covariance kernel as pure functions on `ℤ`, with their
real meaning. Names follow `kernel.rs`. A word `w` at `q` fractional bits denotes `w / 2^q`.
`floor_sqrt` keeps the Rust loop shape, counting the remaining iterations down from 63. -/

namespace Navier.FreeSurfaceResponse.ExposureCovariance

set_option autoImplicit false

/-- `EXPOSURE_COVARIANCE_WORD_LIMIT = 2^62`, exclusive. -/
def LIMIT : ℤ := 2 ^ 62

/-- `EXPOSURE_COVARIANCE_MAX_FRACTIONAL_BITS`. -/
def MAX_FRACTIONAL_BITS : ℕ := 62

def larger (a b : ℤ) : ℤ := if a < b then b else a

def smaller (a b : ℤ) : ℤ := if a < b then a else b

theorem larger_eq_max (a b : ℤ) : larger a b = max a b := by
  unfold larger
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (not_lt.mp h)).symm

theorem smaller_eq_min (a b : ℤ) : smaller a b = min a b := by
  unfold smaller
  split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (not_lt.mp h)).symm

/-! ### Shifts -/

def floor_shift (x : ℤ) (q : ℕ) : ℤ := x >>> q

def ceil_shift (x : ℤ) (q : ℕ) : ℤ := -((-x) >>> q)

theorem shift_eq_div (x : ℤ) (q : ℕ) : x >>> q = x / 2 ^ q := by
  rw [Int.shiftRight_eq_div_pow]
  push_cast
  rfl

theorem two_pow_pos (q : ℕ) : (0 : ℤ) < 2 ^ q := by positivity

theorem floor_shift_mul_le (x : ℤ) (q : ℕ) : floor_shift x q * 2 ^ q ≤ x := by
  rw [floor_shift, shift_eq_div]
  exact Int.ediv_mul_le x (two_pow_pos q).ne'

theorem lt_floor_shift_succ_mul (x : ℤ) (q : ℕ) : x < (floor_shift x q + 1) * 2 ^ q := by
  rw [floor_shift, shift_eq_div]
  exact Int.lt_ediv_add_one_mul_self x (two_pow_pos q)

theorem le_ceil_shift_mul (x : ℤ) (q : ℕ) : x ≤ ceil_shift x q * 2 ^ q := by
  have h := floor_shift_mul_le (-x) q
  rw [ceil_shift]
  unfold floor_shift at h
  linarith

theorem ceil_shift_pred_mul_lt (x : ℤ) (q : ℕ) : (ceil_shift x q - 1) * 2 ^ q < x := by
  have h := lt_floor_shift_succ_mul (-x) q
  rw [ceil_shift]
  unfold floor_shift at h
  linarith

/-- The floor shift brackets `x / 2^q` from below. -/
theorem floor_shift_le_div (x : ℤ) (q : ℕ) : (floor_shift x q : ℝ) ≤ x / 2 ^ q := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast floor_shift_mul_le x q

/-- The ceiling shift brackets `x / 2^q` from above. -/
theorem div_le_ceil_shift (x : ℤ) (q : ℕ) : (x : ℝ) / 2 ^ q ≤ ceil_shift x q := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast le_ceil_shift_mul x q

theorem floor_shift_nonneg {x : ℤ} (hx : 0 ≤ x) (q : ℕ) : 0 ≤ floor_shift x q := by
  rw [floor_shift, shift_eq_div]
  exact Int.ediv_nonneg hx (two_pow_pos q).le

theorem floor_shift_le_ceil_shift {x y : ℤ} (h : x ≤ y) (q : ℕ) :
    floor_shift x q ≤ ceil_shift y q := by
  have a := floor_shift_mul_le x q
  have b := le_ceil_shift_mul y q
  have hp := two_pow_pos q
  by_contra hlt
  push Not at hlt
  nlinarith

/-- `ceil(x / 2^q) ≤ c` whenever `x ≤ c 2^q`. -/
theorem ceil_shift_le_of_le_mul {x c : ℤ} (q : ℕ) (h : x ≤ c * 2 ^ q) : ceil_shift x q ≤ c := by
  have a := ceil_shift_pred_mul_lt x q
  have hp := two_pow_pos q
  by_contra hlt
  push Not at hlt
  nlinarith

theorem le_floor_shift_of_mul_le {x c : ℤ} (q : ℕ) (h : c * 2 ^ q ≤ x) : c ≤ floor_shift x q := by
  have a := lt_floor_shift_succ_mul x q
  have hp := two_pow_pos q
  by_contra hlt
  push Not at hlt
  nlinarith

/-! ### Integer square roots -/

/-- The body of the Rust loop, `n` iterations remaining. -/
def floor_sqrt_loop (x low high : ℤ) : ℕ → ℤ
  | 0 => low
  | n + 1 =>
    let middle := low + ((high - low) >>> 1)
    if middle * middle ≤ x then floor_sqrt_loop x middle high n
    else floor_sqrt_loop x low middle n

/-- Largest `r` with `r^2 ≤ x`, for `0 ≤ x < 2^126`. -/
def floor_sqrt (x : ℤ) : ℤ := floor_sqrt_loop x 0 ((1 : ℤ) <<< 63) 63

/-- Least `r` with `x ≤ r^2`, for `0 ≤ x < 2^126`. -/
def ceil_sqrt (x : ℤ) : ℤ :=
  let root := floor_sqrt x
  if root * root = x then root else root + 1

theorem half_two_pow (n : ℕ) : ((2 : ℤ) ^ (n + 1)) >>> 1 = 2 ^ n := by
  rw [shift_eq_div, pow_succ, pow_one]
  exact Int.mul_ediv_cancel _ (by norm_num)

/-- Loop invariant: `low^2 ≤ x < high^2`, `high - low = 2^n`, and every square stays below
`high^2`. -/
theorem floor_sqrt_loop_spec (x : ℤ) :
    ∀ (n : ℕ) (low high : ℤ), 0 ≤ low → low * low ≤ x → x < high * high → high - low = 2 ^ n →
      0 ≤ floor_sqrt_loop x low high n ∧ floor_sqrt_loop x low high n < high ∧
      floor_sqrt_loop x low high n * floor_sqrt_loop x low high n ≤ x ∧
      x < (floor_sqrt_loop x low high n + 1) * (floor_sqrt_loop x low high n + 1) := by
  intro n
  induction n with
  | zero =>
    intro low high h0 hlow hhigh hgap
    simp only [floor_sqrt_loop]
    rw [pow_zero] at hgap
    have : high = low + 1 := by omega
    subst this
    exact ⟨h0, by omega, hlow, hhigh⟩
  | succ n ih =>
    intro low high h0 hlow hhigh hgap
    simp only [floor_sqrt_loop]
    have hmid : low + ((high - low) >>> 1) = low + 2 ^ n := by rw [hgap, half_two_pow]
    rw [hmid]
    have hp : (0 : ℤ) < 2 ^ n := two_pow_pos n
    have hgap' : high - (low + 2 ^ n) = 2 ^ n := by rw [pow_succ] at hgap; linarith
    split_ifs with h
    · obtain ⟨a, b, c, d⟩ := ih (low + 2 ^ n) high (by linarith) h hhigh hgap'
      exact ⟨a, b, c, d⟩
    · push Not at h
      obtain ⟨a, b, c, d⟩ := ih low (low + 2 ^ n) h0 hlow h (by ring)
      exact ⟨a, by linarith, c, d⟩

theorem floor_sqrt_spec {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 126) :
    0 ≤ floor_sqrt x ∧ floor_sqrt x < 2 ^ 63 ∧ floor_sqrt x * floor_sqrt x ≤ x ∧
      x < (floor_sqrt x + 1) * (floor_sqrt x + 1) := by
  have hs : (1 : ℤ) <<< 63 = 2 ^ 63 := by rw [Int.shiftLeft_eq]; norm_num
  unfold floor_sqrt
  rw [hs]
  exact floor_sqrt_loop_spec x 63 0 (2 ^ 63) le_rfl (by simpa using h0)
    (by norm_num at h1 ⊢; exact h1) (by norm_num)

theorem floor_sqrt_unique {x r : ℤ} (hr : 0 ≤ r) (hlow : r * r ≤ x) (hhigh : x < (r + 1) * (r + 1))
    (h1 : x < 2 ^ 126) : floor_sqrt x = r := by
  obtain ⟨a, _, c, d⟩ := floor_sqrt_spec ((mul_self_nonneg r).trans hlow) h1
  have e1 : floor_sqrt x < r + 1 := by
    by_contra h
    push Not at h
    nlinarith
  have e2 : r < floor_sqrt x + 1 := by
    by_contra h
    push Not at h
    nlinarith
  omega

theorem ceil_sqrt_spec {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 126) :
    0 ≤ ceil_sqrt x ∧ ceil_sqrt x ≤ 2 ^ 63 ∧ x ≤ ceil_sqrt x * ceil_sqrt x ∧
      ∀ n : ℤ, 0 ≤ n → x ≤ n * n → ceil_sqrt x ≤ n := by
  obtain ⟨a, b, c, d⟩ := floor_sqrt_spec h0 h1
  unfold ceil_sqrt
  simp only
  split_ifs with h
  · refine ⟨a, b.le, h.ge, fun n hn hx => ?_⟩
    by_contra hlt
    push Not at hlt
    nlinarith
  · refine ⟨by linarith, by linarith, d.le, fun n hn hx => ?_⟩
    by_contra hlt
    push Not at hlt
    have hle : n ≤ floor_sqrt x := by linarith
    have : n * n ≤ floor_sqrt x * floor_sqrt x := mul_self_le_mul_self hn hle
    have hxe : x = floor_sqrt x * floor_sqrt x := le_antisymm (hx.trans this) c
    exact h hxe.symm

theorem ceil_sqrt_le_iff {x n : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 126) (hn : 0 ≤ n) :
    ceil_sqrt x ≤ n ↔ x ≤ n * n := by
  obtain ⟨a, _, c, d⟩ := ceil_sqrt_spec h0 h1
  exact ⟨fun h => c.trans (mul_self_le_mul_self a h), d n hn⟩

theorem ceil_sqrt_mul_self {k : ℤ} (hk : 0 ≤ k) (h1 : k * k < 2 ^ 126) : ceil_sqrt (k * k) = k := by
  have hf : floor_sqrt (k * k) = k := floor_sqrt_unique hk le_rfl (by nlinarith) h1
  unfold ceil_sqrt
  simp only [hf, if_true]

theorem floor_sqrt_le_sqrt {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 126) :
    (floor_sqrt x : ℝ) ≤ Real.sqrt x := by
  obtain ⟨a, _, c, _⟩ := floor_sqrt_spec h0 h1
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact_mod_cast c

theorem sqrt_le_ceil_sqrt {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 126) :
    Real.sqrt x ≤ ceil_sqrt x := by
  obtain ⟨a, _, c, _⟩ := ceil_sqrt_spec h0 h1
  rw [Real.sqrt_le_left (by exact_mod_cast a)]
  rw [sq]
  exact_mod_cast c

/-- Real form: `|y| ≤ ceil_sqrt x` whenever `y^2 ≤ x`. -/
theorem abs_le_ceil_sqrt {x : ℤ} {y : ℝ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 126) (hy : y ^ 2 ≤ x) :
    |y| ≤ ceil_sqrt x := by
  have := sqrt_le_ceil_sqrt h0 h1
  calc |y| = Real.sqrt (y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hy
    _ ≤ _ := this

/-- `y ≤ floor_sqrt x` for an integer `y` with `y ≤ √x`, in square-root-free form. -/
theorem le_floor_sqrt_of_real {x : ℤ} {y : ℤ} {z : ℝ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 126)
    (hz : z ^ 2 ≤ x) (hyz : (y : ℝ) ≤ z) : y ≤ floor_sqrt x := by
  obtain ⟨a, _, _, d⟩ := floor_sqrt_spec h0 h1
  by_contra hlt
  push Not at hlt
  have hy1 : floor_sqrt x + 1 ≤ y := hlt
  have hpos : (0 : ℝ) ≤ floor_sqrt x + 1 := by exact_mod_cast (by linarith : (0 : ℤ) ≤ floor_sqrt x + 1)
  have hreal : ((floor_sqrt x + 1 : ℤ) : ℝ) ≤ z := le_trans (by exact_mod_cast hy1) hyz
  have hsq : ((floor_sqrt x + 1 : ℤ) : ℝ) * ((floor_sqrt x + 1 : ℤ) : ℝ) ≤ z ^ 2 := by
    rw [sq]; exact mul_self_le_mul_self (by push_cast; linarith) hreal
  have : ((floor_sqrt x + 1 : ℤ) : ℝ) * ((floor_sqrt x + 1 : ℤ) : ℝ) ≤ (x : ℝ) := hsq.trans hz
  have : (floor_sqrt x + 1) * (floor_sqrt x + 1) ≤ x := by exact_mod_cast this
  linarith

/-! ### Interval products -/

def widen (interval : ℤ × ℤ) : ℤ × ℤ := interval

/-- Hull of `a b`. -/
def product (a b : ℤ × ℤ) : ℤ × ℤ :=
  let first := a.1 * b.1
  let second := a.1 * b.2
  let third := a.2 * b.1
  let fourth := a.2 * b.2
  (smaller (smaller first second) (smaller third fourth),
    larger (larger first second) (larger third fourth))

/-- Hull of `b^2`, with zero inside when the interval straddles zero. -/
def square (b : ℤ × ℤ) : ℤ × ℤ :=
  let low := b.1 * b.1
  let high := b.2 * b.2
  if b.1 ≥ 0 then (low, high) else if b.2 ≤ 0 then (high, low) else (0, larger low high)

theorem mul_between_real {lo hi x c : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) :
    min (lo * c) (hi * c) ≤ x * c ∧ x * c ≤ max (lo * c) (hi * c) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right h1 hc),
      le_max_of_le_right (mul_le_mul_of_nonneg_right h2 hc)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right h2 hc),
      le_max_of_le_left (mul_le_mul_of_nonpos_right h1 hc)⟩

theorem product_mem (a b : ℤ × ℤ) {x y : ℝ} (hx1 : (a.1 : ℝ) ≤ x) (hx2 : x ≤ a.2)
    (hy1 : (b.1 : ℝ) ≤ y) (hy2 : y ≤ b.2) :
    ((product a b).1 : ℝ) ≤ x * y ∧ x * y ≤ (product a b).2 := by
  simp only [product, smaller_eq_min, larger_eq_max]
  push_cast
  obtain ⟨h1, h2⟩ := mul_between_real (c := y) hx1 hx2
  have row (c : ℝ) : min (c * b.1) (c * b.2) ≤ c * y ∧ c * y ≤ max (c * b.1) (c * b.2) := by
    simpa only [mul_comm c] using mul_between_real (c := c) hy1 hy2
  exact ⟨(min_le_min (row a.1).1 (row a.2).1).trans h1,
    h2.trans (max_le_max (row a.1).2 (row a.2).2)⟩

theorem square_mem (b : ℤ × ℤ) {y : ℝ} (hy1 : (b.1 : ℝ) ≤ y) (hy2 : y ≤ b.2) :
    ((square b).1 : ℝ) ≤ y ^ 2 ∧ y ^ 2 ≤ (square b).2 := by
  unfold square
  simp only
  split_ifs with h1 h2
  · have h1' : (0 : ℝ) ≤ b.1 := by exact_mod_cast h1
    push_cast
    constructor <;> nlinarith
  · have h2' : (b.2 : ℝ) ≤ 0 := by exact_mod_cast h2
    push_cast
    constructor <;> nlinarith
  · push Not at h1 h2
    have h1' : (b.1 : ℝ) < 0 := by exact_mod_cast h1
    have h2' : (0 : ℝ) < b.2 := by exact_mod_cast h2
    simp only [larger_eq_max]
    push_cast
    refine ⟨sq_nonneg y, ?_⟩
    rcases le_total 0 y with hy | hy
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)

end Navier.FreeSurfaceResponse.ExposureCovariance

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.larger_eq_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.larger_eq_max

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.smaller_eq_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.smaller_eq_min

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.shift_eq_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.shift_eq_div

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.two_pow_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.two_pow_pos

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.floor_shift_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.floor_shift_mul_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.lt_floor_shift_succ_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.lt_floor_shift_succ_mul

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.le_ceil_shift_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.le_ceil_shift_mul

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.ceil_shift_pred_mul_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.ceil_shift_pred_mul_lt

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.floor_shift_le_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.floor_shift_le_div

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.div_le_ceil_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.div_le_ceil_shift

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.floor_shift_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.floor_shift_nonneg

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.floor_shift_le_ceil_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.floor_shift_le_ceil_shift

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.ceil_shift_le_of_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.ceil_shift_le_of_le_mul

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.le_floor_shift_of_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.le_floor_shift_of_mul_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.half_two_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.half_two_pow

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.floor_sqrt_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.floor_sqrt_loop_spec

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.floor_sqrt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.floor_sqrt_spec

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.floor_sqrt_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.floor_sqrt_unique

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.ceil_sqrt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.ceil_sqrt_spec

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.ceil_sqrt_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.ceil_sqrt_le_iff

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.ceil_sqrt_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.ceil_sqrt_mul_self

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.floor_sqrt_le_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.floor_sqrt_le_sqrt

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.sqrt_le_ceil_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.sqrt_le_ceil_sqrt

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.abs_le_ceil_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.abs_le_ceil_sqrt

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.le_floor_sqrt_of_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.le_floor_sqrt_of_real

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.mul_between_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.mul_between_real

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.product_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.product_mem

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.square_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.square_mem
