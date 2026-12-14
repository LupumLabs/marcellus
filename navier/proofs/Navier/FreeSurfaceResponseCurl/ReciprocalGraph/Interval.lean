import Navier.ReciprocalGraphDecisionSource.Meaning
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Rounding

/-! Signed arithmetic for checking the native residual and observer enclosures. -/

namespace Navier.FreeSurfaceResponseCurl.ReciprocalGraph

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

structure Bounds where
  lower : ℝ
  upper : ℝ

namespace Bounds

def Contains (b : Bounds) (x : ℝ) : Prop := b.lower ≤ x ∧ x ≤ b.upper

def exact (x : ℝ) : Bounds := ⟨x, x⟩

theorem contains_exact (x : ℝ) : (exact x).Contains x := ⟨le_rfl, le_rfl⟩

def shift (b : Bounds) (c : ℝ) : Bounds := ⟨b.lower + c, b.upper + c⟩

theorem shift_contains {b : Bounds} {x : ℝ} (h : b.Contains x) (c : ℝ) :
    (b.shift c).Contains (x + c) :=
  ⟨add_le_add h.1 le_rfl, add_le_add h.2 le_rfl⟩

def scale (c : ℝ) (b : Bounds) : Bounds :=
  if 0 ≤ c then ⟨b.lower * c, b.upper * c⟩ else ⟨b.upper * c, b.lower * c⟩

theorem scale_contains {b : Bounds} {x : ℝ} (h : b.Contains x) (c : ℝ) :
    (scale c b).Contains (x * c) := by
  unfold scale
  split_ifs with positive
  · exact ⟨mul_le_mul_of_nonneg_right h.1 positive, mul_le_mul_of_nonneg_right h.2 positive⟩
  · exact ⟨mul_le_mul_of_nonpos_right h.2 (le_of_not_ge positive),
      mul_le_mul_of_nonpos_right h.1 (le_of_not_ge positive)⟩

def sum {ι : Type*} (is : Finset ι) (f : ι → Bounds) : Bounds :=
  ⟨∑ i ∈ is, (f i).lower, ∑ i ∈ is, (f i).upper⟩

theorem sum_contains {ι : Type*} {is : Finset ι} {f : ι → Bounds} {x : ι → ℝ}
    (h : ∀ i ∈ is, (f i).Contains (x i)) : (sum is f).Contains (∑ i ∈ is, x i) :=
  ⟨Finset.sum_le_sum (fun i mem => (h i mem).1), Finset.sum_le_sum (fun i mem => (h i mem).2)⟩

def sub (a b : Bounds) : Bounds := ⟨a.lower - b.upper, a.upper - b.lower⟩

theorem sub_contains {a b : Bounds} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.sub b).Contains (x - y) :=
  ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

def inflate (b : Bounds) (radius : ℝ) : Bounds := ⟨b.lower - radius, b.upper + radius⟩

theorem inflate_contains {b : Bounds} {center x radius : ℝ} (hc : b.Contains center)
    (hr : (center - x) ^ 2 ≤ radius ^ 2) (nonnegative : 0 ≤ radius) :
    (b.inflate radius).Contains x := by
  have distance : |center - x| ≤ radius := by
    rw [← sq_abs (center - x)] at hr
    exact le_of_pow_le_pow_left₀ two_ne_zero nonnegative hr
  obtain ⟨lo, hi⟩ := (abs_le.mp distance)
  exact ⟨by change b.lower - radius ≤ x; linarith only [hc.1, hi],
    by change x ≤ b.upper + radius; linarith only [hc.2, lo]⟩

def product (a b : Bounds) : Bounds :=
  ⟨min (min (a.lower * b.lower) (a.lower * b.upper))
      (min (a.upper * b.lower) (a.upper * b.upper)),
    max (max (a.lower * b.lower) (a.lower * b.upper))
      (max (a.upper * b.lower) (a.upper * b.upper))⟩

private theorem mul_extrema {c lo x hi : ℝ} (lower : lo ≤ x) (upper : x ≤ hi) :
    min (c * lo) (c * hi) ≤ c * x ∧ c * x ≤ max (c * lo) (c * hi) := by
  rcases le_total 0 c with nonnegative | nonpositive
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left lower nonnegative),
      (mul_le_mul_of_nonneg_left upper nonnegative).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left upper nonpositive),
      (mul_le_mul_of_nonpos_left lower nonpositive).trans (le_max_left _ _)⟩

theorem product_contains {a b : Bounds} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.product b).Contains (x * y) := by
  have lo := mul_extrema (c := a.lower) hy.1 hy.2
  have hi := mul_extrema (c := a.upper) hy.1 hy.2
  have atY := mul_extrema (c := y) hx.1 hx.2
  simp only [mul_comm y] at atY
  unfold Contains product
  exact ⟨(le_min ((min_le_left _ _).trans lo.1) ((min_le_right _ _).trans hi.1)).trans atY.1,
    atY.2.trans (max_le (lo.2.trans (le_max_left _ _)) (hi.2.trans (le_max_right _ _)))⟩

def squareUpper (b : Bounds) : ℝ := max (b.lower ^ 2) (b.upper ^ 2)

theorem square_le_upper {b : Bounds} {x : ℝ} (h : b.Contains x) : x ^ 2 ≤ b.squareUpper := by
  unfold squareUpper
  rcases le_total 0 x with pos | neg
  · have a := pow_le_pow_left₀ pos h.2 2
    exact a.trans (le_max_right _ _)
  · have a := pow_le_pow_left₀ (neg_nonneg.mpr neg) (neg_le_neg h.1) 2
    simpa only [neg_sq] using a.trans (show (-b.lower) ^ 2 ≤ max (b.lower ^ 2) (b.upper ^ 2) by
      simpa only [neg_sq] using le_max_left (b.lower ^ 2) (b.upper ^ 2))

/-- The integer root of the scaled rational floor supplies the lower
endpoint. The upper endpoint increments unless the scaled root is exact. -/
def sqrtGrid (q : ℚ) : Bounds :=
  let scaled := (2 : ℚ) ^ 256 * q
  ⟨(Nat.sqrt ⌊scaled⌋₊ : ℝ) / (2 : ℝ) ^ 128,
    (GraphWindImpulse.TrueArea.ceilSqrt scaled : ℝ) / (2 : ℝ) ^ 128⟩

theorem sqrtGrid_contains (q : ℚ) (nonnegative : 0 ≤ q) :
    (sqrtGrid q).Contains (Real.sqrt (q : ℝ)) := by
  let scaled := (2 : ℚ) ^ 256 * q
  have pos : 0 ≤ scaled := by dsimp [scaled]; positivity
  have square_scale : Real.sqrt (scaled : ℝ) = (2 : ℝ) ^ 128 * Real.sqrt (q : ℝ) := by
    simp only [scaled, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
    rw [Real.sqrt_mul (by positivity),
      show (2 : ℝ) ^ 256 = ((2 : ℝ) ^ 128) ^ 2 by rw [← pow_mul],
      Real.sqrt_sq (by positivity)]
  have low : (Nat.sqrt ⌊scaled⌋₊ : ℚ) ^ 2 ≤ scaled :=
    (show (Nat.sqrt ⌊scaled⌋₊ : ℚ) ^ 2 ≤ (⌊scaled⌋₊ : ℚ) by exact_mod_cast Nat.sqrt_le' _).trans
      (Nat.floor_le pos)
  have lowsqrt : (Nat.sqrt ⌊scaled⌋₊ : ℝ) ≤ Real.sqrt (scaled : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by exact_mod_cast pos)]
    exact_mod_cast low
  change
    (Nat.sqrt ⌊scaled⌋₊ : ℝ) / (2 : ℝ) ^ 128 ≤ Real.sqrt (q : ℝ) ∧
      Real.sqrt (q : ℝ) ≤ (GraphWindImpulse.TrueArea.ceilSqrt scaled : ℝ) / (2 : ℝ) ^ 128
  constructor
  · rw [div_le_iff₀ (by positivity), mul_comm (Real.sqrt _), ← square_scale]
    exact lowsqrt
  · rw [le_div_iff₀ (by positivity), mul_comm (Real.sqrt _), ← square_scale,
      ← Int.cast_natCast, GraphWindImpulse.TrueArea.ceilSqrt_denotes scaled pos]
    exact Int.le_ceil _

/-- The exported signed i64 endpoints use floor and ceiling on the exact
femtometre grid. -/
theorem femtometres_contains {b : Bounds} {x : ℝ} (h : b.Contains x)
    (lower upper : Aeneas.Std.I64)
    (floor : lower.val = ⌊b.lower * 1000000000000000⌋)
    (ceil : upper.val = ⌈b.upper * 1000000000000000⌉) :
    (Bounds.mk (NavierReciprocalGraphDecisionSource.metres lower)
      (NavierReciprocalGraphDecisionSource.metres upper)).Contains x := by
  unfold Contains NavierReciprocalGraphDecisionSource.metres
  rw [floor, ceil]
  constructor
  · exact (div_le_iff₀ (by norm_num)).2 <|
      (Int.floor_le _).trans (mul_le_mul_of_nonneg_right h.1 (by norm_num))
  · exact (le_div_iff₀ (by norm_num)).2 <|
      (mul_le_mul_of_nonneg_right h.2 (by norm_num)).trans (Int.le_ceil _)

end Bounds
end
end Navier.FreeSurfaceResponseCurl.ReciprocalGraph
