import Navier.FreeSurfaceResponse.ExposureMoments.Evaluator
import Navier.FreeSurfaceResponse.ExposureCovariance.Scaled

/-! Meaning of the `outward.rs` primitives: every operation keeps an enclosure. Shifts are the
kernel's `floor_shift`/`ceil_shift`, `floor_div`/`ceil_div` are floor and ceiling division for
a positive divisor, and `clamp` is an intersection when the value is known to lie in range. -/

namespace Navier.FreeSurfaceResponse.ExposureMoments

set_option autoImplicit false

theorem floor_shift_eq (x : ℤ) (s : ℕ) :
    floor_shift x s = ExposureCovariance.floor_shift x s := rfl

theorem ceil_shift_eq (x : ℤ) (s : ℕ) : ceil_shift x s = ExposureCovariance.ceil_shift x s := rfl

theorem smaller_eq_min (a b : ℤ) : smaller a b = min a b := ExposureCovariance.smaller_eq_min a b

theorem larger_eq_max (a b : ℤ) : larger a b = max a b := ExposureCovariance.larger_eq_max a b

theorem product_eq (a b : Interval) : product a b = ExposureCovariance.product a b := rfl

theorem floor_shift_le (x : ℤ) (s : ℕ) : (floor_shift x s : ℝ) ≤ x / 2 ^ s :=
  ExposureCovariance.floor_shift_le_div x s

theorem le_ceil_shift (x : ℤ) (s : ℕ) : (x : ℝ) / 2 ^ s ≤ ceil_shift x s :=
  ExposureCovariance.div_le_ceil_shift x s

/-- Rust's truncating `/` and `%` corrected toward `-∞` are floor division. -/
theorem floor_div_eq {x d : ℤ} (hd : 0 < d) : floor_div x d = x / d := by
  unfold floor_div
  have key := Int.tmod_add_mul_tdiv x d
  have hlt := Int.tmod_lt_of_pos x hd
  have low : -d < x.tmod d := by
    rcases le_or_gt 0 x with hx | hx
    · have := Int.tmod_nonneg d hx
      omega
    · have h1 := Int.tmod_lt_of_pos (-x) hd
      rw [Int.neg_tmod] at h1
      omega
  have sign : x < 0 → x.tmod d ≤ 0 := fun hx => by
    have := Int.tmod_nonneg d (by omega : 0 ≤ -x)
    rw [Int.neg_tmod] at this
    omega
  have pos : 0 ≤ x → 0 ≤ x.tmod d := fun hx => Int.tmod_nonneg d hx
  dsimp only
  split_ifs with h
  · refine (((Int.ediv_emod_unique (r := x.tmod d + d) (q := x.tdiv d - 1) hd).mpr
      ⟨?_, by omega, by omega⟩).1).symm
    linear_combination key
  · exact (((Int.ediv_emod_unique (r := x.tmod d) (q := x.tdiv d) hd).mpr
      ⟨key, by omega, hlt⟩).1).symm

theorem ceil_div_eq {x d : ℤ} (hd : 0 < d) : ceil_div x d = -((-x) / d) := by
  have f := floor_div_eq (x := -x) hd
  unfold floor_div at f
  rw [Int.neg_tdiv, Int.neg_tmod] at f
  unfold ceil_div
  rw [← f]
  dsimp only
  split_ifs <;> omega

theorem floor_div_le {x d : ℤ} (hd : 0 < d) : (floor_div x d : ℝ) ≤ x / d := by
  rw [floor_div_eq hd]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ hd']
  exact_mod_cast Int.ediv_mul_le x hd.ne'

theorem le_ceil_div {x d : ℤ} (hd : 0 < d) : (x : ℝ) / d ≤ ceil_div x d := by
  rw [ceil_div_eq hd]
  have h := floor_div_le (x := -x) hd
  rw [floor_div_eq hd] at h
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

/-! ### Enclosures -/

theorem product_mem (a b : Interval) {x y : ℝ} (hx1 : (a.1 : ℝ) ≤ x) (hx2 : x ≤ a.2)
    (hy1 : (b.1 : ℝ) ≤ y) (hy2 : y ≤ b.2) :
    ((product a b).1 : ℝ) ≤ x * y ∧ x * y ≤ (product a b).2 := by
  rw [product_eq]
  exact ExposureCovariance.product_mem a b hx1 hx2 hy1 hy2

theorem inWords_scaled {q : ℕ} {interval : Interval} {x : ℝ} (h : InWords q interval x) :
    (interval.1 : ℝ) ≤ x * 2 ^ q ∧ x * 2 ^ q ≤ interval.2 := by
  have hD : (0 : ℝ) < 2 ^ q := by positivity
  exact ⟨(div_le_iff₀ hD).mp h.1, (le_div_iff₀ hD).mp h.2⟩

theorem inWords_of_scaled {q : ℕ} {interval : Interval} {x : ℝ}
    (h1 : (interval.1 : ℝ) ≤ x * 2 ^ q) (h2 : x * 2 ^ q ≤ interval.2) : InWords q interval x := by
  have hD : (0 : ℝ) < 2 ^ q := by positivity
  exact ⟨(div_le_iff₀ hD).mpr h1, (le_div_iff₀ hD).mpr h2⟩

/-- Shifting `s` bits outward moves an enclosure from `2^(q + s)` to `2^q`. -/
theorem outward_words {q s : ℕ} {interval : Interval} {x : ℝ} (h : InWords (q + s) interval x) :
    InWords q (outward interval s) x := by
  obtain ⟨h1, h2⟩ := inWords_scaled h
  have hS : (0 : ℝ) < 2 ^ s := by positivity
  rw [pow_add, ← mul_assoc] at h1 h2
  refine inWords_of_scaled ?_ ?_
  · refine (floor_shift_le _ s).trans ?_
    rw [div_le_iff₀ hS]
    exact h1
  · refine le_trans ?_ (le_ceil_shift _ s)
    rw [le_div_iff₀ hS]
    exact h2

/-- `product_words` on grids `p₁`, `p₂` lands on `q` with `q + s = p₁ + p₂`. -/
theorem product_words_words {p₁ p₂ q s : ℕ} (hq : q + s = p₁ + p₂) {a b : Interval} {x y : ℝ}
    (hx : InWords p₁ a x) (hy : InWords p₂ b y) : InWords q (product_words a b s) (x * y) := by
  obtain ⟨x1, x2⟩ := inWords_scaled hx
  obtain ⟨y1, y2⟩ := inWords_scaled hy
  obtain ⟨P1, P2⟩ := product_mem a b x1 x2 y1 y2
  have e : x * 2 ^ p₁ * (y * 2 ^ p₂) = x * y * 2 ^ (q + s) := by
    rw [hq, pow_add]
    ring
  rw [e] at P1 P2
  exact outward_words (inWords_of_scaled P1 P2)

theorem sum_words {q : ℕ} {a b : Interval} {x y : ℝ} (hx : InWords q a x) (hy : InWords q b y) :
    InWords q (sum a b) (x + y) := by
  obtain ⟨x1, x2⟩ := inWords_scaled hx
  obtain ⟨y1, y2⟩ := inWords_scaled hy
  refine inWords_of_scaled ?_ ?_ <;> simp only [sum] <;> push_cast <;> linarith

theorem scaled_words {q : ℕ} {a : Interval} {x : ℝ} (hx : InWords q a x) (k : ℤ) :
    InWords q (scaled a k) (k * x) := by
  obtain ⟨x1, x2⟩ := inWords_scaled hx
  unfold scaled
  split_ifs with hk
  · have hk' : (k : ℝ) < 0 := by exact_mod_cast hk
    refine inWords_of_scaled ?_ ?_ <;> push_cast <;> nlinarith
  · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast (not_lt.mp hk)
    refine inWords_of_scaled ?_ ?_ <;> push_cast <;> nlinarith

theorem zero_words (q : ℕ) : InWords q (0, 0) 0 := by simp [InWords]

/-- Clamping to `[-bound, bound]` keeps an enclosure of a value inside that range. -/
theorem clamp_words {q : ℕ} {a : Interval} {x : ℝ} {bound : ℤ} (hx : InWords q a x)
    (hb : |x| * 2 ^ q ≤ bound) : InWords q (clamp a bound) x := by
  obtain ⟨x1, x2⟩ := inWords_scaled hx
  have hD : (0 : ℝ) < 2 ^ q := by positivity
  have hxb := abs_le.mp (show |x * 2 ^ q| ≤ bound by
    rw [abs_mul, abs_of_pos hD]; exact hb)
  unfold clamp
  simp only [smaller_eq_min, larger_eq_max]
  refine inWords_of_scaled ?_ ?_ <;> push_cast
  · exact min_le_of_left_le (max_le x1 hxb.1)
  · exact le_max_of_le_left (le_min x2 hxb.2)

/-- An exact word encloses its own value. -/
theorem point_words (q : ℕ) (n : ℤ) : InWords q (n, n) ((n : ℝ) / 2 ^ q) := ⟨le_rfl, le_rfl⟩

end Navier.FreeSurfaceResponse.ExposureMoments

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.floor_shift_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.floor_shift_eq

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.ceil_shift_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.ceil_shift_eq

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.smaller_eq_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.smaller_eq_min

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.larger_eq_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.larger_eq_max

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.product_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.product_eq

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.floor_shift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.floor_shift_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.le_ceil_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.le_ceil_shift

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.floor_div_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.floor_div_eq

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.ceil_div_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.ceil_div_eq

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.floor_div_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.floor_div_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.le_ceil_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.le_ceil_div

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.product_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.product_mem

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.inWords_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.inWords_scaled

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.inWords_of_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.inWords_of_scaled

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.outward_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.outward_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.product_words_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.product_words_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.sum_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.sum_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.scaled_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.scaled_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.zero_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.zero_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.clamp_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.clamp_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.point_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.point_words
