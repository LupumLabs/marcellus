import Navier.FreeSurfaceResponse.ExposureCovariance.Sound

/-! Every intermediate of the model stays inside `i128` under the admitted ranges: `q ≤ 62` and
`|w| < 2^62` for every word, `0 ≤ v_hi, B^2 < 2^62`. The largest magnitudes are the unclamped
`m` words (`≤ 2^125`) and `2 m + t` on the path without `v_hi` (`< 2^126 + 2^62`). With
`v_hi`, `m` is clamped to `±ceil_sqrt (v_hi t_hi) ≤ 2^62` before any square, so every degree-two
term is below `2^126`. Admission checks `q ≤ 62`, the strict word bounds, the order of
each interval and the sign of each variance bound; the tolerance is admitted separately. It
tests no further magnitude. `q + k ≤ 62` is a sufficient sizing rule: dyadic endpoints of moments
below `2^k` then fit the word bound. It is not necessary: at `q = 62` the retained-mean word
`2^61` stands for `1/2` and is admitted with `q + k = 63` for `k = 1`. -/

namespace Navier.FreeSurfaceResponse.ExposureCovariance

set_option autoImplicit false

/-- Signed 128-bit range. -/
def Fits (z : ℤ) : Prop := -2 ^ 127 ≤ z ∧ z < 2 ^ 127

theorem fits_of_abs_lt {z : ℤ} (h : |z| < 2 ^ 127) : Fits z :=
  ⟨by linarith [neg_abs_le z], lt_of_le_of_lt (le_abs_self z) h⟩

theorem word_abs {lo hi : ℤ} (h : -LIMIT < lo ∧ hi < LIMIT ∧ lo ≤ hi) :
    |lo| < 2 ^ 62 ∧ |hi| < 2 ^ 62 := by
  unfold LIMIT at h
  obtain ⟨a, b, c⟩ := h
  exact ⟨abs_lt.mpr ⟨a, by linarith⟩, abs_lt.mpr ⟨by linarith, b⟩⟩

theorem mul_abs_lt {a b : ℤ} {m n : ℕ} (ha : |a| < 2 ^ m) (hb : |b| < 2 ^ n) :
    |a * b| < 2 ^ (m + n) := by
  rw [abs_mul, pow_add]
  exact mul_lt_mul'' ha hb (abs_nonneg a) (abs_nonneg b)

theorem mul_abs_le {a b : ℤ} {m n : ℕ} (ha : |a| ≤ 2 ^ m) (hb : |b| ≤ 2 ^ n) :
    |a * b| ≤ 2 ^ (m + n) := by
  rw [abs_mul, pow_add]
  exact mul_le_mul ha hb (abs_nonneg b) (by positivity)

theorem shift_abs_le {x : ℤ} (q : ℕ) (k : ℕ) (h : |x| < 2 ^ k) :
    |floor_shift x q| ≤ 2 ^ k ∧ |ceil_shift x q| ≤ 2 ^ k := by
  have hp := two_pow_pos q
  have hq1 : (1 : ℤ) ≤ 2 ^ q := by exact_mod_cast Nat.one_le_two_pow
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have f1 := floor_shift_mul_le x q
  have f2 := lt_floor_shift_succ_mul x q
  have c1 := le_ceil_shift_mul x q
  have c2 := ceil_shift_pred_mul_lt x q
  have hk : (0 : ℤ) < 2 ^ k := by positivity
  constructor
  · rw [abs_le]
    constructor
    · by_contra hlt
      push Not at hlt
      nlinarith
    · by_contra hlt
      push Not at hlt
      nlinarith
  · rw [abs_le]
    constructor
    · by_contra hlt
      push Not at hlt
      nlinarith
    · by_contra hlt
      push Not at hlt
      nlinarith

theorem abs_min_lt {a b k : ℤ} (ha : |a| < k) (hb : |b| < k) : |min a b| < k := by
  rw [abs_lt] at *
  constructor <;> omega

theorem abs_max_lt {a b k : ℤ} (ha : |a| < k) (hb : |b| < k) : |max a b| < k := by
  rw [abs_lt] at *
  constructor <;> omega

/-! ### `moment_stage` and `independent` -/

/-- The operator sites of `moment_stage`. -/
structure MomentStageFits (w : MomentEvidence) : Prop where
  scale : 1 ≤ ((1 : ℤ) <<< w.fractional_bits) ∧ ((1 : ℤ) <<< w.fractional_bits) ≤ 2 ^ 62
  products : ∀ x ∈ [w.retained_mean.1, w.retained_mean.2], ∀ y ∈ [w.omitted_mean.1, w.omitted_mean.2],
    |x * y| < 2 ^ 124
  squares : |w.omitted_mean.1 * w.omitted_mean.1| < 2 ^ 124 ∧
    |w.omitted_mean.2 * w.omitted_mean.2| < 2 ^ 124
  scaled : ∀ x ∈ [w.cross.1, w.cross.2, w.omitted_square.1, w.omitted_square.2],
    |x * ((1 : ℤ) <<< w.fractional_bits)| < 2 ^ 124
  hull : |(product w.retained_mean w.omitted_mean).1| < 2 ^ 124 ∧
    |(product w.retained_mean w.omitted_mean).2| < 2 ^ 124 ∧
    |(square w.omitted_mean).1| < 2 ^ 124 ∧ |(square w.omitted_mean).2| < 2 ^ 124
  differences :
    |w.cross.1 * ((1 : ℤ) <<< w.fractional_bits) - (product w.retained_mean w.omitted_mean).2| <
      2 ^ 125 ∧
    |w.cross.2 * ((1 : ℤ) <<< w.fractional_bits) - (product w.retained_mean w.omitted_mean).1| <
      2 ^ 125 ∧
    |w.omitted_square.2 * ((1 : ℤ) <<< w.fractional_bits) - (square w.omitted_mean).1| <
      2 ^ 125 ∧
    |w.omitted_square.1 * ((1 : ℤ) <<< w.fractional_bits) - (square w.omitted_mean).2| < 2 ^ 125

theorem moment_stage_fits {w : MomentEvidence} (hw : MomentAdmitted w) : MomentStageFits w := by
  have hq := hw.bits
  have hD1 : (1 : ℤ) ≤ 2 ^ w.fractional_bits := by exact_mod_cast Nat.one_le_two_pow
  have hD2 : (2 : ℤ) ^ w.fractional_bits ≤ 2 ^ 62 := pow_le_pow_right₀ (by norm_num) hq
  have hDa : |(2 : ℤ) ^ w.fractional_bits| < 2 ^ 62 + 1 := by
    rw [abs_of_pos (two_pow_pos _)]; linarith
  obtain ⟨r1, r2⟩ := word_abs hw.retained_mean
  obtain ⟨s1, s2⟩ := word_abs hw.omitted_mean
  obtain ⟨c1, c2⟩ := word_abs hw.cross
  obtain ⟨d1, d2⟩ := word_abs hw.omitted_square
  have prod (x y : ℤ) (hx : |x| < 2 ^ 62) (hy : |y| < 2 ^ 62) : |x * y| < 2 ^ 124 :=
    mul_abs_lt (m := 62) (n := 62) hx hy
  have scl (x : ℤ) (hx : |x| < 2 ^ 62) : |x * 2 ^ w.fractional_bits| < 2 ^ 124 := by
    rw [abs_mul, abs_of_pos (two_pow_pos _), show (2 : ℤ) ^ 124 = 2 ^ 62 * 2 ^ 62 by norm_num]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hx hD2 (abs_nonneg x) (two_pow_pos _)
  have hP : |(product w.retained_mean w.omitted_mean).1| < 2 ^ 124 ∧
      |(product w.retained_mean w.omitted_mean).2| < 2 ^ 124 := by
    simp only [product, smaller_eq_min, larger_eq_max]
    have a := prod _ _ r1 s1; have b := prod _ _ r1 s2
    have c := prod _ _ r2 s1; have d := prod _ _ r2 s2
    exact ⟨abs_min_lt (abs_min_lt a b) (abs_min_lt c d), abs_max_lt (abs_max_lt a b) (abs_max_lt c d)⟩
  have hS : |(square w.omitted_mean).1| < 2 ^ 124 ∧ |(square w.omitted_mean).2| < 2 ^ 124 := by
    have a := prod _ _ s1 s1; have b := prod _ _ s2 s2
    unfold square
    simp only [larger_eq_max]
    split_ifs
    · exact ⟨a, b⟩
    · exact ⟨b, a⟩
    · exact ⟨by norm_num, abs_max_lt a b⟩
  refine ⟨⟨by rw [scale_eq]; exact hD1, by rw [scale_eq]; exact hD2⟩, ?_, ⟨prod _ _ s1 s1,
    prod _ _ s2 s2⟩, ?_, ⟨hP.1, hP.2, hS.1, hS.2⟩, ?_⟩
  · intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> apply prod <;> assumption
  · intro x hx
    rw [scale_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> apply scl <;> assumption
  · rw [scale_eq]
    have e1 := scl _ c1; have e2 := scl _ c2; have e3 := scl _ d1; have e4 := scl _ d2
    have := hP.1; have := hP.2; have := hS.1; have := hS.2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] at * <;> constructor <;> omega

theorem moment_stage_out_fits {w : MomentEvidence} {stage : Stage} (hw : MomentAdmitted w)
    (h : moment_stage w = .ok stage) :
    |stage.m.1| ≤ 2 ^ 125 ∧ |stage.m.2| ≤ 2 ^ 125 ∧ stage.m.1 ≤ stage.m.2 ∧ 0 ≤ stage.t.1 ∧
      stage.t.1 ≤ stage.t.2 ∧ stage.t.2 < 2 ^ 62 := by
  have hf := moment_stage_fits hw
  have hr := moment_stage_range h hw
  obtain ⟨e1, e2, e3, e4⟩ := hf.differences
  rw [scale_eq] at e1 e2
  have hD := two_pow_pos w.fractional_bits
  have hprod : (product w.retained_mean w.omitted_mean).1 ≤ (product w.retained_mean w.omitted_mean).2 := by
    simp only [product, smaller_eq_min, larger_eq_max]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hm : floor_shift (w.cross.1 * 2 ^ w.fractional_bits - (product w.retained_mean w.omitted_mean).2)
      w.fractional_bits ≤ ceil_shift (w.cross.2 * 2 ^ w.fractional_bits -
        (product w.retained_mean w.omitted_mean).1) w.fractional_bits := by
    apply floor_shift_le_ceil_shift
    have := mul_le_mul_of_nonneg_right hw.cross.2.2 hD.le
    linarith
  have hsq : (square w.omitted_mean).1 ≤ (square w.omitted_mean).2 := by
    have hb := hw.omitted_mean.2.2
    unfold square
    simp only [larger_eq_max]
    split_ifs with h1 h2
    · exact mul_self_le_mul_self h1 hb
    · nlinarith
    · exact le_max_of_le_left (mul_self_nonneg _)
  have ht (hth : 0 ≤ w.omitted_square.2 * 2 ^ w.fractional_bits - (square w.omitted_mean).1) :
      floor_shift (larger (w.omitted_square.1 * 2 ^ w.fractional_bits - (square w.omitted_mean).2) 0)
        w.fractional_bits ≤ ceil_shift (w.omitted_square.2 * 2 ^ w.fractional_bits -
          (square w.omitted_mean).1) w.fractional_bits := by
    apply floor_shift_le_ceil_shift
    rw [larger_eq_max]
    refine max_le ?_ hth
    have := mul_le_mul_of_nonneg_right hw.omitted_square.2.2 hD.le
    linarith
  unfold moment_stage at h
  simp only [widen, scale_eq] at h
  split_ifs at h with h0 h1 h2 h3 h4 <;> simp only [Except.ok.injEq] at h <;> subst h
  · norm_num
  · exact ⟨by norm_num, by norm_num, le_rfl, hr.1, ht (by omega), by simpa [LIMIT] using hr.2⟩
  · exact ⟨(shift_abs_le _ 125 e1).1, (shift_abs_le _ 125 e2).2, hm, hr.1, ht (by omega),
      by simpa [LIMIT] using hr.2⟩

theorem independent_fits {stage : Stage} (hm1 : |stage.m.1| ≤ 2 ^ 125) (hm2 : |stage.m.2| ≤ 2 ^ 125)
    (ht0 : 0 ≤ stage.t.1) (ht1 : stage.t.2 < 2 ^ 62) (ht : stage.t.1 ≤ stage.t.2) :
    |2 * stage.m.1| ≤ 2 ^ 126 ∧ |2 * stage.m.2| ≤ 2 ^ 126 ∧
      Fits (2 * stage.m.1 + stage.t.1) ∧ Fits (2 * stage.m.2 + stage.t.2) := by
  rw [abs_le] at hm1 hm2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega
  · constructor <;> omega
  · constructor <;> omega

/-! ### `floor_sqrt`, `ceil_sqrt` -/

/-- One loop step from a state with `0 ≤ low`, `high - low = 2^(n+1)`, `high ≤ 2^63`. -/
theorem floor_sqrt_step_fits {low high : ℤ} {n : ℕ} (h0 : 0 ≤ low) (hh : high ≤ 2 ^ 63)
    (hg : high - low = 2 ^ (n + 1)) :
    0 < high - low ∧ high - low ≤ 2 ^ 63 ∧ (high - low) >>> 1 = 2 ^ n ∧
      0 ≤ low + ((high - low) >>> 1) ∧ low + ((high - low) >>> 1) < 2 ^ 63 ∧
      (low + ((high - low) >>> 1)) * (low + ((high - low) >>> 1)) < 2 ^ 126 := by
  have hp : (0 : ℤ) < 2 ^ n := two_pow_pos n
  have hs : (high - low) >>> 1 = 2 ^ n := by rw [hg, half_two_pow]
  have hpow : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
  rw [hs]
  have hm : low + 2 ^ n < 2 ^ 63 := by omega
  refine ⟨by omega, by omega, rfl, by omega, hm, ?_⟩
  have : 0 ≤ low + 2 ^ n := by omega
  calc (low + 2 ^ n) * (low + 2 ^ n) < 2 ^ 63 * 2 ^ 63 := by nlinarith
    _ = 2 ^ 126 := by norm_num

theorem ceil_sqrt_fits {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 126) :
    floor_sqrt x * floor_sqrt x < 2 ^ 126 ∧ floor_sqrt x + 1 ≤ 2 ^ 63 := by
  obtain ⟨a, b, c, _⟩ := floor_sqrt_spec h0 h1
  exact ⟨by linarith, by omega⟩

/-! ### `joint` and `joint_lower` -/

theorem time_value_fits {time low v : ℤ} (ht0 : 0 ≤ time) (ht1 : time < 2 ^ 62) (hv0 : 0 ≤ v)
    (hv1 : v < 2 ^ 62) (hl : |low| ≤ 2 ^ 62) :
    0 ≤ v * time ∧ v * time < 2 ^ 124 ∧ low * low ≤ 2 ^ 124 ∧ 4 * v < 2 ^ 64 ∧
      4 * v * time < 2 ^ 126 ∧ |2 * low| ≤ 2 ^ 63 ∧ |time + 2 * low| < 2 ^ 64 ∧
      |time - ceil_sqrt (4 * v * time)| < 2 ^ 64 ∧ |time_value time low v| < 2 ^ 64 := by
  have hvt : v * time < 2 ^ 124 := by
    calc v * time < 2 ^ 62 * 2 ^ 62 := by nlinarith
      _ = 2 ^ 124 := by norm_num
  have hll : low * low ≤ 2 ^ 124 := by
    have := mul_abs_le (m := 62) (n := 62) hl hl
    rw [abs_mul_self] at this
    simpa using this
  have h4 : 4 * v * time < 2 ^ 126 := by nlinarith
  have h40 : 0 ≤ 4 * v * time := by positivity
  obtain ⟨c0, c1, _, _⟩ := ceil_sqrt_spec h40 h4
  rw [abs_le] at hl
  have hcs : |time - ceil_sqrt (4 * v * time)| < 2 ^ 64 := by
    rw [abs_lt]; constructor <;> omega
  have hsum : |time + 2 * low| < 2 ^ 64 := by rw [abs_lt]; constructor <;> omega
  refine ⟨by positivity, hvt, hll, by omega, h4, by rw [abs_le]; constructor <;> omega, hsum, hcs, ?_⟩
  unfold time_value
  split_ifs
  · exact hsum
  · exact hcs

theorem kink_value_fits {root low v : ℤ} (hr0 : 0 ≤ root) (hr1 : root ≤ 2 ^ 62) (hv : 0 < v)
    (hl : |low| ≤ 2 ^ 62) :
    root * root ≤ 2 ^ 124 ∧ 0 ≤ Int.tdiv (root * root) v ∧ Int.tdiv (root * root) v ≤ 2 ^ 124 ∧
      |2 * larger low (-root)| ≤ 2 ^ 63 ∧ |kink_value root low v| ≤ 2 ^ 124 + 2 ^ 63 := by
  have hrr : root * root ≤ 2 ^ 124 := by
    calc root * root ≤ 2 ^ 62 * 2 ^ 62 := mul_le_mul hr1 hr1 hr0 (by positivity)
      _ = 2 ^ 124 := by norm_num
  have hrr0 : 0 ≤ root * root := mul_self_nonneg root
  have hd0 : 0 ≤ Int.tdiv (root * root) v := by
    rw [Int.tdiv_eq_ediv_of_nonneg hrr0]; exact Int.ediv_nonneg hrr0 hv.le
  have hd1 : Int.tdiv (root * root) v ≤ 2 ^ 124 := by
    rw [Int.tdiv_eq_ediv_of_nonneg hrr0]
    exact (Int.ediv_le_self _ hrr0).trans hrr
  have hlg : |2 * larger low (-root)| ≤ 2 ^ 63 := by
    rw [larger_eq_max, abs_le]; rw [abs_le] at hl
    constructor <;> omega
  refine ⟨hrr, hd0, hd1, hlg, ?_⟩
  unfold kink_value
  rw [abs_le] at hlg ⊢
  constructor <;> omega

theorem joint_lower_fits {low high t0 t1 v : ℤ} (hv0 : 0 < v) (hv1 : v < 2 ^ 62)
    (hl : -2 ^ 62 ≤ low) (hlh : low ≤ high) (hh : high ≤ 2 ^ 62) (ht0 : 0 ≤ t0) (ht : t0 ≤ t1)
    (ht1 : t1 < 2 ^ 62) :
    0 ≤ (if low > 0 then low else if high < 0 then -high else 0) ∧
      (if low > 0 then low else if high < 0 then -high else 0) ≤ 2 ^ 62 ∧
      v * t0 < 2 ^ 124 ∧ v * t1 < 2 ^ 124 ∧ low * low ≤ 2 ^ 124 ∧
      |joint_lower low high (t0, t1) v| < 2 ^ 125 := by
  have hla : |low| ≤ 2 ^ 62 := abs_le.mpr ⟨hl, by omega⟩
  have T0 := time_value_fits ht0 (by omega) hv0.le hv1 hla (low := low)
  have T1 := time_value_fits (by omega) ht1 hv0.le hv1 hla (low := low) (time := t1)
  have TV := time_value_fits hv0.le hv1 hv0.le hv1 hla (low := low) (time := v)
  have a := T0.2.2.2.2.2.2.2.2
  have b := T1.2.2.2.2.2.2.2.2
  have c := TV.2.2.2.2.2.2.2.2
  rw [abs_lt] at a b c
  have upper : joint_lower low high (t0, t1) v < 2 ^ 125 :=
    lt_of_le_of_lt (joint_lower_le_last (low := low) (high := high) (t0 := t0) (t1 := t1) (V := v))
      (by omega)
  unfold joint_lower
  simp only [smaller_eq_min]
  set gap := (if low > 0 then low else if high < 0 then -high else 0) with hgap
  have hg0 : 0 ≤ gap := by rw [hgap]; split_ifs <;> omega
  have hg1 : gap ≤ 2 ^ 62 := by rw [hgap]; split_ifs <;> omega
  have d := (kink_value_fits hg0 hg1 hv0 hla (low := low)).2.2.2.2
  rw [abs_le] at d
  refine ⟨hg0, hg1, T0.2.1, T1.2.1, T0.2.2.1, ?_⟩
  rw [abs_lt]
  refine ⟨?_, by unfold joint_lower at upper; simp only [smaller_eq_min] at upper; rw [← hgap] at upper; exact upper⟩
  rcases lt_or_ge low 0 with hneg | hpos
  · have e := (kink_value_fits (root := -low) (by omega) (by omega) hv0 hla (low := low)).2.2.2.2
    rw [abs_le] at e
    split_ifs <;> simp only [lt_min_iff] <;> omega
  · split_ifs <;> simp only [lt_min_iff] <;> omega

theorem joint_fits {stage : Stage} {v : ℤ} (hv0 : 0 ≤ v) (hv1 : v < 2 ^ 62)
    (ht0 : 0 ≤ stage.t.1) (ht : stage.t.1 ≤ stage.t.2) (ht1 : stage.t.2 < 2 ^ 62) :
    0 ≤ v * stage.t.2 ∧ v * stage.t.2 < 2 ^ 124 ∧
      floor_sqrt (v * stage.t.2) * floor_sqrt (v * stage.t.2) < 2 ^ 124 ∧
      0 ≤ ceil_sqrt (v * stage.t.2) ∧ ceil_sqrt (v * stage.t.2) ≤ 2 ^ 62 ∧
      4 * (v * stage.t.2) < 2 ^ 126 ∧ 0 ≤ ceil_sqrt (4 * (v * stage.t.2)) ∧
      ceil_sqrt (4 * (v * stage.t.2)) ≤ 2 ^ 63 := by
  have hR0 : 0 ≤ v * stage.t.2 := mul_nonneg hv0 (ht0.trans ht)
  have hR1 : v * stage.t.2 < 2 ^ 124 := by
    calc v * stage.t.2 < 2 ^ 62 * 2 ^ 62 := by nlinarith
      _ = 2 ^ 124 := by norm_num
  obtain ⟨f0, _, f2, _⟩ := floor_sqrt_spec hR0 (by linarith)
  obtain ⟨c0, _, c2, c3⟩ := ceil_sqrt_spec hR0 (by linarith)
  have hc : ceil_sqrt (v * stage.t.2) ≤ 2 ^ 62 := c3 _ (by norm_num) (by linarith)
  obtain ⟨d0, d1, _, _⟩ := ceil_sqrt_spec (by positivity : 0 ≤ 4 * (v * stage.t.2)) (by linarith)
  exact ⟨hR0, hR1, by linarith, c0, hc, by linarith, d0, d1⟩

/-- After the Cauchy-Schwarz check, the clamped `m` words lie in `[-2^62, 2^62]`. -/
theorem joint_clamp_fits {stage : Stage} {v : ℤ} (hv0 : 0 ≤ v) (hv1 : v < 2 ^ 62)
    (ht0 : 0 ≤ stage.t.1) (ht : stage.t.1 ≤ stage.t.2) (ht1 : stage.t.2 < 2 ^ 62)
    (hm : stage.m.1 ≤ stage.m.2)
    (hcs : ¬ (stage.m.1 > floor_sqrt (v * stage.t.2) ∨ stage.m.2 < -floor_sqrt (v * stage.t.2))) :
    -2 ^ 62 ≤ larger stage.m.1 (-ceil_sqrt (v * stage.t.2)) ∧
      larger stage.m.1 (-ceil_sqrt (v * stage.t.2)) ≤ smaller stage.m.2 (ceil_sqrt (v * stage.t.2)) ∧
      smaller stage.m.2 (ceil_sqrt (v * stage.t.2)) ≤ 2 ^ 62 ∧
      |2 * smaller stage.m.2 (ceil_sqrt (v * stage.t.2))| ≤ 2 ^ 63 ∧
      |stage.t.2 + smaller (2 * smaller stage.m.2 (ceil_sqrt (v * stage.t.2)))
        (ceil_sqrt (4 * (v * stage.t.2)))| < 2 ^ 64 := by
  have ht1' : 0 ≤ stage.t.2 := ht0.trans ht
  have hR0 : 0 ≤ v * stage.t.2 := mul_nonneg hv0 ht1'
  have hR1 : v * stage.t.2 < 2 ^ 124 := by
    calc v * stage.t.2 < 2 ^ 62 * 2 ^ 62 := by nlinarith
      _ = 2 ^ 124 := by norm_num
  obtain ⟨f0, _, f2, f3⟩ := floor_sqrt_spec hR0 (by linarith)
  obtain ⟨c0, _, c2, c3⟩ := ceil_sqrt_spec hR0 (by linarith)
  have hc : ceil_sqrt (v * stage.t.2) ≤ 2 ^ 62 := c3 _ (by norm_num) (by linarith)
  have hfc : floor_sqrt (v * stage.t.2) ≤ ceil_sqrt (v * stage.t.2) := by
    by_contra h; push Not at h; nlinarith
  obtain ⟨d0, d1, _, _⟩ := ceil_sqrt_spec (by positivity : 0 ≤ 4 * (v * stage.t.2)) (by linarith)
  push Not at hcs
  simp only [larger_eq_max, smaller_eq_min]
  have hhi : min stage.m.2 (ceil_sqrt (v * stage.t.2)) ≤ 2 ^ 62 := min_le_of_right_le hc
  have hlo : -2 ^ 62 ≤ min stage.m.2 (ceil_sqrt (v * stage.t.2)) := le_min (by omega) (by omega)
  refine ⟨le_max_of_le_right (by omega), max_le (le_min hm (by omega)) (le_min (by omega) (by omega)),
    hhi, by rw [abs_le]; constructor <;> omega, ?_⟩
  rw [abs_lt]
  constructor <;> omega

/-- The ball words: `v B^2 < 2^124` and the reach is at most `2^62`. -/
theorem ball_fits {w : BallEvidence} (hw : BallAdmitted w) :
    0 ≤ w.retained_variance_upper * w.omitted_variance_upper ∧
      w.retained_variance_upper * w.omitted_variance_upper < 2 ^ 124 ∧
      0 ≤ ceil_sqrt (w.retained_variance_upper * w.omitted_variance_upper) ∧
      ceil_sqrt (w.retained_variance_upper * w.omitted_variance_upper) ≤ 2 ^ 62 := by
  obtain ⟨_, ⟨a0, a1⟩, ⟨b0, b1⟩⟩ := hw
  unfold LIMIT at a1 b1
  have h0 : 0 ≤ w.retained_variance_upper * w.omitted_variance_upper := mul_nonneg a0 b0
  have h1 : w.retained_variance_upper * w.omitted_variance_upper < 2 ^ 124 := by
    calc w.retained_variance_upper * w.omitted_variance_upper < 2 ^ 62 * 2 ^ 62 := by nlinarith
      _ = 2 ^ 124 := by norm_num
  obtain ⟨c0, _, _, c3⟩ := ceil_sqrt_spec h0 (by linarith)
  exact ⟨h0, h1, c0, c3 _ (by norm_num) (by linarith)⟩

end Navier.FreeSurfaceResponse.ExposureCovariance

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.fits_of_abs_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.fits_of_abs_lt

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.word_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.word_abs

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.mul_abs_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.mul_abs_lt

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.mul_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.mul_abs_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.shift_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.shift_abs_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.abs_min_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.abs_min_lt

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.abs_max_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.abs_max_lt

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.moment_stage_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.moment_stage_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.moment_stage_out_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.moment_stage_out_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.independent_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.independent_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.floor_sqrt_step_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.floor_sqrt_step_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.ceil_sqrt_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.ceil_sqrt_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.time_value_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.time_value_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.kink_value_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.kink_value_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.joint_lower_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.joint_lower_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.joint_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.joint_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.joint_clamp_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.joint_clamp_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.ball_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.ball_fits
