import Navier.FreeSurfaceResponse.ExposureMoments.SincSound
import Navier.FreeSurfaceResponse.ExposureCovariance.Ranges

/-! Every intermediate of `outward.rs`, `centre.rs` and `sinc.rs` stays inside `i128` on admitted
words: multiples `m ≤ 16` and spans `1 ≤ s ≤ 2^64`, so `p = m s ≤ 2^68`; evaluator endpoints
below `2^49` (`EvaluatorSound.bounded`). The largest sites are `z^2 ≤ 2^122` and
`low · square, high · square ≤ 2^122` in `polynomial`, `PI_LO p < 2^118` in `argument`, the
`window` product of two Q62 factors (`≤ 2^124`), and `sine · 2^62 ≤ 2^110` in `quotient`. -/

namespace Navier.FreeSurfaceResponse.ExposureMoments

open Navier.FreeSurfaceResponse.ExposureCovariance (Fits fits_of_abs_lt)

set_option autoImplicit false

/-! ### Primitives -/

theorem abs_mul_le_pow {a b : ℤ} {m n : ℕ} (ha : |a| ≤ 2 ^ m) (hb : |b| ≤ 2 ^ n) :
    |a * b| ≤ 2 ^ (m + n) := by
  rw [abs_mul, pow_add]
  exact mul_le_mul ha hb (abs_nonneg b) (by positivity)

theorem fits_of_abs_le {z : ℤ} {k : ℕ} (h : |z| ≤ 2 ^ k) (hk : k < 127) : Fits z :=
  fits_of_abs_lt (lt_of_le_of_lt h (pow_lt_pow_right₀ (by norm_num) hk))

/-- All four corner products of `product a b` fit when the endpoint bit sizes add below `127`. -/
structure ProductFits (a b : Interval) : Prop where
  first : Fits (a.1 * b.1)
  second : Fits (a.1 * b.2)
  third : Fits (a.2 * b.1)
  fourth : Fits (a.2 * b.2)

theorem product_fits {a b : Interval} {m n : ℕ} (hmn : m + n < 127) (ha1 : |a.1| ≤ 2 ^ m)
    (ha2 : |a.2| ≤ 2 ^ m) (hb1 : |b.1| ≤ 2 ^ n) (hb2 : |b.2| ≤ 2 ^ n) : ProductFits a b :=
  ⟨fits_of_abs_le (abs_mul_le_pow ha1 hb1) hmn, fits_of_abs_le (abs_mul_le_pow ha1 hb2) hmn,
    fits_of_abs_le (abs_mul_le_pow ha2 hb1) hmn, fits_of_abs_le (abs_mul_le_pow ha2 hb2) hmn⟩

theorem product_abs_le {a b : Interval} {m n : ℕ} (ha1 : |a.1| ≤ 2 ^ m) (ha2 : |a.2| ≤ 2 ^ m)
    (hb1 : |b.1| ≤ 2 ^ n) (hb2 : |b.2| ≤ 2 ^ n) :
    |(product a b).1| ≤ 2 ^ (m + n) ∧ |(product a b).2| ≤ 2 ^ (m + n) := by
  have c1 := abs_mul_le_pow ha1 hb1
  have c2 := abs_mul_le_pow ha1 hb2
  have c3 := abs_mul_le_pow ha2 hb1
  have c4 := abs_mul_le_pow ha2 hb2
  simp only [product, smaller_eq_min, larger_eq_max]
  constructor <;> rw [abs_le] at * <;> constructor <;> omega

/-- A shift never grows a word. -/
theorem shift_abs_le {x : ℤ} (s : ℕ) {k : ℤ} (h : |x| ≤ k) :
    |floor_shift x s| ≤ k ∧ |ceil_shift x s| ≤ k := by
  have hp : (0 : ℤ) < 2 ^ s := by positivity
  have f1 := ExposureCovariance.floor_shift_mul_le x s
  have f2 := ExposureCovariance.lt_floor_shift_succ_mul x s
  have c1 := ExposureCovariance.le_ceil_shift_mul x s
  have c2 := ExposureCovariance.ceil_shift_pred_mul_lt x s
  rw [← floor_shift_eq] at f1 f2
  rw [← ceil_shift_eq] at c1 c2
  have hk := abs_le.mp h
  have h1 : (1 : ℤ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  constructor <;> rw [abs_le] <;> constructor <;> by_contra hc <;> push Not at hc <;> nlinarith

theorem clamp_abs_le (x : Interval) {bound : ℤ} (hb : 0 ≤ bound) :
    |(clamp x bound).1| ≤ bound ∧ |(clamp x bound).2| ≤ bound := by
  simp only [clamp, smaller_eq_min, larger_eq_max]
  constructor <;> rw [abs_le] <;> constructor <;> omega

/-! ### `argument` -/

structure ArgumentFits (p : ℤ) : Prop where
  lower : Fits (PI_LO * p)
  upper : Fits ((PI_LO + 1) * p)
  negated : Fits (-((PI_LO + 1) * p))

theorem argument_fits {p : ℤ} (h0 : 0 ≤ p) (h1 : p ≤ 2 ^ 68) : ArgumentFits p := by
  have b : (PI_LO + 1) * p ≤ 2 ^ 118 := by
    have : (PI_LO + 1) * p ≤ (PI_LO + 1) * 2 ^ 68 := mul_le_mul_of_nonneg_left h1 (by unfold PI_LO; norm_num)
    unfold PI_LO at this ⊢
    omega
  have l0 : 0 ≤ PI_LO * p := mul_nonneg (by unfold PI_LO; norm_num) h0
  have l1 : PI_LO * p ≤ (PI_LO + 1) * p := by nlinarith
  refine ⟨fits_of_abs_le (k := 118) ?_ (by norm_num), fits_of_abs_le (k := 118) ?_ (by norm_num),
    fits_of_abs_le (k := 118) ?_ (by norm_num)⟩ <;> rw [abs_le] <;> constructor <;> omega

theorem argument_abs_le {p : ℤ} (h0 : 0 ≤ p) (h1 : p ≤ 2 ^ 68) (bits : ℕ) :
    |(argument p bits).1| ≤ 2 ^ 118 ∧ |(argument p bits).2| ≤ 2 ^ 118 := by
  have b : (PI_LO + 1) * p ≤ 2 ^ 118 := by
    have : (PI_LO + 1) * p ≤ (PI_LO + 1) * 2 ^ 68 := mul_le_mul_of_nonneg_left h1 (by unfold PI_LO; norm_num)
    unfold PI_LO at this ⊢
    omega
  have l0 : 0 ≤ PI_LO * p := mul_nonneg (by unfold PI_LO; norm_num) h0
  have l1 : PI_LO * p ≤ (PI_LO + 1) * p := by nlinarith
  rw [argument_eq]
  have a := shift_abs_le (112 - bits) (x := PI_LO * p) (k := 2 ^ 118) (by rw [abs_le]; omega)
  have c := shift_abs_le (112 - bits) (x := (PI_LO + 1) * p) (k := 2 ^ 118) (by rw [abs_le]; omega)
  exact ⟨a.1, c.2⟩

/-! ### `polynomial` -/

/-- The operator sites of one `polynomial` pass. -/
structure PolynomialStepFits (square : Interval) (state : ℤ × ℤ × Interval) : Prop where
  low : Fits (state.1 * square.1)
  high : Fits (state.2.1 * square.2)
  negated : Fits (-(state.2.1 * square.2))

/-- Range invariant of the loop: both terms in `[0, 2^62]`, totals below `(n + 1) 2^62`. -/
structure PolynomialRange (n : ℕ) (state : ℤ × ℤ × Interval) : Prop where
  low : 0 ≤ state.1 ∧ state.1 ≤ 2 ^ 62
  high : 0 ≤ state.2.1 ∧ state.2.1 ≤ 2 ^ 62
  total : |state.2.2.1| ≤ (n + 1) * 2 ^ 62 ∧ |state.2.2.2| ≤ (n + 1) * 2 ^ 62

theorem polynomial_step_range {square : Interval} (s0 : 0 ≤ square.1) (s1 : square.1 ≤ 2 ^ 60)
    (s2 : 0 ≤ square.2) (s3 : square.2 ≤ 2 ^ 60) {n : ℕ} (hn : n < 8) {state : ℤ × ℤ × Interval}
    (r : PolynomialRange n state) :
    PolynomialStepFits square state ∧ PolynomialRange (n + 1) (polynomial_step square state n) := by
  obtain ⟨⟨l0, l1⟩, ⟨h0, h1⟩, ⟨t1, t2⟩⟩ := r
  have pl : 0 ≤ state.1 * square.1 ∧ state.1 * square.1 ≤ 2 ^ 122 :=
    ⟨mul_nonneg l0 s0, by nlinarith⟩
  have ph : 0 ≤ state.2.1 * square.2 ∧ state.2.1 * square.2 ≤ 2 ^ 122 :=
    ⟨mul_nonneg h0 s2, by nlinarith⟩
  have fits : PolynomialStepFits square state :=
    ⟨fits_of_abs_le (k := 122) (by rw [abs_le]; omega) (by norm_num),
      fits_of_abs_le (k := 122) (by rw [abs_le]; omega) (by norm_num),
      fits_of_abs_le (k := 122) (by rw [abs_le]; omega) (by norm_num)⟩
  refine ⟨fits, ?_⟩
  have hden := denominators_getD hn
  have hd : (6 : ℤ) ≤ DENOMINATORS.getD n 1 := by rw [hden]; nlinarith
  have hd0 : 0 < DENOMINATORS.getD n 1 := by omega
  have fl := ExposureCovariance.floor_shift_mul_le (state.1 * square.1) SINC_BITS
  have fl0 : 0 ≤ floor_shift (state.1 * square.1) SINC_BITS :=
    ExposureCovariance.floor_shift_nonneg pl.1 _
  rw [← floor_shift_eq] at fl
  have fl1 : floor_shift (state.1 * square.1) SINC_BITS ≤ 2 ^ 60 := by
    simp only [SINC_BITS] at fl ⊢
    nlinarith
  have cl := ExposureCovariance.ceil_shift_pred_mul_lt (state.2.1 * square.2) SINC_BITS
  rw [← ceil_shift_eq] at cl
  have cl0 : 0 ≤ ceil_shift (state.2.1 * square.2) SINC_BITS := by
    have := ExposureCovariance.le_ceil_shift_mul (state.2.1 * square.2) SINC_BITS
    rw [← ceil_shift_eq] at this
    simp only [SINC_BITS] at this ⊢
    nlinarith
  have cl1 : ceil_shift (state.2.1 * square.2) SINC_BITS ≤ 2 ^ 60 + 1 := by
    simp only [SINC_BITS] at cl ⊢
    nlinarith
  have nl0 : 0 ≤ (floor_shift (state.1 * square.1) SINC_BITS).tdiv (DENOMINATORS.getD n 1) := by
    rw [Int.tdiv_eq_ediv_of_nonneg fl0]
    exact Int.ediv_nonneg fl0 hd0.le
  have nl1 : (floor_shift (state.1 * square.1) SINC_BITS).tdiv (DENOMINATORS.getD n 1) ≤ 2 ^ 62 := by
    rw [Int.tdiv_eq_ediv_of_nonneg fl0]
    exact (Int.ediv_le_self _ fl0).trans (by omega)
  have nh0 : 0 ≤ ceil_div (ceil_shift (state.2.1 * square.2) SINC_BITS) (DENOMINATORS.getD n 1) := by
    have := le_ceil_div (x := ceil_shift (state.2.1 * square.2) SINC_BITS) hd0
    have hr : (0 : ℝ) ≤ ((ceil_shift (state.2.1 * square.2) SINC_BITS : ℤ) : ℝ) /
        ((DENOMINATORS.getD n 1 : ℤ) : ℝ) := div_nonneg (by exact_mod_cast cl0) (by exact_mod_cast hd0.le)
    exact_mod_cast hr.trans this
  have nh1 : ceil_div (ceil_shift (state.2.1 * square.2) SINC_BITS) (DENOMINATORS.getD n 1) ≤ 2 ^ 62 := by
    rw [ceil_div_eq hd0]
    have := Int.lt_ediv_add_one_mul_self (-ceil_shift (state.2.1 * square.2) SINC_BITS) hd0
    nlinarith
  refine ⟨⟨nl0, nl1⟩, ⟨nh0, nh1⟩, ?_⟩
  simp only [polynomial_step]
  push_cast
  split_ifs <;> refine ⟨?_, ?_⟩ <;> rw [abs_le] at t1 t2 ⊢ <;> constructor <;> nlinarith

theorem polynomial_range_loop {square : Interval} (s0 : 0 ≤ square.1) (s1 : square.1 ≤ 2 ^ 60)
    (s2 : 0 ≤ square.2) (s3 : square.2 ≤ 2 ^ 60) :
    ∀ n ≤ 8, PolynomialRange n
      ((List.range n).foldl (polynomial_step square) (SINC_ONE, SINC_ONE, (SINC_ONE, SINC_ONE)))
  | 0, _ => ⟨⟨by norm_num [SINC_ONE], by norm_num [SINC_ONE]⟩,
      ⟨by norm_num [SINC_ONE], by norm_num [SINC_ONE]⟩, by norm_num [SINC_ONE]⟩
  | n + 1, hn => by
    rw [List.range_succ, List.foldl_append]
    exact (polynomial_step_range s0 s1 s2 s3 (by omega)
      (polynomial_range_loop s0 s1 s2 s3 n (by omega))).2

/-- Every site of `polynomial z` fits for a word `0 ≤ z ≤ 2^61`. -/
structure PolynomialFits (z : ℤ) : Prop where
  square : Fits (z * z)
  negated : Fits (-(z * z))
  steps : ∀ n < 8, PolynomialStepFits (floor_shift (z * z) SINC_BITS, ceil_shift (z * z) SINC_BITS)
    ((List.range n).foldl (polynomial_step (floor_shift (z * z) SINC_BITS,
      ceil_shift (z * z) SINC_BITS)) (SINC_ONE, SINC_ONE, (SINC_ONE, SINC_ONE)))
  result : |(polynomial z).1| ≤ 9 * 2 ^ 62 ∧ |(polynomial z).2| ≤ 9 * 2 ^ 62

theorem polynomial_fits {z : ℤ} (h0 : 0 ≤ z) (h1 : z ≤ 2 ^ 61) : PolynomialFits z := by
  have zz : 0 ≤ z * z ∧ z * z ≤ 2 ^ 122 := ⟨mul_nonneg h0 h0, by nlinarith⟩
  have f := ExposureCovariance.floor_shift_mul_le (z * z) SINC_BITS
  have c := ExposureCovariance.ceil_shift_pred_mul_lt (z * z) SINC_BITS
  have c' := ExposureCovariance.le_ceil_shift_mul (z * z) SINC_BITS
  rw [← floor_shift_eq] at f
  rw [← ceil_shift_eq] at c c'
  have s0 : 0 ≤ floor_shift (z * z) SINC_BITS := ExposureCovariance.floor_shift_nonneg zz.1 _
  have s1 : floor_shift (z * z) SINC_BITS ≤ 2 ^ 60 := by
    simp only [SINC_BITS] at f ⊢
    nlinarith
  have s2 : 0 ≤ ceil_shift (z * z) SINC_BITS := by
    simp only [SINC_BITS] at c' ⊢
    nlinarith
  have s3 : ceil_shift (z * z) SINC_BITS ≤ 2 ^ 60 := by
    have : z * z ≤ 2 ^ 60 * 2 ^ SINC_BITS := by simp only [SINC_BITS]; omega
    exact ExposureCovariance.ceil_shift_le_of_le_mul SINC_BITS this
  have loop := polynomial_range_loop
    (square := (floor_shift (z * z) SINC_BITS, ceil_shift (z * z) SINC_BITS)) s0 s1 s2 s3
  refine ⟨fits_of_abs_le (k := 122) (by rw [abs_le]; omega) (by norm_num),
    fits_of_abs_le (k := 122) (by rw [abs_le]; omega) (by norm_num),
    fun n hn => (polynomial_step_range s0 s1 s2 s3 hn (loop n hn.le)).1, ?_⟩
  have r := (loop 8 le_rfl).total
  norm_num at r
  exact r

/-! ### `taylor`, `quotient`, `sinc`, `window`, `normalized` -/

/-- `directed n` multiplies an `i64` word by `2^48`. -/
theorem directed_fits {n : ℤ} (h : |n| < 2 ^ 63) : Fits (n * PHASE_ONE) :=
  fits_of_abs_le (k := 111) (by
    rw [abs_mul, PHASE_ONE, abs_of_pos (by norm_num : (0 : ℤ) < 2 ^ 48)]
    have : |n| ≤ 2 ^ 63 := h.le
    calc |n| * 2 ^ 48 ≤ 2 ^ 63 * 2 ^ 48 := by nlinarith
      _ = 2 ^ 111 := by norm_num) (by norm_num)

/-- `normalized` is cut to `[-1, 1]` at Q48 on the side it rounds toward. -/
theorem normalized_bounds (x : Interval) :
    -PHASE_ONE ≤ (normalized x).1 ∧ (normalized x).2 ≤ PHASE_ONE := by
  simp only [normalized, larger_eq_max, smaller_eq_min]
  exact ⟨le_max_right _ _, min_le_right _ _⟩

/-- The sites of `quotient`: the two numerators. -/
structure QuotientFits (evaluate : Evaluator) (p : ℕ) : Prop where
  lower : Fits ((normalized (evaluate (1, 0) ((p >>> 1) % TURN, 0)).2).1 * SINC_ONE)
  upper : Fits ((normalized (evaluate (1, 0) ((p >>> 1) % TURN, 0)).2).2 * SINC_ONE)
  directed : Fits ((evaluate (1, 0) ((p >>> 1) % TURN, 0)).2.1 * PHASE_ONE) ∧
    Fits ((evaluate (1, 0) ((p >>> 1) % TURN, 0)).2.2 * PHASE_ONE)

theorem floor_div_abs_le (x : ℤ) {d : ℤ} (hd : 0 < d) : |floor_div x d| ≤ |x| := by
  rw [floor_div_eq hd]
  exact Int.abs_ediv_le_abs x d

theorem ceil_div_abs_le (x : ℤ) {d : ℤ} (hd : 0 < d) : |ceil_div x d| ≤ |x| := by
  rw [ceil_div_eq hd, abs_neg]
  exact (Int.abs_ediv_le_abs (-x) d).trans (by rw [abs_neg])

theorem directed_abs_le {n : ℤ} (hx : |n| < 2 ^ 63) (upper : Bool) :
    |directed n upper| ≤ 2 ^ 111 := by
  have b : |n * PHASE_ONE| ≤ 2 ^ 111 := by
    rw [abs_mul, PHASE_ONE, abs_of_pos (by norm_num : (0 : ℤ) < 2 ^ 48)]
    nlinarith
  have hd : 0 < (if decide (n ≥ 0) = upper then ROOT_LO else ROOT_LO + 1) := by
    split_ifs <;> (unfold ROOT_LO; norm_num)
  cases upper
  · exact (floor_div_abs_le _ hd).trans b
  · exact (ceil_div_abs_le _ hd).trans b

/-- Dividing `n 2^48` by a divisor of at least `2^48` gives at most `|n| + 1` either way. -/
theorem div_q48_abs_le {n d : ℤ} (hd : 2 ^ 48 ≤ d) :
    |floor_div (n * PHASE_ONE) d| ≤ |n| + 1 ∧ |ceil_div (n * PHASE_ONE) d| ≤ |n| + 1 := by
  have hd0 : 0 < d := lt_of_lt_of_le (by norm_num) hd
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hdr' : (2 : ℝ) ^ 48 ≤ d := by exact_mod_cast hd
  have ex : ((n * PHASE_ONE : ℤ) : ℝ) = (n : ℝ) * 2 ^ 48 := by rw [PHASE_ONE]; push_cast; ring
  have q : |((n * PHASE_ONE : ℤ) : ℝ) / d| ≤ |(n : ℝ)| := by
    rw [abs_div, abs_of_pos hdr, div_le_iff₀ hdr, ex, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    exact mul_le_mul_of_nonneg_left hdr' (abs_nonneg _)
  have qa := abs_le.mp q
  have f1 := floor_div_le (x := n * PHASE_ONE) hd0
  have c1 := le_ceil_div (x := n * PHASE_ONE) hd0
  have f2 : ((n * PHASE_ONE : ℤ) : ℝ) / d - 1 < floor_div (n * PHASE_ONE) d := by
    rw [floor_div_eq hd0]
    have := Int.lt_ediv_add_one_mul_self (n * PHASE_ONE) hd0
    have h' : ((n * PHASE_ONE : ℤ) : ℝ) < (((n * PHASE_ONE) / d : ℤ) + 1) * d := by exact_mod_cast this
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hdr]
    linarith
  have c2 : (ceil_div (n * PHASE_ONE) d : ℝ) < ((n * PHASE_ONE : ℤ) : ℝ) / d + 1 := by
    rw [ceil_div_eq hd0]
    have h0 := Int.lt_ediv_add_one_mul_self (-(n * PHASE_ONE)) hd0
    have h' : -((n * PHASE_ONE : ℤ) : ℝ) < ((((-(n * PHASE_ONE)) / d : ℤ) : ℝ) + 1) * d := by
      exact_mod_cast h0
    have key : -((((-(n * PHASE_ONE)) / d : ℤ) : ℝ)) * d < ((n * PHASE_ONE : ℤ) : ℝ) + d := by
      linarith
    have : -((((-(n * PHASE_ONE)) / d : ℤ) : ℝ)) < (((n * PHASE_ONE : ℤ) : ℝ) + d) / d := by
      rw [lt_div_iff₀ hdr]
      exact key
    rw [add_div, div_self hdr.ne'] at this
    push_cast at this ⊢
    exact this
  have na : |(n : ℝ)| = ((|n| : ℤ) : ℝ) := by push_cast; rfl
  rw [na] at qa
  constructor
  · have : |(floor_div (n * PHASE_ONE) d : ℝ)| ≤ ((|n| : ℤ) : ℝ) + 1 := by
      rw [abs_le]; constructor <;> linarith [qa.1, qa.2]
    exact_mod_cast (by simpa using this : ((|floor_div (n * PHASE_ONE) d| : ℤ) : ℝ) ≤ ((|n| + 1 : ℤ) : ℝ))
  · have : |(ceil_div (n * PHASE_ONE) d : ℝ)| ≤ ((|n| : ℤ) : ℝ) + 1 := by
      rw [abs_le]; constructor <;> linarith [qa.1, qa.2]
    exact_mod_cast (by simpa using this : ((|ceil_div (n * PHASE_ONE) d| : ℤ) : ℝ) ≤ ((|n| + 1 : ℤ) : ℝ))

theorem directed_small {n : ℤ} (h : |n| < 2 ^ 49) (upper : Bool) : |directed n upper| ≤ 2 ^ 49 := by
  have hd : 2 ^ 48 ≤ (if decide (n ≥ 0) = upper then ROOT_LO else ROOT_LO + 1) := by
    split_ifs <;> (unfold ROOT_LO; norm_num)
  have b := div_q48_abs_le (n := n) hd
  cases upper
  · exact b.1.trans (by omega)
  · exact b.2.trans (by omega)

theorem normalized_abs_le {x : Interval} (h1 : |x.1| < 2 ^ 49) (h2 : |x.2| < 2 ^ 49) :
    |(normalized x).1| ≤ 2 ^ 50 ∧ |(normalized x).2| ≤ 2 ^ 50 := by
  have a := abs_le.mp (directed_small h1 false)
  have c := abs_le.mp (directed_small h2 true)
  simp only [normalized, larger_eq_max, smaller_eq_min, PHASE_ONE]
  constructor <;> rw [abs_le] <;> constructor
  · exact le_max_of_le_left (by linarith)
  · exact max_le (by linarith) (by norm_num)
  · exact le_min (by linarith) (by norm_num)
  · exact min_le_of_left_le (by linarith)

/-- Every site of `sinc m s` fits for `m ≤ 16`, `1 ≤ s ≤ 2^64` and a bounded evaluator. -/
structure SincFits (evaluate : Evaluator) (m s : ℕ) : Prop where
  bracket : ArgumentFits ((m * s : ℕ) : ℤ)
  taylor : (argument ((m * s : ℕ) : ℤ) SINC_BITS).2 ≤ TAYLOR_LIMIT →
    PolynomialFits (argument ((m * s : ℕ) : ℤ) SINC_BITS).1 ∧
      PolynomialFits (argument ((m * s : ℕ) : ℤ) SINC_BITS).2
  divided : QuotientFits evaluate (m * s)

theorem sinc_fits {evaluate : Evaluator} (hev : EvaluatorSound evaluate) {m s : ℕ} (hm : m ≤ 16)
    (hs : s ≤ 2 ^ 64) : SincFits evaluate m s := by
  have hp : ((m * s : ℕ) : ℤ) ≤ 2 ^ 68 := by
    have : m * s ≤ 16 * 2 ^ 64 := Nat.mul_le_mul hm hs
    have : ((m * s : ℕ) : ℤ) ≤ ((16 * 2 ^ 64 : ℕ) : ℤ) := by exact_mod_cast this
    norm_num at this ⊢
    omega
  have h0 : (0 : ℤ) ≤ ((m * s : ℕ) : ℤ) := Int.natCast_nonneg _
  refine ⟨argument_fits h0 hp, fun hb => ?_, ?_⟩
  · have a0 := argument_nonneg h0 SINC_BITS
    have a1 : (argument ((m * s : ℕ) : ℤ) SINC_BITS).1 ≤ (argument ((m * s : ℕ) : ℤ) SINC_BITS).2 := by
      have w := argument_words h0 (bits := SINC_BITS) (by simp [SINC_BITS])
      have := w.1.trans w.2
      rw [div_le_div_iff_of_pos_right (by positivity)] at this
      exact_mod_cast this
    unfold TAYLOR_LIMIT at hb
    exact ⟨polynomial_fits a0 (by omega), polynomial_fits (by omega) hb⟩
  · obtain ⟨_, _, b1, b2⟩ := hev.bounded (1, 0) (((m * s) >>> 1) % TURN, 0)
    have l := normalized_abs_le (x := (evaluate (1, 0) (((m * s) >>> 1) % TURN, 0)).2) b1 b2
    refine ⟨fits_of_abs_le (k := 126) ?_ (by norm_num), fits_of_abs_le (k := 126) ?_ (by norm_num),
      directed_fits (b1.trans (by norm_num)), directed_fits (b2.trans (by norm_num))⟩
    · rw [abs_mul, SINC_ONE, abs_of_pos (by norm_num : (0 : ℤ) < 2 ^ 62)]
      calc _ ≤ (2 : ℤ) ^ 50 * 2 ^ 62 := mul_le_mul_of_nonneg_right l.1 (by norm_num)
        _ ≤ 2 ^ 126 := by norm_num
    · rw [abs_mul, SINC_ONE, abs_of_pos (by norm_num : (0 : ℤ) < 2 ^ 62)]
      calc _ ≤ (2 : ℤ) ^ 50 * 2 ^ 62 := mul_le_mul_of_nonneg_right l.2 (by norm_num)
        _ ≤ 2 ^ 126 := by norm_num

/-- Every `sinc` word is in `[-2^62, 2^62]`: constants or a clamp. -/
theorem sinc_abs_le (evaluate : Evaluator) (m s : ℕ) :
    |(sinc evaluate m s).1| ≤ 2 ^ 62 ∧ |(sinc evaluate m s).2| ≤ 2 ^ 62 := by
  have one : (0 : ℤ) ≤ SINC_ONE := by unfold SINC_ONE; norm_num
  unfold sinc
  simp only
  split_ifs
  · simp [SINC_ONE]
  · simp
  · unfold taylor
    have := clamp_abs_le ((polynomial (argument ((m * s : ℕ) : ℤ) SINC_BITS).2).1 - 1,
      (polynomial (argument ((m * s : ℕ) : ℤ) SINC_BITS).1).2 + 1) one
    simpa [SINC_ONE] using this
  · unfold quotient
    exact (by simpa [SINC_ONE] using clamp_abs_le _ one)

/-- The `window` product of two Q62 factors stays below `2^124`. -/
theorem window_fits (evaluate : Evaluator) (mode : ℤ × ℤ) (span : ℕ × ℕ) :
    ProductFits (sinc evaluate (magnitude mode.1) span.1)
      (sinc evaluate (magnitude mode.2) span.2) := by
  obtain ⟨a1, a2⟩ := sinc_abs_le evaluate (magnitude mode.1) span.1
  obtain ⟨b1, b2⟩ := sinc_abs_le evaluate (magnitude mode.2) span.2
  exact product_fits (m := 62) (n := 62) (by norm_num) a1 a2 b1 b2

end Navier.FreeSurfaceResponse.ExposureMoments

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.abs_mul_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.abs_mul_le_pow

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.fits_of_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.fits_of_abs_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.product_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.product_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.product_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.product_abs_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.shift_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.shift_abs_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.clamp_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.clamp_abs_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.argument_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.argument_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.argument_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.argument_abs_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.polynomial_step_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.polynomial_step_range

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.polynomial_range_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.polynomial_range_loop

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.polynomial_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.polynomial_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.directed_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.directed_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.normalized_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.normalized_bounds

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.floor_div_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.floor_div_abs_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.ceil_div_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.ceil_div_abs_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.directed_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.directed_abs_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.div_q48_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.div_q48_abs_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.directed_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.directed_small

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.normalized_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.normalized_abs_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.sinc_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.sinc_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.sinc_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.sinc_abs_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.window_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.window_fits
