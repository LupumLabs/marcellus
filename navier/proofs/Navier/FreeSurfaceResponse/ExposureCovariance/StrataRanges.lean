import Navier.FreeSurfaceResponse.ExposureCovariance.Ranges

/-! The zero-variance strata stay inside `i128`. The pinned hull multiplies words by an endpoint
of `E s` (`< 2^124`). The retained-constant test builds ratios with `0 ≤ num < 2^124` and
`0 < den < 2^62`: words over `1`, and bounds `top / k1`, `-top / -k1`, `bottom / k2`,
`-bottom / -k2` on the branches that compare them. `at_most` then multiplies a remainder below
`2^62` by a denominator below `2^62`; `square_at_most` keeps `(k - root^2) den` and
`2 root rem` below `2^125`, and forms `gap den` only when `0 ≤ gap < rem`. -/

namespace Navier.FreeSurfaceResponse.ExposureCovariance

set_option autoImplicit false

/-- A ratio the strata compare: `0 ≤ num < 2^124`, `0 < den < 2^62`. -/
def RatioFits (x : Ratio) : Prop := 0 ≤ x.num ∧ x.num < 2 ^ 124 ∧ 0 < x.den ∧ x.den < 2 ^ 62

theorem ratio_parts_fit {x : Ratio} (hx : RatioFits x) :
    0 ≤ Int.tdiv x.num x.den ∧ Int.tdiv x.num x.den < 2 ^ 124 ∧ 0 ≤ Int.tmod x.num x.den ∧
      Int.tmod x.num x.den < x.den := by
  obtain ⟨e, r0, r1, q0⟩ := ratio_split ⟨hx.1, hx.2.2.1⟩
  refine ⟨q0, ?_, r0, r1⟩
  have : Int.tdiv x.num x.den ≤ Int.tdiv x.num x.den * x.den :=
    le_mul_of_one_le_right q0 (by have := hx.2.2.1; omega)
  linarith [hx.2.1]

/-- The sites of `at_most`: both quotients, both remainders and both crosswise products. -/
theorem at_most_fits {x y : Ratio} (hx : RatioFits x) (hy : RatioFits y) :
    Fits (Int.tdiv x.num x.den) ∧ Fits (Int.tdiv y.num y.den) ∧
      Fits (Int.tmod x.num x.den) ∧ Fits (Int.tmod y.num y.den) ∧
      Fits (Int.tmod x.num x.den * y.den) ∧ Fits (Int.tmod y.num y.den * x.den) := by
  obtain ⟨a0, a1, a2, a3⟩ := ratio_parts_fit hx
  obtain ⟨b0, b1, b2, b3⟩ := ratio_parts_fit hy
  obtain ⟨-, -, xd0, xd1⟩ := hx
  obtain ⟨-, -, yd0, yd1⟩ := hy
  have p1 : Int.tmod x.num x.den * y.den < 2 ^ 62 * 2 ^ 62 :=
    mul_lt_mul'' (a3.trans xd1) yd1 a2 yd0.le
  have p2 : Int.tmod y.num y.den * x.den < 2 ^ 62 * 2 ^ 62 :=
    mul_lt_mul'' (b3.trans yd1) xd1 b2 xd0.le
  have n1 := mul_nonneg a2 yd0.le
  have n2 := mul_nonneg b2 xd0.le
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num at * <;> linarith

/-- The sites of `square_at_most` for `0 ≤ k < 2^124`. -/
theorem square_at_most_fits {x : Ratio} {k : ℤ} (hx : RatioFits x) (hk0 : 0 ≤ k)
    (hk1 : k < 2 ^ 124) :
    Fits (floor_sqrt k * floor_sqrt k) ∧
      Fits ((k - floor_sqrt k * floor_sqrt k) * x.den) ∧
      Fits (2 * floor_sqrt k * Int.tmod x.num x.den) ∧
      Fits ((k - floor_sqrt k * floor_sqrt k) * x.den - 2 * floor_sqrt k * Int.tmod x.num x.den) ∧
      Fits (Int.tmod x.num x.den * Int.tmod x.num x.den) ∧
      (0 ≤ (k - floor_sqrt k * floor_sqrt k) * x.den - 2 * floor_sqrt k * Int.tmod x.num x.den →
        (k - floor_sqrt k * floor_sqrt k) * x.den - 2 * floor_sqrt k * Int.tmod x.num x.den <
          Int.tmod x.num x.den →
        Fits (((k - floor_sqrt k * floor_sqrt k) * x.den -
          2 * floor_sqrt k * Int.tmod x.num x.den) * x.den)) := by
  obtain ⟨-, -, r0, r1⟩ := ratio_parts_fit hx
  obtain ⟨-, -, d0, d1⟩ := hx
  obtain ⟨s0, -, s2, s3⟩ := floor_sqrt_spec hk0 (hk1.trans (by norm_num))
  set root := floor_sqrt k
  set r := Int.tmod x.num x.den
  have hroot : root < 2 ^ 62 := by
    by_contra hc
    push Not at hc
    have : (2 : ℤ) ^ 62 * 2 ^ 62 ≤ root * root := mul_le_mul hc hc (by positivity) (by omega)
    norm_num at this
    linarith
  have he0 : 0 ≤ k - root * root := by linarith
  have he1 : k - root * root ≤ 2 * root := by nlinarith
  have hA0 : 0 ≤ (k - root * root) * x.den := mul_nonneg he0 d0.le
  have hA1 : (k - root * root) * x.den ≤ 2 * root * x.den := mul_le_mul_of_nonneg_right he1 d0.le
  have hA2 : 2 * root * x.den < 2 ^ 63 * 2 ^ 62 :=
    mul_lt_mul'' (by linarith) d1 (by linarith) d0.le
  have hB0 : 0 ≤ 2 * root * r := mul_nonneg (by linarith) r0
  have hB1 : 2 * root * r < 2 ^ 63 * 2 ^ 62 :=
    mul_lt_mul'' (by linarith) (r1.trans d1) (by linarith) r0
  have hC1 : r * r < 2 ^ 62 * 2 ^ 62 := mul_lt_mul'' (r1.trans d1) (r1.trans d1) r0 r0
  have hC0 : 0 ≤ r * r := mul_nonneg r0 r0
  have hR0 : 0 ≤ root * root := mul_nonneg s0 s0
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by norm_num at hA2; linarith⟩,
    ⟨by linarith, by norm_num at hB1; linarith⟩,
    ⟨by norm_num at hB1; linarith, by norm_num at hA2; linarith⟩,
    ⟨by linarith, by norm_num at hC1; linarith⟩, fun g0 g1 => ?_⟩
  have hG1 : ((k - root * root) * x.den - 2 * root * r) * x.den < 2 ^ 62 * 2 ^ 62 :=
    mul_lt_mul'' (g1.trans (r1.trans d1)) d1 g0 d0.le
  have hG0 := mul_nonneg g0 d0.le
  exact ⟨by linarith, by norm_num at hG1; linarith⟩

/-- Both bounds of a `(feasible, lower, upper)` state fit. -/
def StateFits (state : Bool × Ratio × Ratio) : Prop := RatioFits state.2.1 ∧ RatioFits state.2.2

/-- The bound a cut compares, on the branch that compares it. -/
theorem bound_fits {n d : ℤ} (hn0 : 0 ≤ n) (hn1 : n < 2 ^ 124) (hd0 : 0 < d) (hd1 : d < 2 ^ 62) :
    RatioFits ⟨n, d⟩ := ⟨hn0, hn1, hd0, hd1⟩

theorem cut_top_fits {k1 top : ℤ} {s : Bool × Ratio × Ratio} (hs : StateFits s)
    (hk : |k1| < 2 ^ 62) (ht : |top| < 2 ^ 124) : StateFits (cut_top k1 top s) := by
  obtain ⟨hL, hU⟩ := hs
  rw [abs_lt] at hk ht
  unfold cut_top StateFits
  split_ifs with h1 h2 h3
  · refine ⟨hL, ?_⟩
    simp only
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact bound_fits h.1 ht.2 h1 hk.2
    · exact hU
  · exact ⟨hL, hU⟩
  · refine ⟨?_, hU⟩
    simp only
    split_ifs
    · exact bound_fits (by omega) (by omega) (by omega) (by omega)
    · exact hL
  · exact ⟨hL, hU⟩

theorem cut_bottom_fits {k2 bot : ℤ} {s : Bool × Ratio × Ratio} (hs : StateFits s)
    (hk : |k2| < 2 ^ 62) (hb : |bot| < 2 ^ 124) : StateFits (cut_bottom k2 bot s) := by
  obtain ⟨hL, hU⟩ := hs
  rw [abs_lt] at hk hb
  unfold cut_bottom StateFits
  split_ifs with h1 h2 h3
  · refine ⟨?_, hU⟩
    simp only
    split_ifs
    · exact bound_fits (by omega) hb.2 h1 hk.2
    · exact hL
  · exact ⟨hL, hU⟩
  · exact ⟨hL, hU⟩
  · refine ⟨hL, ?_⟩
    simp only
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact bound_fits (by omega) (by omega) (by omega) (by omega)
    · exact hU

/-- The candidates `cut_top` hands to `at_most`, on the branches that call it. A candidate fits
whether or not the cut stores it. -/
theorem cut_top_compared_fit {k1 top : ℤ} (hk : |k1| < 2 ^ 62) (ht : |top| < 2 ^ 124) :
    (0 < k1 → 0 ≤ top → RatioFits ⟨top, k1⟩) ∧ (k1 < 0 → top < 0 → RatioFits ⟨-top, -k1⟩) := by
  rw [abs_lt] at hk ht
  exact ⟨fun h1 h2 => bound_fits h2 ht.2 h1 hk.2,
    fun h1 h2 => bound_fits (by omega) (by omega) (by omega) (by omega)⟩

/-- The candidates `cut_bottom` hands to `at_most`, on the branches that call it. -/
theorem cut_bottom_compared_fit {k2 bot : ℤ} (hk : |k2| < 2 ^ 62) (hb : |bot| < 2 ^ 124) :
    (0 < k2 → 0 < bot → RatioFits ⟨bot, k2⟩) ∧ (k2 < 0 → bot ≤ 0 → RatioFits ⟨-bot, -k2⟩) := by
  rw [abs_lt] at hk hb
  exact ⟨fun h1 h2 => bound_fits h2.le hb.2 h1 hk.2,
    fun h1 h2 => bound_fits (by omega) (by omega) (by omega) (by omega)⟩

/-- A compared candidate need not be stored: `3/1` is tested against the upper bound `2/1` and
dropped. A range theorem over stored bounds alone would leave that comparison uncovered. -/
theorem cut_top_discards_a_compared_candidate :
    cut_top 1 3 (true, word 0, word 2) = (true, word 0, word 2) := by decide

/-- `half_admits` on words: both operands of each of its four guarded `at_most` calls fit,
whether the candidate is stored or dropped, and so do the final bounds that the last `at_most`
and `square_at_most` read. `at_most_fits` then covers every comparison. -/
theorem half_admits_fits {lo hi k1 k2 bot top : ℤ} (hlo0 : 0 ≤ lo) (hlo1 : lo < 2 ^ 62)
    (hhi0 : 0 ≤ hi) (hhi1 : hi < 2 ^ 62) (hk1 : |k1| < 2 ^ 62) (hk2 : |k2| < 2 ^ 62)
    (hb : |bot| < 2 ^ 124) (ht : |top| < 2 ^ 124) :
    (0 < k1 → 0 ≤ top → RatioFits ⟨top, k1⟩ ∧ RatioFits (word hi)) ∧
      (k1 < 0 → top < 0 → RatioFits (word lo) ∧ RatioFits ⟨-top, -k1⟩) ∧
      (0 < k2 → 0 < bot →
        RatioFits (cut_top k1 top (Decidable.decide (lo ≤ hi), word lo, word hi)).2.1 ∧
          RatioFits ⟨bot, k2⟩) ∧
      (k2 < 0 → bot ≤ 0 →
        RatioFits ⟨-bot, -k2⟩ ∧
          RatioFits (cut_top k1 top (Decidable.decide (lo ≤ hi), word lo, word hi)).2.2) ∧
      StateFits (cut_bottom k2 bot (cut_top k1 top (Decidable.decide (lo ≤ hi), word lo, word hi))) := by
  have hw (z : ℤ) (h0 : 0 ≤ z) (h1 : z < 2 ^ 62) : RatioFits (word z) :=
    ⟨h0, show z < 2 ^ 124 by linarith, one_pos, show (1 : ℤ) < 2 ^ 62 by norm_num⟩
  have h1 := cut_top_fits (k1 := k1) (top := top)
    (s := (Decidable.decide (lo ≤ hi), word lo, word hi)) ⟨hw lo hlo0 hlo1, hw hi hhi0 hhi1⟩ hk1 ht
  obtain ⟨t1, t2⟩ := cut_top_compared_fit hk1 ht
  obtain ⟨b1, b2⟩ := cut_bottom_compared_fit hk2 hb
  exact ⟨fun a b => ⟨t1 a b, hw hi hhi0 hhi1⟩, fun a b => ⟨hw lo hlo0 hlo1, t2 a b⟩,
    fun a b => ⟨h1.1, b1 a b⟩, fun a b => ⟨b2 a b, h1.2⟩, cut_bottom_fits h1 hk2 hb⟩

/-- The constant test's words: targets and limit below `2^124`, both halves' intervals in
`[0, 2^62)` on the branch that evaluates them, slopes below `2^62`. -/
theorem constant_retained_fits {w : MomentEvidence} (hw : MomentAdmitted w) :
    |w.cross.1 * 2 ^ w.fractional_bits| < 2 ^ 124 ∧ |w.cross.2 * 2 ^ w.fractional_bits| < 2 ^ 124 ∧
      |w.omitted_square.2 * 2 ^ w.fractional_bits| < 2 ^ 124 ∧
      |w.retained_mean.1| < 2 ^ 62 ∧ |w.retained_mean.2| < 2 ^ 62 ∧
      |-w.retained_mean.1| < 2 ^ 62 ∧ |-w.retained_mean.2| < 2 ^ 62 ∧
      0 ≤ larger w.omitted_mean.1 0 ∧ larger w.omitted_mean.1 0 < 2 ^ 62 ∧
      0 ≤ larger (-w.omitted_mean.2) 0 ∧ larger (-w.omitted_mean.2) 0 < 2 ^ 62 ∧
      (0 ≤ w.omitted_mean.2 → w.omitted_mean.2 < 2 ^ 62) ∧
      (w.omitted_mean.1 ≤ 0 → 0 ≤ -w.omitted_mean.1 ∧ -w.omitted_mean.1 < 2 ^ 62) := by
  have hf := moment_stage_fits hw
  have hs := hf.scaled
  rw [scale_eq] at hs
  obtain ⟨r1, r2⟩ := word_abs hw.retained_mean
  obtain ⟨s1, s2⟩ := word_abs hw.omitted_mean
  rw [abs_lt] at s1 s2
  refine ⟨hs _ (by simp), hs _ (by simp), hs _ (by simp), r1, r2, by rwa [abs_neg],
    by rwa [abs_neg], ?_, ?_, ?_, ?_, fun _ => s2.2, fun h => ⟨by omega, by omega⟩⟩ <;>
    rw [larger_eq_max]
  · exact le_max_right _ _
  · exact max_lt s1.2 (by norm_num)
  · exact le_max_right _ _
  · exact max_lt (by omega) (by norm_num)

/-- The constant test runs only where `t_hi > 0`. Its limit is then positive, which
`square_at_most_fits` requires of `k`. -/
theorem constant_limit_pos {w : MomentEvidence}
    (h : 0 < w.omitted_square.2 * 2 ^ w.fractional_bits - (square w.omitted_mean).1) :
    0 < w.omitted_square.2 * 2 ^ w.fractional_bits := by
  have h0 : 0 ≤ (square w.omitted_mean).1 := by
    unfold square
    simp only
    split_ifs
    · exact mul_self_nonneg _
    · exact mul_self_nonneg _
    · exact le_refl _
  linarith

/-- The pinned hull: products of the `E r` words with an endpoint of `E s` or `0`. -/
theorem pinned_fits {w : MomentEvidence} (hw : MomentAdmitted w) :
    |w.retained_mean.1 * nearest_zero w.omitted_mean| < 2 ^ 124 ∧
      |w.retained_mean.2 * nearest_zero w.omitted_mean| < 2 ^ 124 ∧
      |(pinned w).1| < 2 ^ 124 ∧ |(pinned w).2| < 2 ^ 124 := by
  obtain ⟨r1, r2⟩ := word_abs hw.retained_mean
  obtain ⟨s1, s2⟩ := word_abs hw.omitted_mean
  have hz : |nearest_zero w.omitted_mean| < 2 ^ 62 := by
    unfold nearest_zero; split_ifs
    · exact s1
    · exact s2
    · norm_num
  have a := mul_abs_lt (m := 62) (n := 62) r1 hz
  have b := mul_abs_lt (m := 62) (n := 62) r2 hz
  norm_num at a b
  refine ⟨by norm_num; exact a, by norm_num; exact b, ?_, ?_⟩ <;>
    simp only [pinned, product, smaller_eq_min, larger_eq_max, min_self, max_self]
  · exact abs_min_lt (by norm_num; exact a) (by norm_num; exact b)
  · exact abs_max_lt (by norm_num; exact a) (by norm_num; exact b)

end Navier.FreeSurfaceResponse.ExposureCovariance

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.ratio_parts_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.ratio_parts_fit

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.at_most_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.at_most_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.square_at_most_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.square_at_most_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.bound_fits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.bound_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.cut_top_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.cut_top_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.cut_bottom_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.cut_bottom_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.cut_top_compared_fit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.cut_top_compared_fit

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.cut_bottom_compared_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.cut_bottom_compared_fit

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.cut_top_discards_a_compared_candidate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.cut_top_discards_a_compared_candidate

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.half_admits_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.half_admits_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.constant_retained_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.constant_retained_fits

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.constant_limit_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.constant_limit_pos

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.pinned_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.pinned_fits
