import Navier.FreeSurfaceResponse.ExposureCovariance.Stage
import Navier.FreeSurfaceResponse.ExposureCovariance.Ratio

/-! Stage soundness. The outward `(m, t)` box contains the scaled centered moments of every
enclosed admissible source; on `t_high = 0` an enclosed source has `E s = b_near`, `t = 0` and
`m = 0`; on `v_hi = 0` it has `m = 0`, and the retained-constant test is exact. Every refusal of
the stage admits no enclosed source. -/

namespace Navier.FreeSurfaceResponse.ExposureCovariance

open Navier.Semantics.FreeSurfaceExposureCovariance (Admissible)

set_option autoImplicit false

noncomputable section

/-- `t_high` of moment evidence, over `2^(2q)`. -/
def omittedHigh (w : MomentEvidence) : ℤ :=
  w.omitted_square.2 * 2 ^ w.fractional_bits - (square w.omitted_mean).1

/-- Hull of `E r` times the pinned `E s`, over `2^(2q)`. -/
def pinned (w : MomentEvidence) : ℤ × ℤ :=
  product w.retained_mean (nearest_zero w.omitted_mean, nearest_zero w.omitted_mean)

theorem square_fst_eq {b : ℤ × ℤ} (hb : b.1 ≤ b.2) :
    (square b).1 = nearest_zero b * nearest_zero b := by
  unfold square nearest_zero
  simp only
  split_ifs with p1 p2 p3 p4 p5 p6 <;> first | rfl | omega | skip
  · have h0 : b.1 = 0 := by omega
    simp [h0]
  · have h0 : b.2 = 0 := by omega
    simp [h0]

theorem nearest_zero_mem {b : ℤ × ℤ} (hb : b.1 ≤ b.2) :
    b.1 ≤ nearest_zero b ∧ nearest_zero b ≤ b.2 := by
  unfold nearest_zero
  split_ifs <;> omega

/-- A point of `b` whose square is at most the nearest endpoint's is that endpoint. -/
theorem eq_nearest_zero {b : ℤ × ℤ} {y : ℝ} (h1 : (b.1 : ℝ) ≤ y) (h2 : y ≤ b.2)
    (hy : y ^ 2 ≤ (nearest_zero b : ℝ) ^ 2) : y = nearest_zero b := by
  unfold nearest_zero at hy ⊢
  split_ifs at hy ⊢ with p1 p2
  · have : (0 : ℝ) < b.1 := by exact_mod_cast p1
    exact le_antisymm (by nlinarith) h1
  · have : (b.2 : ℝ) < 0 := by exact_mod_cast p2
    exact le_antisymm h2 (by nlinarith)
  · push_cast at hy ⊢
    exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm (by simpa using hy) (sq_nonneg y))

theorem cross_zero_of_omitted {v t m : ℝ} (h : Admissible v t m) (ht : t = 0) : m = 0 := by
  have := h.cauchySchwarz
  rw [ht, mul_zero] at this
  exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm this (sq_nonneg m))

theorem cross_zero_of_retained {v t m : ℝ} (h : Admissible v t m) (hv : v ≤ 0) : m = 0 := by
  have := h.cauchySchwarz
  rw [le_antisymm hv h.retained, zero_mul] at this
  exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm this (sq_nonneg m))

/-- On `t_high = 0` an enclosed source has `E s = b_near` and `t = 0`. -/
theorem omitted_pinned {w : MomentEvidence} {es ess : ℝ}
    (hs : InWords w.fractional_bits w.omitted_mean es)
    (hss : InWords w.fractional_bits w.omitted_square ess) (ht : 0 ≤ ess - es ^ 2)
    (h0 : omittedHigh w = 0) :
    es * 2 ^ w.fractional_bits = nearest_zero w.omitted_mean ∧ ess - es ^ 2 = 0 := by
  have hD : (0 : ℝ) < 2 ^ w.fractional_bits := by positivity
  obtain ⟨b1, b2⟩ := inWords_scaled hs
  obtain ⟨_, d2⟩ := inWords_scaled hss
  have hb : w.omitted_mean.1 ≤ w.omitted_mean.2 := by exact_mod_cast b1.trans b2
  have hsq : (w.omitted_square.2 : ℝ) * 2 ^ w.fractional_bits =
      (nearest_zero w.omitted_mean : ℝ) ^ 2 := by
    unfold omittedHigh at h0
    rw [square_fst_eq hb] at h0
    have hz : w.omitted_square.2 * 2 ^ w.fractional_bits =
        nearest_zero w.omitted_mean * nearest_zero w.omitted_mean := by linarith
    have := congrArg (fun z : ℤ => (z : ℝ)) hz
    push_cast at this
    rw [this]; ring
  have d2' := mul_le_mul_of_nonneg_right d2 hD.le
  have hD2 : (0 : ℝ) < 2 ^ w.fractional_bits * 2 ^ w.fractional_bits := by positivity
  have hy : (es * 2 ^ w.fractional_bits) ^ 2 ≤ (nearest_zero w.omitted_mean : ℝ) ^ 2 := by
    rw [← hsq]
    have := mul_nonneg ht hD2.le
    linarith
  have he := eq_nearest_zero b1 b2 hy
  refine ⟨he, le_antisymm ?_ ht⟩
  have key : ess * 2 ^ w.fractional_bits * 2 ^ w.fractional_bits ≤
      (es * 2 ^ w.fractional_bits) ^ 2 := by
    rw [he, ← hsq]; exact d2'
  by_contra hc
  push Not at hc
  have := mul_pos hc hD2
  linarith

/-- `b ≥ 0` meets `[bottom, top]` under some slope in `[k1, k2]` iff the end slopes straddle. -/
theorem slope_exists {k1 k2 bot top b : ℝ} (hb : 0 ≤ b) (hk : k1 ≤ k2) (ht : bot ≤ top) :
    (∃ a, k1 ≤ a ∧ a ≤ k2 ∧ bot ≤ a * b ∧ a * b ≤ top) ↔ k1 * b ≤ top ∧ bot ≤ k2 * b := by
  constructor
  · rintro ⟨a, h1, h2, h3, h4⟩
    exact ⟨(mul_le_mul_of_nonneg_right h1 hb).trans h4, h3.trans (mul_le_mul_of_nonneg_right h2 hb)⟩
  · rintro ⟨h1, h2⟩
    rcases hb.lt_or_eq with hb | hb
    · refine ⟨max k1 (bot / b), le_max_left _ _, max_le hk ((div_le_iff₀ hb).mpr h2), ?_, ?_⟩
      · rw [max_mul_of_nonneg _ _ hb.le, div_mul_cancel₀ _ hb.ne']
        exact le_max_right _ _
      · rw [max_mul_of_nonneg _ _ hb.le, div_mul_cancel₀ _ hb.ne']
        exact max_le h1 ht
    · subst hb
      refine ⟨k1, le_rfl, hk, ?_, ?_⟩ <;> simp_all

/-- The retained-constant test is exact: some `E r`, `E s` in the words have
`E[r s] = E r E s` inside the cross words and `(E s)^2 ≤ E[s^2]_hi`, all over `2^(2q)`. -/
theorem constant_retained_admits_iff {w : MomentEvidence} {scale : ℤ} (hs : 0 ≤ scale)
    (ha : w.retained_mean.1 ≤ w.retained_mean.2) (hc : w.cross.1 ≤ w.cross.2)
    (hl0 : 0 ≤ w.omitted_square.2 * scale) (hl1 : w.omitted_square.2 * scale < 2 ^ 126) :
    constant_retained_admits w scale = true ↔
      ∃ a b : ℝ, (w.retained_mean.1 : ℝ) ≤ a ∧ a ≤ w.retained_mean.2 ∧
        (w.omitted_mean.1 : ℝ) ≤ b ∧ b ≤ w.omitted_mean.2 ∧
        (w.cross.1 : ℝ) * scale ≤ a * b ∧ a * b ≤ (w.cross.2 : ℝ) * scale ∧
        b ^ 2 ≤ (w.omitted_square.2 : ℝ) * scale := by
  have hct : (w.cross.1 : ℝ) * scale ≤ (w.cross.2 : ℝ) * scale := by
    have : w.cross.1 * scale ≤ w.cross.2 * scale := mul_le_mul_of_nonneg_right hc hs
    exact_mod_cast this
  have ha' : (w.retained_mean.1 : ℝ) ≤ w.retained_mean.2 := by exact_mod_cast ha
  have hna : (-w.retained_mean.2 : ℝ) ≤ -w.retained_mean.1 := by linarith
  have hz (x : ℤ) : 0 ≤ larger x 0 := by rw [larger_eq_max]; exact le_max_right _ _
  unfold constant_retained_admits
  simp only [widen, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨hb2, hp⟩ | ⟨hb1, hn⟩)
    · obtain ⟨y, h1, h2, h3, h4, h5⟩ :=
        (half_admits_iff (lo := larger w.omitted_mean.1 0) (hz _) hb2 hl0 hl1).mp hp
      rw [larger_eq_max] at h1
      push_cast at h1 h3 h4 h5
      have hy0 : (0 : ℝ) ≤ y := le_of_max_le_right h1
      obtain ⟨a, a1, a2, a3, a4⟩ := (slope_exists hy0 ha' hct).mpr ⟨h3, h4⟩
      exact ⟨a, y, a1, a2, le_of_max_le_left h1, h2, a3, a4, h5⟩
    · obtain ⟨y, h1, h2, h3, h4, h5⟩ :=
        (half_admits_iff (lo := larger (-w.omitted_mean.2) 0) (hi := -w.omitted_mean.1) (hz _)
          (by omega) hl0 hl1).mp hn
      rw [larger_eq_max] at h1
      push_cast at h1 h2 h3 h4 h5
      have hy0 : (0 : ℝ) ≤ y := le_of_max_le_right h1
      obtain ⟨a, a1, a2, a3, a4⟩ := (slope_exists hy0 hna hct).mpr ⟨h3, h4⟩
      refine ⟨-a, -y, by linarith, by linarith, by linarith, by linarith [le_of_max_le_left h1],
        by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨a, y, a1, a2, b1, b2, c1, c2, h5⟩
    rcases le_total 0 y with hy | hy
    · left
      have hb2 : 0 ≤ w.omitted_mean.2 := by exact_mod_cast hy.trans b2
      refine ⟨hb2, (half_admits_iff (lo := larger w.omitted_mean.1 0) (hz _) hb2 hl0
        hl1).mpr ⟨y, ?_, b2, ?_⟩⟩
      · rw [larger_eq_max]; push_cast; exact max_le b1 hy
      · obtain ⟨h3, h4⟩ := (slope_exists hy ha' hct).mp ⟨a, a1, a2, c1, c2⟩
        push_cast
        exact ⟨h3, h4, h5⟩
    · right
      have hb1 : w.omitted_mean.1 ≤ 0 := by exact_mod_cast b1.trans hy
      refine ⟨hb1, (half_admits_iff (lo := larger (-w.omitted_mean.2) 0)
        (hi := -w.omitted_mean.1) (hz _) (by omega) hl0 hl1).mpr ⟨-y, ?_, by push_cast; linarith, ?_⟩⟩
      · rw [larger_eq_max]; push_cast; exact max_le (by linarith) (by linarith)
      · obtain ⟨h3, h4⟩ := (slope_exists (by linarith : (0 : ℝ) ≤ -y) hna hct).mp
          ⟨-a, by linarith, by linarith, by nlinarith, by nlinarith⟩
        push_cast
        exact ⟨h3, h4, by nlinarith⟩

/-- The outward stage-1 box, rounded to `2^q`. -/
theorem outward_sound {w : MomentEvidence} {er es ers ess : ℝ}
    (hr : InWords w.fractional_bits w.retained_mean er)
    (hs : InWords w.fractional_bits w.omitted_mean es) (hrs : InWords w.fractional_bits w.cross ers)
    (hss : InWords w.fractional_bits w.omitted_square ess) (ht : 0 ≤ ess - es ^ 2) :
    (floor_shift (w.cross.1 * 2 ^ w.fractional_bits - (product w.retained_mean w.omitted_mean).2)
        w.fractional_bits : ℝ) ≤ (ers - er * es) * 2 ^ w.fractional_bits ∧
      (ers - er * es) * 2 ^ w.fractional_bits ≤
        ceil_shift (w.cross.2 * 2 ^ w.fractional_bits - (product w.retained_mean w.omitted_mean).1)
          w.fractional_bits ∧
      (floor_shift (larger (w.omitted_square.1 * 2 ^ w.fractional_bits -
          (square w.omitted_mean).2) 0) w.fractional_bits : ℝ) ≤
        (ess - es ^ 2) * 2 ^ w.fractional_bits ∧
      (ess - es ^ 2) * 2 ^ w.fractional_bits ≤
        ceil_shift (w.omitted_square.2 * 2 ^ w.fractional_bits - (square w.omitted_mean).1)
          w.fractional_bits ∧
      0 ≤ floor_shift (larger (w.omitted_square.1 * 2 ^ w.fractional_bits -
          (square w.omitted_mean).2) 0) w.fractional_bits := by
  have hD : (0 : ℝ) < 2 ^ w.fractional_bits := by positivity
  obtain ⟨a1, a2⟩ := inWords_scaled hr
  obtain ⟨b1, b2⟩ := inWords_scaled hs
  obtain ⟨c1, c2⟩ := inWords_scaled hrs
  obtain ⟨d1, d2⟩ := inWords_scaled hss
  have P := product_mem w.retained_mean w.omitted_mean a1 a2 b1 b2
  have Q := square_mem w.omitted_mean b1 b2
  have c1' := mul_le_mul_of_nonneg_right c1 hD.le
  have c2' := mul_le_mul_of_nonneg_right c2 hD.le
  have d1' := mul_le_mul_of_nonneg_right d1 hD.le
  have d2' := mul_le_mul_of_nonneg_right d2 hD.le
  have tnn : 0 ≤ (ess - es ^ 2) * 2 ^ w.fractional_bits * 2 ^ w.fractional_bits :=
    mul_nonneg (mul_nonneg ht hD.le) hD.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (floor_shift_le_div _ _).trans ?_
    rw [div_le_iff₀ hD]
    push_cast
    nlinarith [P.2]
  · refine le_trans ?_ (div_le_ceil_shift _ _)
    rw [le_div_iff₀ hD]
    push_cast
    nlinarith [P.1]
  · refine (floor_shift_le_div _ _).trans ?_
    rw [div_le_iff₀ hD, larger_eq_max]
    push_cast
    exact max_le (by nlinarith [Q.2]) tnn
  · refine le_trans ?_ (div_le_ceil_shift _ _)
    rw [le_div_iff₀ hD]
    push_cast
    nlinarith [Q.1]
  · exact floor_shift_nonneg (by rw [larger_eq_max]; exact le_max_right _ _) _

/-- The `(m, t)` box contains the scaled centered moments of every enclosed admissible source.
On `t_high = 0` the box is `[0, 0]²`; on `v_hi = 0` the `m` box is `[0, 0]`. -/
theorem moment_stage_sound {w : MomentEvidence} {stage : Stage} (h : moment_stage w = .ok stage)
    {er es ers ess v : ℝ} (enc : w.Encloses er es ers ess v)
    (src : Admissible v (ess - es ^ 2) (ers - er * es)) :
    (stage.m.1 : ℝ) ≤ (ers - er * es) * 2 ^ w.fractional_bits ∧
      (ers - er * es) * 2 ^ w.fractional_bits ≤ stage.m.2 ∧
      (stage.t.1 : ℝ) ≤ (ess - es ^ 2) * 2 ^ w.fractional_bits ∧
      (ess - es ^ 2) * 2 ^ w.fractional_bits ≤ stage.t.2 ∧ 0 ≤ stage.t.1 := by
  obtain ⟨M1, M2, T1, T2, T0⟩ := outward_sound enc.retained_mean enc.omitted_mean enc.cross
    enc.omitted_square src.omitted
  unfold moment_stage at h
  simp only [widen, scale_eq] at h
  split_ifs at h with h0 h1 h2 h3 h4
  · simp only [Except.ok.injEq] at h
    subst h
    obtain ⟨-, ht⟩ := omitted_pinned enc.omitted_mean enc.omitted_square src.omitted h1
    have hm := cross_zero_of_omitted src ht
    simp [ht, hm]
  · simp only [Except.ok.injEq] at h
    subst h
    have hv : w.retained_variance_upper = some 0 := by simpa using h4
    have hv0 := enc.retained_variance 0 hv
    have hm := cross_zero_of_retained src (by simpa using hv0)
    simp only [hm, zero_mul, Int.cast_zero, le_refl, true_and]
    exact ⟨T1, T2, T0⟩
  · simp only [Except.ok.injEq] at h
    subst h
    exact ⟨M1, M2, T1, T2, T0⟩

theorem moment_stage_range {w : MomentEvidence} {stage : Stage} (h : moment_stage w = .ok stage)
    (hw : MomentAdmitted w) : 0 ≤ stage.t.1 ∧ stage.t.2 < LIMIT := by
  have hs0 := square_fst_nonneg w.omitted_mean
  have ht : ceil_shift (w.omitted_square.2 * 2 ^ w.fractional_bits - (square w.omitted_mean).1)
      w.fractional_bits ≤ w.omitted_square.2 := ceil_shift_le_of_le_mul _ (by linarith)
  have hL : (0 : ℤ) < LIMIT := by unfold LIMIT; positivity
  unfold moment_stage at h
  simp only [widen, scale_eq] at h
  split_ifs at h with h0 h1 h2 h3 h4 <;> simp only [Except.ok.injEq] at h <;> subst h
  · exact ⟨le_rfl, hL⟩
  · exact ⟨floor_shift_nonneg (by rw [larger_eq_max]; exact le_max_right _ _) _,
      lt_of_le_of_lt ht hw.omitted_square.2.1⟩
  · exact ⟨floor_shift_nonneg (by rw [larger_eq_max]; exact le_max_right _ _) _,
      lt_of_le_of_lt ht hw.omitted_square.2.1⟩

/-- The three refusals of the stage, as integer conditions. -/
theorem moment_stage_error_iff (w : MomentEvidence) :
    (∃ e, moment_stage w = .error e) ↔
      omittedHigh w < 0 ∨
        (omittedHigh w = 0 ∧ ((pinned w).2 < w.cross.1 * 2 ^ w.fractional_bits ∨
          w.cross.2 * 2 ^ w.fractional_bits < (pinned w).1)) ∨
        (0 < omittedHigh w ∧ w.retained_variance_upper = some 0 ∧
          constant_retained_admits w (2 ^ w.fractional_bits) = false) := by
  unfold moment_stage omittedHigh pinned
  simp only [widen, scale_eq]
  split_ifs with h0 h1 h2 h3
  · exact iff_of_true ⟨_, rfl⟩ (Or.inl h0)
  · exact iff_of_true ⟨_, rfl⟩ (Or.inr (Or.inl ⟨h1, h2⟩))
  · simp only [exists_false, false_iff]
    rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
    · exact h0 h
    · exact h2 h
    · omega
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h3
    exact iff_of_true ⟨_, rfl⟩ (Or.inr (Or.inr ⟨by omega, h3⟩))
  · simp only [exists_false, false_iff]
    rintro (h | ⟨h, -⟩ | ⟨-, hv, hc⟩)
    · exact h0 h
    · exact h1 h
    · exact h3 (by simp [hv, hc])

/-- The retained-constant limit `E[s^2]_hi 2^q` is below `2^124`. -/
theorem omitted_limit_lt {w : MomentEvidence} (hw : MomentAdmitted w) :
    w.omitted_square.2 * 2 ^ w.fractional_bits < 2 ^ 124 := by
  have hq : (2 : ℤ) ^ w.fractional_bits ≤ 2 ^ 62 := pow_le_pow_right₀ (by norm_num) hw.bits
  have h62 : w.omitted_square.2 < 2 ^ 62 := hw.omitted_square.2.1
  calc w.omitted_square.2 * 2 ^ w.fractional_bits < 2 ^ 62 * 2 ^ w.fractional_bits :=
        mul_lt_mul_of_pos_right h62 (by positivity)
    _ ≤ 2 ^ 62 * 2 ^ 62 := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 2 ^ 124 := by norm_num

/-- Every error of the stage is `Inconsistent`. -/
theorem moment_stage_error_cause {w : MomentEvidence} {e : ExposureRefusal}
    (h : moment_stage w = .error e) : ∃ c, e = .Inconsistent c := by
  unfold moment_stage at h
  simp only [widen, scale_eq] at h
  split_ifs at h <;> simp only [Except.error.injEq] at h <;> exact ⟨_, h.symm⟩

/-- Every refusal of the stage admits no enclosed source. -/
theorem moment_stage_refusal {w : MomentEvidence} {e : ExposureRefusal} (hw : MomentAdmitted w)
    (h : moment_stage w = .error e) {er es ers ess v : ℝ} (enc : w.Encloses er es ers ess v)
    (src : Admissible v (ess - es ^ 2) (ers - er * es)) : False := by
  have hD : (0 : ℝ) < 2 ^ w.fractional_bits := by positivity
  obtain ⟨a1, a2⟩ := inWords_scaled enc.retained_mean
  obtain ⟨b1, b2⟩ := inWords_scaled enc.omitted_mean
  obtain ⟨c1, c2⟩ := inWords_scaled enc.cross
  obtain ⟨_, d2⟩ := inWords_scaled enc.omitted_square
  have Q := square_mem w.omitted_mean b1 b2
  have c1' := mul_le_mul_of_nonneg_right c1 hD.le
  have c2' := mul_le_mul_of_nonneg_right c2 hD.le
  have d2' := mul_le_mul_of_nonneg_right d2 hD.le
  have tnn : 0 ≤ (ess - es ^ 2) * 2 ^ w.fractional_bits * 2 ^ w.fractional_bits :=
    mul_nonneg (mul_nonneg src.omitted hD.le) hD.le
  rcases (moment_stage_error_iff w).mp ⟨e, h⟩ with hth | ⟨h0, hp⟩ | ⟨hpos, hv, hc⟩
  · unfold omittedHigh at hth
    have hR : ((w.omitted_square.2 * 2 ^ w.fractional_bits - (square w.omitted_mean).1 : ℤ) : ℝ)
        < 0 := by exact_mod_cast hth
    push_cast at hR
    nlinarith [Q.1]
  · obtain ⟨hes, ht⟩ := omitted_pinned enc.omitted_mean enc.omitted_square src.omitted h0
    have hm := cross_zero_of_omitted src ht
    have P := product_mem w.retained_mean (nearest_zero w.omitted_mean, nearest_zero w.omitted_mean)
      a1 a2 (x := er * 2 ^ w.fractional_bits) (y := nearest_zero w.omitted_mean) le_rfl le_rfl
    have hx : er * 2 ^ w.fractional_bits * nearest_zero w.omitted_mean =
        ers * 2 ^ w.fractional_bits * 2 ^ w.fractional_bits := by
      rw [← hes]; linear_combination (-(2 : ℝ) ^ w.fractional_bits * 2 ^ w.fractional_bits) * hm
    unfold pinned at hp
    rcases hp with hp | hp
    · have : ((product w.retained_mean (nearest_zero w.omitted_mean,
          nearest_zero w.omitted_mean)).2 : ℝ) < w.cross.1 * 2 ^ w.fractional_bits := by
        exact_mod_cast hp
      linarith [P.2]
    · have : (w.cross.2 : ℝ) * 2 ^ w.fractional_bits < ((product w.retained_mean
          (nearest_zero w.omitted_mean, nearest_zero w.omitted_mean)).1 : ℝ) := by
        exact_mod_cast hp
      linarith [P.1]
  · have hm := cross_zero_of_retained src (by simpa using enc.retained_variance 0 hv)
    have hl0 : 0 ≤ w.omitted_square.2 * 2 ^ w.fractional_bits := by
      unfold omittedHigh at hpos; linarith [square_fst_nonneg w.omitted_mean]
    have hl1 := (omitted_limit_lt hw).trans (by norm_num : (2 : ℤ) ^ 124 < 2 ^ 126)
    have hx : er * 2 ^ w.fractional_bits * (es * 2 ^ w.fractional_bits) =
        ers * 2 ^ w.fractional_bits * 2 ^ w.fractional_bits := by
      linear_combination (-(2 : ℝ) ^ w.fractional_bits * 2 ^ w.fractional_bits) * hm
    have hadm := (constant_retained_admits_iff (by positivity) hw.retained_mean.2.2
      hw.cross.2.2 hl0 hl1).mpr ⟨er * 2 ^ w.fractional_bits, es * 2 ^ w.fractional_bits,
        a1, a2, b1, b2, ?_, ?_, ?_⟩
    · rw [hc] at hadm; exact absurd hadm (by simp)
    all_goals push_cast
    · linarith
    · linarith
    · linarith

end

end Navier.FreeSurfaceResponse.ExposureCovariance














/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.moment_stage_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.moment_stage_sound

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.moment_stage_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.moment_stage_range

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.moment_stage_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.moment_stage_refusal

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.square_fst_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.square_fst_eq

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.nearest_zero_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.nearest_zero_mem

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.eq_nearest_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.eq_nearest_zero

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.cross_zero_of_omitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.cross_zero_of_omitted

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.cross_zero_of_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.cross_zero_of_retained

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.omitted_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.omitted_pinned

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.slope_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.slope_exists

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.constant_retained_admits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.constant_retained_admits_iff

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.outward_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.outward_sound

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.moment_stage_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.moment_stage_error_iff

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.omitted_limit_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.omitted_limit_lt

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.moment_stage_error_cause' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.moment_stage_error_cause
