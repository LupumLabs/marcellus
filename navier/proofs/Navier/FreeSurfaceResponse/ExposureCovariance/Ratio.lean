import Navier.FreeSurfaceResponse.ExposureCovariance.Model

/-! The ratio tests of the zero-variance strata are exact: `at_most` is `≤` of rationals,
`square_at_most` is `x^2 ≤ k`, `half_admits` decides its half-line problem, and
`constant_retained_admits` decides whether some admitted `E r`, `E s` meet `E[rs]` with
`(E s)^2 ≤ E[s^2]_hi`. Rust `/` and `%` are floors on the nonnegative operands used. -/

namespace Navier.FreeSurfaceResponse.ExposureCovariance

set_option autoImplicit false

noncomputable section

/-- The value of a ratio. -/
def Ratio.val (x : Ratio) : ℝ := x.num / x.den

/-- `0 ≤ num`, `0 < den`. -/
def Ratio.Valid (x : Ratio) : Prop := 0 ≤ x.num ∧ 0 < x.den

theorem Ratio.val_nonneg {x : Ratio} (h : x.Valid) : 0 ≤ x.val :=
  div_nonneg (by exact_mod_cast h.1) (by exact_mod_cast h.2.le)

theorem word_valid {z : ℤ} (h : 0 ≤ z) : (word z).Valid := ⟨h, one_pos⟩

theorem word_val (z : ℤ) : (word z).val = z := by simp [Ratio.val, word]

/-- Floor division of a valid ratio: `num = q den + r`, `0 ≤ r < den`. -/
theorem ratio_split {x : Ratio} (h : x.Valid) :
    x.num = Int.tdiv x.num x.den * x.den + Int.tmod x.num x.den ∧ 0 ≤ Int.tmod x.num x.den ∧
      Int.tmod x.num x.den < x.den ∧ 0 ≤ Int.tdiv x.num x.den := by
  rw [Int.tdiv_eq_ediv_of_nonneg h.1, Int.tmod_eq_emod_of_nonneg h.1]
  refine ⟨?_, Int.emod_nonneg _ h.2.ne', Int.emod_lt_of_pos _ h.2, Int.ediv_nonneg h.1 h.2.le⟩
  have := Int.emod_add_mul_ediv x.num x.den
  linarith [mul_comm x.den (x.num / x.den)]

theorem ratio_val_eq {x : Ratio} (h : x.Valid) :
    x.val = Int.tdiv x.num x.den + (Int.tmod x.num x.den : ℝ) / x.den := by
  obtain ⟨e, _, _, _⟩ := ratio_split h
  have hd : (x.den : ℝ) ≠ 0 := by exact_mod_cast h.2.ne'
  have e' : (x.num : ℝ) = (Int.tdiv x.num x.den : ℝ) * x.den + Int.tmod x.num x.den := by
    exact_mod_cast e
  unfold Ratio.val
  rw [e']
  field_simp

theorem at_most_iff {x y : Ratio} (hx : x.Valid) (hy : y.Valid) :
    at_most x y = true ↔ x.val ≤ y.val := by
  obtain ⟨ex, rx0, rx1, _⟩ := ratio_split hx
  obtain ⟨ey, ry0, ry1, _⟩ := ratio_split hy
  have hxd : (0 : ℝ) < x.den := by exact_mod_cast hx.2
  have hyd : (0 : ℝ) < y.den := by exact_mod_cast hy.2
  rw [ratio_val_eq hx, ratio_val_eq hy]
  unfold at_most
  simp only
  set qx := Int.tdiv x.num x.den
  set qy := Int.tdiv y.num y.den
  set rx := Int.tmod x.num x.den
  set ry := Int.tmod y.num y.den
  have frx : (0 : ℝ) ≤ (rx : ℝ) / x.den := div_nonneg (by exact_mod_cast rx0) hxd.le
  have frx1 : (rx : ℝ) / x.den < 1 := (div_lt_one hxd).mpr (by exact_mod_cast rx1)
  have fry : (0 : ℝ) ≤ (ry : ℝ) / y.den := div_nonneg (by exact_mod_cast ry0) hyd.le
  have fry1 : (ry : ℝ) / y.den < 1 := (div_lt_one hyd).mpr (by exact_mod_cast ry1)
  split_ifs with hq
  · rw [decide_eq_true_iff]
    constructor
    · intro hlt
      have : (qx : ℝ) + 1 ≤ qy := by exact_mod_cast hlt
      linarith
    · intro hle
      by_contra hge
      push Not at hge
      have hgt : qy < qx := lt_of_le_of_ne hge (Ne.symm hq)
      have : (qy : ℝ) + 1 ≤ qx := by exact_mod_cast hgt
      linarith
  · push Not at hq
    rw [decide_eq_true_iff, hq, add_le_add_iff_left, div_le_div_iff₀ hxd hyd]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h

theorem square_at_most_iff {x : Ratio} {k : ℤ} (hx : x.Valid) (hk0 : 0 ≤ k) (hk1 : k < 2 ^ 126) :
    square_at_most x k = true ↔ x.val ^ 2 ≤ k := by
  obtain ⟨ex, r0, r1, q0⟩ := ratio_split hx
  obtain ⟨f0, _, f2, f3⟩ := floor_sqrt_spec hk0 hk1
  have hd : (0 : ℝ) < x.den := by exact_mod_cast hx.2
  rw [ratio_val_eq hx]
  unfold square_at_most
  simp only
  set qd := Int.tdiv x.num x.den
  set r := Int.tmod x.num x.den
  set root := floor_sqrt k
  have fr0 : (0 : ℝ) ≤ (r : ℝ) / x.den := div_nonneg (by exact_mod_cast r0) hd.le
  have fr1 : (r : ℝ) / x.den < 1 := (div_lt_one hd).mpr (by exact_mod_cast r1)
  have hq0 : (0 : ℝ) ≤ qd := by exact_mod_cast q0
  have hroot : (root : ℝ) * root ≤ k := by exact_mod_cast f2
  have hroot1 : (k : ℝ) < (root + 1) * (root + 1) := by exact_mod_cast f3
  have hr0 : (0 : ℝ) ≤ root := by exact_mod_cast f0
  split_ifs with h1 h2 h3
  · rw [decide_eq_true_iff]
    rcases h1 with h1 | h1
    · constructor
      · intro hle
        have hlt : qd < root := lt_of_le_of_ne hle h1
        have : (qd : ℝ) + 1 ≤ root := by exact_mod_cast hlt
        nlinarith
      · intro hsq
        by_contra hgt
        push Not at hgt
        have : (root : ℝ) + 1 ≤ qd := by exact_mod_cast hgt
        nlinarith
    · have hr : (r : ℝ) = 0 := by exact_mod_cast h1
      rw [hr, zero_div, add_zero]
      constructor
      · intro hle
        have : (qd : ℝ) ≤ root := by exact_mod_cast hle
        nlinarith
      · intro hsq
        by_contra hgt
        push Not at hgt
        have : (root : ℝ) + 1 ≤ qd := by exact_mod_cast hgt
        nlinarith
  · -- `qd = root`, `r > 0`, gap < 0
    push Not at h1
    obtain ⟨hqr, hr⟩ := h1
    have hrpos : (0 : ℝ) < r := by exact_mod_cast lt_of_le_of_ne r0 (Ne.symm hr)
    have hgap : ((k - root * root) * x.den - 2 * root * r : ℝ) < 0 := by exact_mod_cast h2
    rw [hqr]
    simp only [false_iff, not_le]
    have key : ((root : ℝ) + r / x.den) ^ 2 * x.den ^ 2 =
        (root * x.den + r) ^ 2 := by field_simp
    have : (k : ℝ) * x.den ^ 2 < (root * x.den + r) ^ 2 := by nlinarith
    rw [← key] at this
    exact lt_of_mul_lt_mul_right this (by positivity)
  · push Not at h1
    obtain ⟨hqr, hr⟩ := h1
    have hrpos : (0 : ℝ) < r := by exact_mod_cast lt_of_le_of_ne r0 (Ne.symm hr)
    have hgap : (r : ℝ) ≤ (k - root * root) * x.den - 2 * root * r := by exact_mod_cast h3
    rw [hqr]
    simp only [true_iff]
    have key : ((root : ℝ) + r / x.den) ^ 2 * x.den ^ 2 = (root * x.den + r) ^ 2 := by
      field_simp
    have hrd : (r : ℝ) < x.den := by exact_mod_cast r1
    have : (root * x.den + r : ℝ) ^ 2 ≤ k * x.den ^ 2 := by nlinarith
    rw [← key] at this
    exact le_of_mul_le_mul_right this (by positivity)
  · push Not at h1 h2 h3
    obtain ⟨hqr, hr⟩ := h1
    have key : ((root : ℝ) + r / x.den) ^ 2 * x.den ^ 2 = (root * x.den + r) ^ 2 := by
      field_simp
    rw [hqr, decide_eq_true_iff]
    constructor
    · intro hle
      have h' : (r : ℝ) * r ≤ ((k - root * root) * x.den - 2 * root * r) * x.den := by
        exact_mod_cast hle
      have : (root * x.den + r : ℝ) ^ 2 ≤ k * x.den ^ 2 := by nlinarith
      rw [← key] at this
      exact le_of_mul_le_mul_right this (by positivity)
    · intro hsq
      have h' : ((root : ℝ) + r / x.den) ^ 2 * x.den ^ 2 ≤ k * x.den ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
      rw [key] at h'
      have : (r : ℝ) * r ≤ ((k - root * root) * x.den - 2 * root * r) * x.den := by nlinarith
      exact_mod_cast this

/-! ### `half_admits` -/

/-- The real `b` a `(feasible, lower, upper)` state keeps. -/
def Keeps (state : Bool × Ratio × Ratio) (b : ℝ) : Prop :=
  state.1 = true ∧ state.2.1.val ≤ b ∧ b ≤ state.2.2.val

def StateValid (state : Bool × Ratio × Ratio) : Prop := state.2.1.Valid ∧ state.2.2.Valid

/-- The `k1 b ≤ top` block of `half_admits`. -/
def cut_top (k1 top : ℤ) (state : Bool × Ratio × Ratio) : Bool × Ratio × Ratio :=
  if k1 > 0 then
    let bound : Ratio := ⟨top, k1⟩
    (state.1 && Decidable.decide (top ≥ 0), state.2.1,
      if (Decidable.decide (top ≥ 0) && at_most bound state.2.2) = true then bound else state.2.2)
  else if k1 = 0 then (state.1 && Decidable.decide (top ≥ 0), state.2.1, state.2.2)
  else if top < 0 then
    let bound : Ratio := ⟨-top, -k1⟩
    (state.1, if at_most state.2.1 bound = true then bound else state.2.1, state.2.2)
  else state

/-- The `k2 b ≥ bottom` block of `half_admits`. -/
def cut_bottom (k2 bottom : ℤ) (state : Bool × Ratio × Ratio) : Bool × Ratio × Ratio :=
  if k2 > 0 then
    if bottom > 0 then
      let bound : Ratio := ⟨bottom, k2⟩
      (state.1, if at_most state.2.1 bound = true then bound else state.2.1, state.2.2)
    else state
  else if k2 = 0 then (state.1 && Decidable.decide (bottom ≤ 0), state.2.1, state.2.2)
  else
    let bound : Ratio := ⟨-bottom, -k2⟩
    (state.1 && Decidable.decide (bottom ≤ 0), state.2.1,
      if (Decidable.decide (bottom ≤ 0) && at_most bound state.2.2) = true then bound else state.2.2)

theorem half_admits_eq (interval slopes target : ℤ × ℤ) (limit : ℤ) :
    half_admits interval slopes target limit =
      ((cut_bottom slopes.2 target.1 (cut_top slopes.1 target.2
        (Decidable.decide (interval.1 ≤ interval.2), word interval.1, word interval.2))).1 &&
      at_most (cut_bottom slopes.2 target.1 (cut_top slopes.1 target.2
        (Decidable.decide (interval.1 ≤ interval.2), word interval.1, word interval.2))).2.1
        (cut_bottom slopes.2 target.1 (cut_top slopes.1 target.2
          (Decidable.decide (interval.1 ≤ interval.2), word interval.1, word interval.2))).2.2 &&
      square_at_most (cut_bottom slopes.2 target.1 (cut_top slopes.1 target.2
        (Decidable.decide (interval.1 ≤ interval.2), word interval.1, word interval.2))).2.1
        limit) := rfl

theorem ratio_val_mk (n d : ℤ) : (⟨n, d⟩ : Ratio).val = n / d := rfl

theorem mk_valid {n d : ℤ} (hn : 0 ≤ n) (hd : 0 < d) : (⟨n, d⟩ : Ratio).Valid := ⟨hn, hd⟩

theorem cut_top_valid {k1 top : ℤ} {s : Bool × Ratio × Ratio} (hs : StateValid s) :
    StateValid (cut_top k1 top s) := by
  obtain ⟨hL, hU⟩ := hs
  unfold cut_top StateValid
  by_cases h1 : k1 > 0
  · rw [if_pos h1]
    refine ⟨hL, ?_⟩
    simp only
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, h1⟩
    · exact hU
  · rw [if_neg h1]
    by_cases h2 : k1 = 0
    · rw [if_pos h2]; exact ⟨hL, hU⟩
    · rw [if_neg h2]
      by_cases h3 : top < 0
      · rw [if_pos h3]
        refine ⟨?_, hU⟩
        simp only
        split_ifs
        · exact mk_valid (by omega) (by omega)
        · exact hL
      · rw [if_neg h3]; exact ⟨hL, hU⟩

theorem cut_top_keeps {k1 top : ℤ} {s : Bool × Ratio × Ratio} (hs : StateValid s) {b : ℝ}
    (hb : 0 ≤ b) : Keeps (cut_top k1 top s) b ↔ Keeps s b ∧ (k1 : ℝ) * b ≤ top := by
  obtain ⟨hL, hU⟩ := hs
  unfold cut_top Keeps
  rcases lt_trichotomy k1 0 with hk | hk | hk
  · have hk' : (k1 : ℝ) < 0 := by exact_mod_cast hk
    rw [if_neg (by omega), if_neg (by omega)]
    by_cases ht : top < 0
    · rw [if_pos ht]
      have hbv : (⟨-top, -k1⟩ : Ratio).Valid := mk_valid (by omega) (by omega)
      have hval : (⟨-top, -k1⟩ : Ratio).val = top / k1 := by
        rw [ratio_val_mk]; push_cast; rw [neg_div_neg_eq]
      have hcut : top / (k1 : ℝ) ≤ b ↔ (k1 : ℝ) * b ≤ top := by
        rw [div_le_iff_of_neg hk', mul_comm]
      simp only
      split_ifs with hm
      · rw [at_most_iff hL hbv, hval] at hm
        rw [hval]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, hm.trans h2, h3⟩, hcut.mp h2⟩
        · rintro ⟨⟨h1, _, h3⟩, h4⟩; exact ⟨h1, hcut.mpr h4, h3⟩
      · rw [at_most_iff hL hbv, hval] at hm
        push Not at hm
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, h3⟩, hcut.mp (hm.le.trans h2)⟩
        · rintro ⟨h1, _⟩; exact h1
    · rw [if_neg ht]
      push Not at ht
      have : (k1 : ℝ) * b ≤ top := by
        have : (k1 : ℝ) * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk'.le hb
        have ht' : (0 : ℝ) ≤ top := by exact_mod_cast ht
        linarith
      exact ⟨fun h => ⟨h, this⟩, fun h => h.1⟩
  · subst hk
    rw [if_neg (by omega), if_pos rfl]
    simp only [Int.cast_zero, zero_mul, Bool.and_eq_true, decide_eq_true_eq]
    have hc : ((0 : ℝ) ≤ top) ↔ top ≥ 0 := ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
    rw [hc]
    tauto
  · have hk' : (0 : ℝ) < k1 := by exact_mod_cast hk
    rw [if_pos hk]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    by_cases ht : top ≥ 0
    · have hbv : (⟨top, k1⟩ : Ratio).Valid := mk_valid ht hk
      have hcut : b ≤ top / (k1 : ℝ) ↔ (k1 : ℝ) * b ≤ top := by
        rw [le_div_iff₀ hk', mul_comm]
      split_ifs with hm
      · rw [at_most_iff hbv hU] at hm
        rw [ratio_val_mk] at hm ⊢
        constructor
        · rintro ⟨⟨h1, _⟩, h2, h3⟩; exact ⟨⟨h1, h2, h3.trans hm.2⟩, hcut.mp h3⟩
        · rintro ⟨⟨h1, h2, _⟩, h4⟩; exact ⟨⟨h1, ht⟩, h2, hcut.mpr h4⟩
      · rw [at_most_iff hbv hU, not_and] at hm
        have hm' := hm ht
        rw [ratio_val_mk] at hm'
        push Not at hm'
        constructor
        · rintro ⟨⟨h1, _⟩, h2, h3⟩; exact ⟨⟨h1, h2, h3⟩, hcut.mp (h3.trans hm'.le)⟩
        · rintro ⟨⟨h1, h2, h3⟩, _⟩; exact ⟨⟨h1, ht⟩, h2, h3⟩
    · push Not at ht
      have ht' : (top : ℝ) < 0 := by exact_mod_cast ht
      have : ¬ (k1 : ℝ) * b ≤ top := by
        have : (0 : ℝ) ≤ k1 * b := mul_nonneg hk'.le hb
        linarith
      constructor
      · rintro ⟨⟨_, h⟩, _⟩; omega
      · rintro ⟨_, h⟩; exact absurd h this

theorem cut_bottom_valid {k2 bot : ℤ} {s : Bool × Ratio × Ratio} (hs : StateValid s) :
    StateValid (cut_bottom k2 bot s) := by
  obtain ⟨hL, hU⟩ := hs
  unfold cut_bottom StateValid
  by_cases h1 : k2 > 0
  · rw [if_pos h1]
    by_cases h2 : bot > 0
    · rw [if_pos h2]
      refine ⟨?_, hU⟩
      simp only
      split_ifs
      · exact mk_valid (by omega) h1
      · exact hL
    · rw [if_neg h2]; exact ⟨hL, hU⟩
  · rw [if_neg h1]
    by_cases h2 : k2 = 0
    · rw [if_pos h2]; exact ⟨hL, hU⟩
    · rw [if_neg h2]
      refine ⟨hL, ?_⟩
      simp only
      split_ifs with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact mk_valid (by omega) (by omega)
      · exact hU

theorem cut_bottom_keeps {k2 bot : ℤ} {s : Bool × Ratio × Ratio} (hs : StateValid s) {b : ℝ}
    (hb : 0 ≤ b) : Keeps (cut_bottom k2 bot s) b ↔ Keeps s b ∧ (bot : ℝ) ≤ k2 * b := by
  obtain ⟨hL, hU⟩ := hs
  unfold cut_bottom Keeps
  rcases lt_trichotomy k2 0 with hk | hk | hk
  · have hk' : (k2 : ℝ) < 0 := by exact_mod_cast hk
    rw [if_neg (by omega), if_neg (by omega)]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    by_cases ht : bot ≤ 0
    · have hbv : (⟨-bot, -k2⟩ : Ratio).Valid := mk_valid (by omega) (by omega)
      have hval : (⟨-bot, -k2⟩ : Ratio).val = bot / k2 := by
        rw [ratio_val_mk]; push_cast; rw [neg_div_neg_eq]
      have hcut : b ≤ bot / (k2 : ℝ) ↔ (bot : ℝ) ≤ k2 * b := by
        rw [le_div_iff_of_neg hk', mul_comm]
      split_ifs with hm
      · rw [at_most_iff hbv hU, hval] at hm
        rw [hval]
        constructor
        · rintro ⟨⟨h1, _⟩, h2, h3⟩; exact ⟨⟨h1, h2, h3.trans hm.2⟩, hcut.mp h3⟩
        · rintro ⟨⟨h1, h2, _⟩, h4⟩; exact ⟨⟨h1, ht⟩, h2, hcut.mpr h4⟩
      · rw [at_most_iff hbv hU, hval, not_and] at hm
        have hm' := hm ht
        push Not at hm'
        constructor
        · rintro ⟨⟨h1, _⟩, h2, h3⟩; exact ⟨⟨h1, h2, h3⟩, hcut.mp (h3.trans hm'.le)⟩
        · rintro ⟨⟨h1, h2, h3⟩, _⟩; exact ⟨⟨h1, ht⟩, h2, h3⟩
    · push Not at ht
      have ht' : (0 : ℝ) < bot := by exact_mod_cast ht
      have : ¬ (bot : ℝ) ≤ k2 * b := by
        have : (k2 : ℝ) * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk'.le hb
        linarith
      constructor
      · rintro ⟨⟨_, h⟩, _⟩; omega
      · rintro ⟨_, h⟩; exact absurd h this
  · subst hk
    rw [if_neg (by omega), if_pos rfl]
    simp only [Int.cast_zero, zero_mul, Bool.and_eq_true, decide_eq_true_eq]
    have hc : ((bot : ℝ) ≤ 0) ↔ bot ≤ 0 := ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
    rw [hc]
    tauto
  · have hk' : (0 : ℝ) < k2 := by exact_mod_cast hk
    rw [if_pos hk]
    by_cases ht : bot > 0
    · rw [if_pos ht]
      have hbv : (⟨bot, k2⟩ : Ratio).Valid := mk_valid (by omega) hk
      have hcut : bot / (k2 : ℝ) ≤ b ↔ (bot : ℝ) ≤ k2 * b := by
        rw [div_le_iff₀ hk', mul_comm]
      simp only
      split_ifs with hm
      · rw [at_most_iff hL hbv, ratio_val_mk] at hm
        rw [ratio_val_mk]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, hm.trans h2, h3⟩, hcut.mp h2⟩
        · rintro ⟨⟨h1, _, h3⟩, h4⟩; exact ⟨h1, hcut.mpr h4, h3⟩
      · rw [at_most_iff hL hbv, ratio_val_mk] at hm
        push Not at hm
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, h3⟩, hcut.mp (hm.le.trans h2)⟩
        · rintro ⟨h1, _⟩; exact h1
    · rw [if_neg ht]
      push Not at ht
      have : (bot : ℝ) ≤ k2 * b := by
        have : (0 : ℝ) ≤ k2 * b := mul_nonneg hk'.le hb
        have ht' : (bot : ℝ) ≤ 0 := by exact_mod_cast ht
        linarith
      exact ⟨fun h => ⟨h, this⟩, fun h => h.1⟩

/-- `half_admits` decides its half-line problem exactly. -/
theorem half_admits_iff {lo hi k1 k2 bot top limit : ℤ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hl0 : 0 ≤ limit) (hl1 : limit < 2 ^ 126) :
    half_admits (lo, hi) (k1, k2) (bot, top) limit = true ↔
      ∃ b : ℝ, (lo : ℝ) ≤ b ∧ b ≤ hi ∧ (k1 : ℝ) * b ≤ top ∧ (bot : ℝ) ≤ k2 * b ∧
        b ^ 2 ≤ limit := by
  set s0 : Bool × Ratio × Ratio := (Decidable.decide (lo ≤ hi), word lo, word hi)
  have hs0 : StateValid s0 := ⟨word_valid hlo, word_valid hhi⟩
  have hs1 := cut_top_valid (k1 := k1) (top := top) hs0
  have hs2 := cut_bottom_valid (k2 := k2) (bot := bot) hs1
  set s2 := cut_bottom k2 bot (cut_top k1 top s0)
  have keeps (b : ℝ) (hb : 0 ≤ b) :
      Keeps s2 b ↔ (lo : ℝ) ≤ b ∧ b ≤ hi ∧ (k1 : ℝ) * b ≤ top ∧ (bot : ℝ) ≤ k2 * b := by
    rw [cut_bottom_keeps hs1 hb, cut_top_keeps hs0 hb]
    simp only [Keeps, s0, word_val, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨_, h2, h3⟩, h4⟩, h5⟩; exact ⟨h2, h3, h4, h5⟩
    · rintro ⟨h2, h3, h4, h5⟩
      exact ⟨⟨⟨by exact_mod_cast h2.trans h3, h2, h3⟩, h4⟩, h5⟩
  have hL0 := Ratio.val_nonneg hs2.1
  rw [half_admits_eq]
  simp only [Bool.and_eq_true]
  rw [at_most_iff hs2.1 hs2.2, square_at_most_iff hs2.1 hl0 hl1]
  constructor
  · rintro ⟨⟨hf, hLU⟩, hsq⟩
    exact ⟨s2.2.1.val, ((keeps _ hL0).mp ⟨hf, le_rfl, hLU⟩).1, ((keeps _ hL0).mp ⟨hf, le_rfl, hLU⟩).2.1,
      ((keeps _ hL0).mp ⟨hf, le_rfl, hLU⟩).2.2.1, ((keeps _ hL0).mp ⟨hf, le_rfl, hLU⟩).2.2.2, hsq⟩
  · rintro ⟨b, h1, h2, h3, h4, h5⟩
    have hb : 0 ≤ b := (by exact_mod_cast hlo : (0 : ℝ) ≤ lo).trans h1
    obtain ⟨hf, hLb, hbU⟩ := (keeps b hb).mpr ⟨h1, h2, h3, h4⟩
    exact ⟨⟨hf, hLb.trans hbU⟩, (pow_le_pow_left₀ hL0 hLb 2).trans h5⟩

end

end Navier.FreeSurfaceResponse.ExposureCovariance

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.Ratio.val_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.Ratio.val_nonneg

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.word_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.word_valid

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.word_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.word_val

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.ratio_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.ratio_split

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.ratio_val_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.ratio_val_eq

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.at_most_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.at_most_iff

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.square_at_most_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.square_at_most_iff

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.half_admits_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.half_admits_eq

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.ratio_val_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.ratio_val_mk

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.mk_valid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.mk_valid

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.cut_top_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.cut_top_valid

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.cut_top_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.cut_top_keeps

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.cut_bottom_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.cut_bottom_valid

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.cut_bottom_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.cut_bottom_keeps

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.half_admits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.half_admits_iff
