import Navier.FreeSurfaceResponse.ExposureCovariance.Model

/-! Soundness of `joint` in scaled coordinates: for every real point `(x, y)` of the word box
with `x^2 ≤ V y`, the returned words bracket `2 x + y`, and the Cauchy-Schwarz refusal admits
no such point. The lower end is a case analysis on the convex profile
`g(y) = y + 2 max(low, -√(V y))`: some included candidate lies below `2 x + y`. -/

namespace Navier.FreeSurfaceResponse.ExposureCovariance

set_option autoImplicit false

/-! ### Candidate values -/

theorem time_value_exact {time low v : ℤ} (h : 0 ≤ low ∨ low * low ≤ v * time) :
    time_value time low v = time + 2 * low := by
  unfold time_value
  rw [if_pos h]

theorem time_value_tangent {time low v : ℤ} (hv : 0 ≤ v) (ht : 0 ≤ time)
    (hr : 4 * v * time < 2 ^ 126) (h : ¬ (0 ≤ low ∨ low * low ≤ v * time)) :
    (time_value time low v : ℝ) ≤ time - 2 * (Real.sqrt v * Real.sqrt time) := by
  unfold time_value
  rw [if_neg h]
  have h0 : 0 ≤ 4 * v * time := by positivity
  have hs := sqrt_le_ceil_sqrt h0 hr
  have hsq : Real.sqrt ((4 * v * time : ℤ) : ℝ) = 2 * (Real.sqrt v * Real.sqrt time) := by
    push_cast
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  rw [hsq] at hs
  push_cast
  linarith

theorem kink_value_le {root low v : ℤ} (hv : 0 < v) :
    (kink_value root low v : ℝ) ≤ (root : ℝ) ^ 2 / v + 2 * max (low : ℝ) (-root) := by
  unfold kink_value
  rw [Int.tdiv_eq_ediv_of_nonneg (mul_self_nonneg root), larger_eq_max]
  have hd : ((root * root / v : ℤ) : ℝ) ≤ (root : ℝ) ^ 2 / v := by
    rw [le_div_iff₀ (by exact_mod_cast hv), sq]
    exact_mod_cast Int.ediv_mul_le (root * root) hv.ne'
  push_cast
  have : (max (low : ℝ) (-root)) = ((max low (-root) : ℤ) : ℝ) := by push_cast; rfl
  linarith

/-- The floor `ΔV ≥ -V`. -/
theorem floor_bound {x y V : ℝ} (hV : 0 ≤ V) (hy : 0 ≤ y) (hcs : x ^ 2 ≤ V * y) :
    -V ≤ 2 * x + y := by
  by_contra hlt
  push Not at hlt
  nlinarith [sq_nonneg (V - y), mul_self_lt_mul_self (by linarith : 0 ≤ V + y)
    (by linarith : V + y < -2 * x)]

/-! ### The candidate minimum -/

section Lower

variable {low high t0 t1 V : ℤ}

theorem joint_lower_le_first :
    (joint_lower low high (t0, t1) V) ≤
      (if (if low > 0 then low else if high < 0 then -high else 0) *
          (if low > 0 then low else if high < 0 then -high else 0) > V * t0 then
        kink_value (if low > 0 then low else if high < 0 then -high else 0) low V
      else time_value t0 low V) := by
  unfold joint_lower
  simp only [smaller_eq_min]
  split_ifs <;> omega

theorem joint_lower_le_last : joint_lower low high (t0, t1) V ≤ time_value t1 low V := by
  unfold joint_lower
  simp only [smaller_eq_min]
  split_ifs <;> omega

theorem joint_lower_le_tangent (h : t0 ≤ V ∧ V ≤ t1 ∧
      (if low > 0 then low else if high < 0 then -high else 0) ≤ V) :
    joint_lower low high (t0, t1) V ≤ time_value V low V := by
  unfold joint_lower
  simp only [smaller_eq_min]
  rw [if_pos h]
  split_ifs <;> omega

theorem joint_lower_le_kink (h : low < 0 ∧ V * t0 ≤ low * low ∧ low * low ≤ V * t1) :
    joint_lower low high (t0, t1) V ≤ kink_value (-low) low V := by
  unfold joint_lower
  simp only [smaller_eq_min]
  rw [if_pos h]
  omega

/-- Monotonicity of `w^2 - 2 a w` toward its vertex `a`, in both directions. -/
theorem parabola_toward {a u w : ℝ} (h : (w - u) * (w + u - 2 * a) ≤ 0) :
    w ^ 2 - 2 * a * w ≤ u ^ 2 - 2 * a * u := by nlinarith

/-- The tangent candidate equals `-V` once `low ≤ -V`. -/
theorem time_value_vertex (hV : 0 < V) (hVr : V < 2 ^ 62) (hlow : V * V ≤ low * low)
    (hneg : low < 0) : time_value V low V = -V := by
  unfold time_value
  split_ifs with h
  · rcases h with h | h
    · omega
    · have hsq : low * low = V * V := le_antisymm h hlow
      have : low = -V := by nlinarith
      omega
  · have hk : 4 * V * V = (2 * V) * (2 * V) := by ring
    rw [hk, ceil_sqrt_mul_self (by omega) (by nlinarith)]
    ring

set_option maxHeartbeats 4000000 in
theorem joint_lower_le (hV : 0 < V) (hVr : V < 2 ^ 62) (ht0 : 0 ≤ t0) (ht1r : t1 < 2 ^ 62)
    {x y : ℝ} (hlow : (low : ℝ) ≤ x) (hhigh : x ≤ high) (hy0 : (t0 : ℝ) ≤ y) (hy1 : y ≤ t1)
    (hcs : x ^ 2 ≤ V * y) :
    (joint_lower low high (t0, t1) V : ℝ) ≤ 2 * x + y := by
  have hVR : (0 : ℝ) < V := by exact_mod_cast hV
  have hyn : (0 : ℝ) ≤ y := (by exact_mod_cast ht0 : (0 : ℝ) ≤ t0).trans hy0
  have ht1 : (0 : ℤ) ≤ t1 := by
    have : (0 : ℝ) ≤ t1 := hyn.trans hy1
    exact_mod_cast this
  have ht01 : t0 ≤ t1 := by
    have : (t0 : ℝ) ≤ t1 := hy0.trans hy1
    exact_mod_cast this
  set a := Real.sqrt V with ha_def
  set u := Real.sqrt y with hu_def
  have ha : 0 < a := Real.sqrt_pos.mpr hVR
  have haa : a ^ 2 = V := Real.sq_sqrt hVR.le
  have hu : 0 ≤ u := Real.sqrt_nonneg y
  have huu : u ^ 2 = y := Real.sq_sqrt hyn
  have hxu : -(a * u) ≤ x := by
    have : x ^ 2 ≤ (a * u) ^ 2 := by rw [mul_pow, haa, huu]; exact hcs
    exact (abs_le_of_sq_le_sq' this (by positivity)).1
  have rng (time : ℤ) (h0 : 0 ≤ time) (h1 : time < 2 ^ 62) : 4 * V * time < 2 ^ 126 := by
    have : V * time < 2 ^ 62 * 2 ^ 62 := by nlinarith
    nlinarith
  have hVV : V < 2 ^ 62 := hVr
  set gap := if low > 0 then low else if high < 0 then -high else 0 with hgap
  rcases le_or_gt 0 low with hl | hl
  · -- low ≥ 0: the first candidate
    have hlR : (0 : ℝ) ≤ low := by exact_mod_cast hl
    have hgl : gap = low := by
      rw [hgap]
      split_ifs with h1 h2
      · rfl
      · exfalso
        have : (high : ℝ) < 0 := by exact_mod_cast h2
        linarith
      · omega
    refine le_trans (Int.cast_le.mpr (joint_lower_le_first (low := low) (high := high) (t0 := t0) (t1 := t1) (V := V))) ?_
    rw [← hgap, hgl]
    split_ifs with hk
    · have hkv := kink_value_le hV (root := low) (low := low)
      have hxl : (low : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
      have hdiv : (low : ℝ) ^ 2 / V ≤ y := by
        rw [div_le_iff₀ hVR]; nlinarith
      rw [max_eq_left (by linarith)] at hkv
      linarith
    · rw [time_value_exact (Or.inl hl)]
      push_cast
      linarith
  · -- low < 0
    have hlR : (low : ℝ) < 0 := by exact_mod_cast hl
    have hg0 : 0 ≤ gap := by
      rw [hgap]; split_ifs with h1 h2 <;> omega
    have hgl : gap ≤ -low := by
      rw [hgap]
      split_ifs with h1 h2
      · omega
      · have : (low : ℝ) ≤ high := hlow.trans hhigh
        have : low ≤ high := by exact_mod_cast this
        omega
      · omega
    have hgx : (gap : ℝ) ^ 2 ≤ x ^ 2 := by
      rw [hgap]
      split_ifs with h1 h2
      · omega
      · have : (high : ℝ) < 0 := by exact_mod_cast h2
        push_cast
        nlinarith
      · push_cast; nlinarith
    have hgV : (gap : ℝ) ^ 2 ≤ V * y := hgx.trans hcs
    rcases le_or_gt ((low : ℝ) ^ 2) (V * y) with hb1 | hb2
    · -- the kink lies at or left of y
      rcases le_or_gt (V * t0) (low * low) with hk | hk
      · have hcond : low < 0 ∧ V * t0 ≤ low * low ∧ low * low ≤ V * t1 := by
          refine ⟨hl, hk, ?_⟩
          have : (low : ℝ) * low ≤ V * t1 := by nlinarith
          exact_mod_cast this
        refine le_trans (Int.cast_le.mpr (joint_lower_le_kink (high := high) hcond)) ?_
        have hkv := kink_value_le hV (root := -low) (low := low)
        push_cast at hkv
        rw [neg_sq, neg_neg, max_self] at hkv
        have hdiv : (low : ℝ) ^ 2 / V ≤ y := by rw [div_le_iff₀ hVR]; linarith
        linarith
      · refine le_trans (Int.cast_le.mpr (joint_lower_le_first (low := low) (high := high) (t0 := t0) (t1 := t1) (V := V))) ?_
        rw [← hgap]
        have hnot : ¬ (gap * gap > V * t0) := by
          have : gap * gap ≤ low * low := by nlinarith
          omega
        rw [if_neg hnot, time_value_exact (Or.inr hk.le)]
        push_cast
        linarith
    · -- the kink lies right of y: 2 x + y ≥ u^2 - 2 a u
      have hbase : u ^ 2 - 2 * a * u ≤ 2 * x + y := by rw [huu]; linarith
      have hk : -(low : ℝ) > a * u := by
        by_contra hle
        push Not at hle
        have : (low : ℝ) ^ 2 ≤ (a * u) ^ 2 := by nlinarith
        rw [mul_pow, haa, huu] at this
        linarith
      rcases le_or_gt y V with hyV | hyV
      · -- decreasing branch: the clamped minimizer `min(V, low^2/V, t1)`
        have huA : u ≤ a := by
          rw [hu_def, ha_def]; exact Real.sqrt_le_sqrt hyV
        by_cases hiii : low * low ≤ V * t1 ∧ low * low ≤ V * V
        · have hcond : low < 0 ∧ V * t0 ≤ low * low ∧ low * low ≤ V * t1 := by
            refine ⟨hl, ?_, hiii.1⟩
            have : (V : ℝ) * t0 ≤ low * low := by nlinarith
            exact_mod_cast this
          refine le_trans (Int.cast_le.mpr (joint_lower_le_kink (high := high) hcond)) ?_
          have hkv := kink_value_le hV (root := -low) (low := low)
          push_cast at hkv
          rw [neg_sq, neg_neg, max_self] at hkv
          have hkV : -(low : ℝ) ≤ a ^ 2 := by
            rw [haa]
            have : (low : ℝ) * low ≤ V * V := by exact_mod_cast hiii.2
            nlinarith
          have hprod : (-(low : ℝ) - a * u) * (-(low : ℝ) + a * u - 2 * a ^ 2) ≤ 0 := by
            apply mul_nonpos_of_nonneg_of_nonpos <;> nlinarith
          have hscaled : (low : ℝ) ^ 2 / V + 2 * low ≤ u ^ 2 - 2 * a * u := by
            rw [← haa, div_add' _ _ _ (by positivity), div_le_iff₀ (by positivity)]
            nlinarith
          linarith
        · rw [not_and_or] at hiii
          have hcase : (t1 ≤ V ∧ V * t1 ≤ low * low) ∨ (V ≤ t1 ∧ V * V ≤ low * low) := by
            rcases hiii with h | h <;> push Not at h
            · rcases le_or_gt t1 V with h' | h'
              · exact Or.inl ⟨h', h.le⟩
              · exact Or.inr ⟨h'.le, by nlinarith⟩
            · rcases le_or_gt V t1 with h' | h'
              · exact Or.inr ⟨h', h.le⟩
              · exact Or.inl ⟨h'.le, by nlinarith⟩
          rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · -- the last time
            refine le_trans (Int.cast_le.mpr (joint_lower_le_last (low := low) (high := high) (t0 := t0) (t1 := t1) (V := V))) ?_
            set w := Real.sqrt t1
            have hw : 0 ≤ w := Real.sqrt_nonneg _
            have hww : w ^ 2 = t1 := Real.sq_sqrt (by exact_mod_cast ht1)
            have huw : u ≤ w := Real.sqrt_le_sqrt hy1
            have hwa : w ≤ a := Real.sqrt_le_sqrt (by exact_mod_cast h1)
            have hval : (time_value t1 low V : ℝ) ≤ w ^ 2 - 2 * a * w := by
              by_cases hc : 0 ≤ low ∨ low * low ≤ V * t1
              · rw [time_value_exact hc]
                have hsq : low * low = V * t1 := by
                  rcases hc with hc | hc
                  · omega
                  · exact le_antisymm hc h2
                have hR : (low : ℝ) ^ 2 = (a * w) ^ 2 := by
                  rw [mul_pow, haa, hww, sq]; exact_mod_cast hsq
                have : (low : ℝ) = -(a * w) := by
                  have h0 : ((low : ℝ) + a * w) * ((low : ℝ) - a * w) = 0 := by
                    linear_combination hR
                  rcases mul_eq_zero.mp h0 with h | h
                  · linarith
                  · exfalso
                    linarith [mul_nonneg ha.le hw]
                push_cast
                rw [this, hww]
                linarith
              · have := time_value_tangent hV.le ht1 (rng t1 ht1 ht1r) hc
                rw [hww]
                linarith
            have := parabola_toward (a := a) (u := u) (w := w)
              (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
            linarith
          · -- the tangent time
            have hcond : t0 ≤ V ∧ V ≤ t1 ∧ gap ≤ V := by
              refine ⟨?_, h1, ?_⟩
              · have : (t0 : ℝ) ≤ V := hy0.trans hyV
                exact_mod_cast this
              · have : (gap : ℝ) ^ 2 ≤ (V : ℝ) ^ 2 := by nlinarith
                have : (gap : ℝ) ≤ V := by
                  have := abs_le_of_sq_le_sq' this hVR.le
                  linarith [this.2]
                exact_mod_cast this
            refine le_trans (Int.cast_le.mpr (joint_lower_le_tangent (low := low) (high := high) (by rw [← hgap]; exact hcond))) ?_
            rw [time_value_vertex hV hVr h2 hl]
            push_cast
            exact floor_bound hVR.le hyn hcs
      · -- increasing branch
        have huA : a < u := by
          rw [hu_def, ha_def]; exact Real.sqrt_lt_sqrt hVR.le hyV
        have hVl : V * V < low * low := by
          have h1 : (V : ℝ) * V < V * y := mul_lt_mul_of_pos_left hyV hVR
          have h2 : (V : ℝ) * y < low * low := by rw [← sq]; exact hb2
          exact_mod_cast h1.trans h2
        by_cases htan : t0 ≤ V ∧ gap ≤ V
        · have hcond : t0 ≤ V ∧ V ≤ t1 ∧ gap ≤ V := by
            refine ⟨htan.1, ?_, htan.2⟩
            have : (V : ℝ) ≤ t1 := hyV.le.trans hy1
            exact_mod_cast this
          refine le_trans (Int.cast_le.mpr (joint_lower_le_tangent (low := low) (high := high) (by rw [← hgap]; exact hcond))) ?_
          rw [time_value_vertex hV hVr hVl.le hl]
          push_cast
          exact floor_bound hVR.le hyn hcs
        · refine le_trans (Int.cast_le.mpr (joint_lower_le_first (low := low) (high := high) (t0 := t0) (t1 := t1) (V := V))) ?_
          rw [← hgap]
          split_ifs with hfirst
          · -- the first time is `gap^2 / V`, beyond the vertex
            have hgv : V < gap := by
              rw [not_and_or] at htan
              rcases htan with h | h
              · push Not at h
                by_contra hle
                push Not at hle
                have : gap * gap ≤ V * V := mul_self_le_mul_self hg0 hle
                have : V * V < V * t0 := mul_lt_mul_of_pos_left h hV
                linarith
              · push Not at h; exact h
            have hkv := kink_value_le hV (root := gap) (low := low)
            have hgl' : (gap : ℝ) ≤ -(low : ℝ) := by exact_mod_cast hgl
            rw [max_eq_right (show (low : ℝ) ≤ -(gap : ℝ) by linarith)] at hkv
            have hgR : (V : ℝ) < gap := by exact_mod_cast hgv
            have hgu : (gap : ℝ) ≤ a * u := by
              have : (gap : ℝ) ^ 2 ≤ (a * u) ^ 2 := by rw [mul_pow, haa, huu]; exact hgV
              exact (abs_le_of_sq_le_sq' this (by positivity)).2
            have hau : a * a < a * u := mul_lt_mul_of_pos_left huA ha
            have hprod : ((gap : ℝ) - a * u) * ((gap : ℝ) + a * u - 2 * a ^ 2) ≤ 0 := by
              apply mul_nonpos_of_nonpos_of_nonneg
              · linarith
              · rw [haa]; rw [← sq, haa] at hau; linarith
            have hscaled : (gap : ℝ) ^ 2 / V + 2 * -(gap : ℝ) ≤ u ^ 2 - 2 * a * u := by
              rw [← haa, div_add' _ _ _ (by positivity), div_le_iff₀ (by positivity)]
              linarith [hprod]
            linarith
          · -- the first time is `t0`, beyond the vertex
            push Not at hfirst
            have ht0V : V < t0 := by
              rw [not_and_or] at htan
              rcases htan with h | h
              · push Not at h; exact h
              · push Not at h
                by_contra hle
                push Not at hle
                have : V * V < gap * gap := mul_self_lt_mul_self (by omega) h
                have : V * t0 ≤ V * V := mul_le_mul_of_nonneg_left hle hV.le
                linarith
            have hnc : ¬ (0 ≤ low ∨ low * low ≤ V * t0) := by
              rintro (h | h)
              · omega
              · have : (low : ℝ) * low ≤ V * t0 := by exact_mod_cast h
                have h3 : (V : ℝ) * t0 ≤ V * y := mul_le_mul_of_nonneg_left hy0 hVR.le
                have h4 := hb2
                rw [sq] at h4
                linarith
            have hval := time_value_tangent hV.le ht0 (rng t0 ht0 (by omega)) hnc
            rw [← ha_def] at hval
            have hww : Real.sqrt (t0 : ℝ) ^ 2 = t0 := Real.sq_sqrt (by exact_mod_cast ht0)
            have hwu : Real.sqrt (t0 : ℝ) ≤ u := Real.sqrt_le_sqrt hy0
            have haw : a ≤ Real.sqrt (t0 : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast ht0V.le)
            have hmono := parabola_toward (a := a) (u := u) (w := Real.sqrt (t0 : ℝ))
              (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
            linarith

end Lower

/-! ### `joint` -/

theorem joint_reach (radicand : ℤ) :
    (if floor_sqrt radicand * floor_sqrt radicand = radicand then floor_sqrt radicand
      else floor_sqrt radicand + 1) = ceil_sqrt radicand := rfl

/-- Every real point of the box with `x^2 ≤ V y` lies in the returned words. -/
theorem joint_sound {stage : Stage} {V : ℤ} {bounds : ℤ × ℤ} (h : joint stage V = .ok bounds)
    (hV : 0 ≤ V) (hVr : V < 2 ^ 62) (ht0 : 0 ≤ stage.t.1) (ht1r : stage.t.2 < 2 ^ 62)
    {x y : ℝ} (hm0 : (stage.m.1 : ℝ) ≤ x) (hm1 : x ≤ stage.m.2) (hy0 : (stage.t.1 : ℝ) ≤ y)
    (hy1 : y ≤ stage.t.2) (hcs : x ^ 2 ≤ V * y) :
    (bounds.1 : ℝ) ≤ 2 * x + y ∧ 2 * x + y ≤ bounds.2 := by
  have hyn : (0 : ℝ) ≤ y := (by exact_mod_cast ht0 : (0 : ℝ) ≤ stage.t.1).trans hy0
  have ht1 : 0 ≤ stage.t.2 := by
    have : (0 : ℝ) ≤ stage.t.2 := hyn.trans hy1
    exact_mod_cast this
  have hR0 : 0 ≤ V * stage.t.2 := mul_nonneg hV ht1
  have hR1 : V * stage.t.2 < 2 ^ 124 := by
    have : V * stage.t.2 < 2 ^ 62 * 2 ^ 62 := by nlinarith
    linarith
  have hcsR : x ^ 2 ≤ ((V * stage.t.2 : ℤ) : ℝ) := by
    push_cast
    exact hcs.trans (mul_le_mul_of_nonneg_left hy1 (by exact_mod_cast hV))
  have hg1 : ¬ (stage.t.1 < 0 ∨ stage.t.1 > stage.t.2) := by
    have : (stage.t.1 : ℝ) ≤ stage.t.2 := hy0.trans hy1
    have : stage.t.1 ≤ stage.t.2 := by exact_mod_cast this
    push Not; exact ⟨ht0, this⟩
  have hg2 : ¬ (stage.m.1 > stage.m.2) := by
    have : (stage.m.1 : ℝ) ≤ stage.m.2 := hm0.trans hm1
    have : stage.m.1 ≤ stage.m.2 := by exact_mod_cast this
    push Not; exact this
  unfold joint at h
  simp only [joint_reach] at h
  rw [if_neg hg1, if_neg hg2] at h
  by_cases hcsr : stage.m.1 > floor_sqrt (V * stage.t.2) ∨ stage.m.2 < -floor_sqrt (V * stage.t.2)
  · rw [if_pos hcsr] at h
    exact absurd h (by simp)
  rw [if_neg hcsr] at h
  simp only [Except.ok.injEq] at h
  subst h
  have hreach := abs_le_ceil_sqrt hR0 (by linarith) hcsR
  have hlo : ((larger stage.m.1 (-ceil_sqrt (V * stage.t.2)) : ℤ) : ℝ) ≤ x := by
    rw [larger_eq_max]; push_cast
    exact max_le hm0 (by linarith [(abs_le.mp hreach).1])
  have hhi : x ≤ ((smaller stage.m.2 (ceil_sqrt (V * stage.t.2)) : ℤ) : ℝ) := by
    rw [smaller_eq_min]; push_cast
    exact le_min hm1 (abs_le.mp hreach).2
  constructor
  · split_ifs with hv0
    · subst hv0
      have : x = 0 := by
        have : x ^ 2 ≤ 0 := by simpa using hcs
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg x))
      rw [this]
      linarith
    · exact joint_lower_le (lt_of_le_of_ne hV (Ne.symm hv0)) hVr ht0 ht1r hlo hhi hy0 hy1 hcs
  · have h4 : (2 * x) ^ 2 ≤ ((4 * (V * stage.t.2) : ℤ) : ℝ) := by
      push_cast; push_cast at hcsR; nlinarith
    have hs := abs_le_ceil_sqrt (by positivity) (by linarith) h4
    have hhi' : x ≤ min (stage.m.2 : ℝ) (ceil_sqrt (V * stage.t.2) : ℝ) := by
      have := hhi
      simp only [smaller_eq_min] at this
      push_cast at this
      exact this
    simp only [smaller_eq_min]
    push_cast
    have h2x : 2 * x ≤ min (2 * min (stage.m.2 : ℝ) (ceil_sqrt (V * stage.t.2) : ℝ))
        (ceil_sqrt (4 * (V * stage.t.2)) : ℝ) := le_min (by linarith) (abs_le.mp hs).2
    linarith

/-- The Cauchy-Schwarz refusal admits no real point of the box. -/
theorem joint_refusal {stage : Stage} {V : ℤ} {e : ExposureRefusal} (h : joint stage V = .error e)
    (hV : 0 ≤ V) (hVr : V < 2 ^ 62) (ht0 : 0 ≤ stage.t.1) (ht1r : stage.t.2 < 2 ^ 62)
    {x y : ℝ} (hm0 : (stage.m.1 : ℝ) ≤ x) (hm1 : x ≤ stage.m.2) (hy0 : (stage.t.1 : ℝ) ≤ y)
    (hy1 : y ≤ stage.t.2) (hcs : x ^ 2 ≤ V * y) : False := by
  have hyn : (0 : ℝ) ≤ y := (by exact_mod_cast ht0 : (0 : ℝ) ≤ stage.t.1).trans hy0
  have ht1 : 0 ≤ stage.t.2 := by
    have : (0 : ℝ) ≤ stage.t.2 := hyn.trans hy1
    exact_mod_cast this
  have hR0 : 0 ≤ V * stage.t.2 := mul_nonneg hV ht1
  have hR1 : V * stage.t.2 < 2 ^ 126 := by
    have : V * stage.t.2 < 2 ^ 62 * 2 ^ 62 := by nlinarith
    linarith
  have hcsR : x ^ 2 ≤ ((V * stage.t.2 : ℤ) : ℝ) := by
    push_cast
    exact hcs.trans (mul_le_mul_of_nonneg_left hy1 (by exact_mod_cast hV))
  have hg1 : ¬ (stage.t.1 < 0 ∨ stage.t.1 > stage.t.2) := by
    have : (stage.t.1 : ℝ) ≤ stage.t.2 := hy0.trans hy1
    have : stage.t.1 ≤ stage.t.2 := by exact_mod_cast this
    push Not; exact ⟨ht0, this⟩
  have hg2 : ¬ (stage.m.1 > stage.m.2) := by
    have : (stage.m.1 : ℝ) ≤ stage.m.2 := hm0.trans hm1
    have : stage.m.1 ≤ stage.m.2 := by exact_mod_cast this
    push Not; exact this
  unfold joint at h
  simp only [joint_reach] at h
  rw [if_neg hg1, if_neg hg2] at h
  by_cases hcsr : stage.m.1 > floor_sqrt (V * stage.t.2) ∨ stage.m.2 < -floor_sqrt (V * stage.t.2)
  swap
  · rw [if_neg hcsr] at h
    exact absurd h (by simp)
  rcases hcsr with hc | hc
  · have := le_floor_sqrt_of_real hR0 hR1 hcsR hm0
    omega
  · have hneg : (-x) ^ 2 ≤ ((V * stage.t.2 : ℤ) : ℝ) := by rw [neg_sq]; exact hcsR
    have := le_floor_sqrt_of_real hR0 hR1 hneg
      (by push_cast; linarith : ((-stage.m.2 : ℤ) : ℝ) ≤ -x)
    omega

end Navier.FreeSurfaceResponse.ExposureCovariance

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.time_value_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.time_value_exact

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.time_value_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.time_value_tangent

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.kink_value_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.kink_value_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.floor_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.floor_bound

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.joint_lower_le_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.joint_lower_le_first

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.joint_lower_le_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.joint_lower_le_last

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.joint_lower_le_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.joint_lower_le_tangent

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.joint_lower_le_kink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.joint_lower_le_kink

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.parabola_toward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.parabola_toward

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.time_value_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.time_value_vertex

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.joint_lower_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.joint_lower_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.joint_reach' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.joint_reach

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.joint_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.joint_sound

/-- info: 'Navier.FreeSurfaceResponse.ExposureCovariance.joint_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureCovariance.joint_refusal
