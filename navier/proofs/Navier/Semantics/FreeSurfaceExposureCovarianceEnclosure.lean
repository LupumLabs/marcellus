import Navier.Semantics.FreeSurfaceExposureCovariance

/-! Enclosures of `ΔV = 2 m + t`: interval evaluation from four moment enclosures, the
sound Cauchy-Schwarz cuts (only `v_hi`, `t_hi` enter), and the joint decision in
square-root-free form. -/

namespace Navier.Semantics.FreeSurfaceExposureCovariance

open Set

set_option autoImplicit false

noncomputable section

/-! ### Interval evaluation of `m` and `t` (S6, sound direction) -/

theorem mul_between {lo hi x c : ℝ} (hx : x ∈ Icc lo hi) :
    min (lo * c) (hi * c) ≤ x * c ∧ x * c ≤ max (lo * c) (hi * c) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hx.1 hc),
      le_max_of_le_right (mul_le_mul_of_nonneg_right hx.2 hc)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hx.2 hc),
      le_max_of_le_left (mul_le_mul_of_nonpos_right hx.1 hc)⟩

def productLower (alo ahi blo bhi : ℝ) : ℝ :=
  min (min (alo * blo) (alo * bhi)) (min (ahi * blo) (ahi * bhi))

def productUpper (alo ahi blo bhi : ℝ) : ℝ :=
  max (max (alo * blo) (alo * bhi)) (max (ahi * blo) (ahi * bhi))

theorem product_mem {alo ahi blo bhi a b : ℝ} (ha : a ∈ Icc alo ahi) (hb : b ∈ Icc blo bhi) :
    a * b ∈ Icc (productLower alo ahi blo bhi) (productUpper alo ahi blo bhi) := by
  obtain ⟨h1, h2⟩ := mul_between (c := b) ha
  have row (c : ℝ) : min (c * blo) (c * bhi) ≤ c * b ∧ c * b ≤ max (c * blo) (c * bhi) := by
    simpa only [mul_comm c] using mul_between (c := c) hb
  constructor
  · exact (min_le_min (row alo).1 (row ahi).1).trans h1
  · exact h2.trans (max_le_max (row alo).2 (row ahi).2)

open Classical in
def squareLower (blo bhi : ℝ) : ℝ := if blo ≤ 0 ∧ 0 ≤ bhi then 0 else min (blo ^ 2) (bhi ^ 2)

def squareUpper (blo bhi : ℝ) : ℝ := max (blo ^ 2) (bhi ^ 2)

theorem square_mem {blo bhi b : ℝ} (hb : b ∈ Icc blo bhi) :
    b ^ 2 ∈ Icc (squareLower blo bhi) (squareUpper blo bhi) := by
  obtain ⟨hlo, hhi⟩ := hb
  constructor
  · unfold squareLower
    split_ifs with h
    · exact sq_nonneg b
    · rcases not_and_or.mp h with h | h <;> push Not at h
      · exact min_le_of_left_le (by nlinarith)
      · exact min_le_of_right_le (by nlinarith)
  · rcases le_total 0 b with h | h
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)

/-! ### Zero-variance strata -/

/-- `t = 0` forces `m = 0`. -/
theorem Admissible.cross_eq_zero_of_omitted_eq_zero {v t m : ℝ} (h : Admissible v t m)
    (ht : t = 0) : m = 0 := by
  have := h.cauchySchwarz
  rw [ht, mul_zero] at this
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg m))

/-- `v = 0` forces `m = 0`. -/
theorem Admissible.cross_eq_zero_of_retained_eq_zero {v t m : ℝ} (h : Admissible v t m)
    (hv : v = 0) : m = 0 := by
  have := h.cauchySchwarz
  rw [hv, zero_mul] at this
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg m))

/-- Enclosures of `E r`, `E s`, `E[r s]`, `E[s²]`. -/
structure MomentBox where
  rLo : ℝ
  rHi : ℝ
  sLo : ℝ
  sHi : ℝ
  rsLo : ℝ
  rsHi : ℝ
  ssLo : ℝ
  ssHi : ℝ

namespace MomentBox

variable (w : MomentBox)

def Encloses (er es ers ess : ℝ) : Prop :=
  er ∈ Icc w.rLo w.rHi ∧ es ∈ Icc w.sLo w.sHi ∧ ers ∈ Icc w.rsLo w.rsHi ∧ ess ∈ Icc w.ssLo w.ssHi

def crossLower : ℝ := w.rsLo - productUpper w.rLo w.rHi w.sLo w.sHi

def crossUpper : ℝ := w.rsHi - productLower w.rLo w.rHi w.sLo w.sHi

/-- `t ≥ 0` is intersected in; an empty result must reject. -/
def omittedLower : ℝ := max 0 (w.ssLo - squareUpper w.sLo w.sHi)

def omittedUpper : ℝ := w.ssHi - squareLower w.sLo w.sHi

def lower : ℝ := 2 * w.crossLower + w.omittedLower

def upper : ℝ := 2 * w.crossUpper + w.omittedUpper

variable {w} {er es ers ess : ℝ}

theorem cross_mem (h : w.Encloses er es ers ess) :
    ers - er * es ∈ Icc w.crossLower w.crossUpper := by
  obtain ⟨hr, hs, hrs, _⟩ := h
  have hp := product_mem hr hs
  exact ⟨by unfold crossLower; linarith [hrs.1, hp.2], by unfold crossUpper; linarith [hrs.2, hp.1]⟩

theorem omitted_mem (h : w.Encloses er es ers ess) (ht : es ^ 2 ≤ ess) :
    ess - es ^ 2 ∈ Icc w.omittedLower w.omittedUpper := by
  obtain ⟨_, hs, _, hss⟩ := h
  have hq := square_mem hs
  exact ⟨max_le (by linarith) (by linarith [hss.1, hq.2]),
    by unfold omittedUpper; linarith [hss.2, hq.1]⟩

/-- S6, sound direction: interval evaluation encloses `ΔV`. -/
theorem change_mem (h : w.Encloses er es ers ess) (ht : es ^ 2 ≤ ess) :
    2 * (ers - er * es) + (ess - es ^ 2) ∈ Icc w.lower w.upper := by
  have hm := cross_mem h
  have hq := omitted_mem h ht
  exact ⟨by unfold lower; linarith [hm.1, hq.1], by unfold upper; linarith [hm.2, hq.2]⟩

/-- An empty omitted interval admits no source. -/
theorem no_source_of_omittedUpper_neg (hneg : w.omittedUpper < 0)
    (h : w.Encloses er es ers ess) : ess < es ^ 2 := by
  by_contra hle
  push Not at hle
  linarith [(omitted_mem h hle).2]

theorem weights_change_mem {ι : Type*} [Fintype ι] (p : Weights ι) (r s : ι → ℝ)
    (h : w.Encloses (p.mean r) (p.mean s) (p.mean fun i => r i * s i) (p.mean fun i => s i ^ 2)) :
    p.change r s ∈ Icc w.lower w.upper := by
  have ht : p.mean s ^ 2 ≤ p.mean (fun i => s i ^ 2) := by
    have := (p.admissible r s).omitted
    simp only [Weights.cov, ← sq] at this
    linarith
  rw [p.change_eq_moments]
  exact change_mem h ht

/-- The omitted mean pinned by `omittedUpper = 0`: the least `|b|` over `[sLo, sHi]`. -/
def pinnedMean : ℝ := if w.sLo ≤ 0 ∧ 0 ≤ w.sHi then 0 else if 0 < w.sLo then w.sLo else w.sHi

/-- The cross interval with `E s` at the pinned mean. -/
def pinnedCrossLower : ℝ := w.rsLo - productUpper w.rLo w.rHi w.pinnedMean w.pinnedMean

def pinnedCrossUpper : ℝ := w.rsHi - productLower w.rLo w.rHi w.pinnedMean w.pinnedMean

/-- `omittedUpper = 0` pins `t = 0` and `E s`, hence `m = 0`; the stratum is empty when the pinned
cross interval excludes `0`. -/
def PinnedEmpty : Prop := w.omittedUpper = 0 ∧ (0 < w.pinnedCrossLower ∨ w.pinnedCrossUpper < 0)

/-- Rejects a malformed component, an empty omitted interval and an empty pinned stratum, the
emptiness the words show without a variance bound; on the pinned stratum `ΔV = 0`. For
`eps ≥ 0` rejection implies emptiness (`decision_rejected`); the converse is not claimed. -/
def decision (eps : ℝ) : Verdict :=
  open Classical in
  if w.rHi < w.rLo ∨ w.sHi < w.sLo ∨ w.rsHi < w.rsLo ∨ w.ssHi < w.ssLo ∨
      w.omittedUpper < w.omittedLower ∨ w.PinnedEmpty then .rejected
  else if w.omittedUpper = 0 then verdict 0 0 eps
  else verdict w.lower w.upper eps

variable {v : ℝ}

/-- `omittedUpper = 0` pins `E s` to `pinnedMean` and `t` to `0`. -/
theorem omitted_zero_pins (h0 : w.omittedUpper = 0) (henc : w.Encloses er es ers ess)
    (ht : es ^ 2 ≤ ess) : es = w.pinnedMean ∧ ess - es ^ 2 = 0 := by
  have hq := omitted_mem henc ht
  obtain ⟨_, hs, _, hss⟩ := henc
  have hsq := square_mem hs
  have ht0 : ess - es ^ 2 = 0 := le_antisymm (by linarith [hq.2]) (by linarith)
  have hlow : es ^ 2 = squareLower w.sLo w.sHi := by
    unfold omittedUpper at h0
    linarith [hss.2, hsq.1]
  refine ⟨?_, ht0⟩
  obtain ⟨h1, h2⟩ := hs
  unfold pinnedMean
  unfold squareLower at hlow
  split_ifs at hlow ⊢ with ha hb
  · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hlow
  · rw [min_eq_left (by nlinarith)] at hlow
    nlinarith
  · push Not at ha hb
    have hn : w.sHi < 0 := ha hb
    rw [min_eq_right (by nlinarith)] at hlow
    nlinarith

/-- On the pinned stratum every source has `ΔV = 0`. -/
theorem change_zero_of_omittedUpper_zero (h0 : w.omittedUpper = 0)
    (henc : w.Encloses er es ers ess) (src : Admissible v (ess - es ^ 2) (ers - er * es)) :
    2 * (ers - er * es) + (ess - es ^ 2) = 0 := by
  have ht := (omitted_zero_pins h0 henc (by linarith [src.omitted])).2
  rw [src.cross_eq_zero_of_omitted_eq_zero ht, ht]
  ring

theorem pinned_cross_mem (h0 : w.omittedUpper = 0) (henc : w.Encloses er es ers ess)
    (src : Admissible v (ess - es ^ 2) (ers - er * es)) :
    (0 : ℝ) ∈ Icc w.pinnedCrossLower w.pinnedCrossUpper := by
  obtain ⟨hpin, ht⟩ := omitted_zero_pins h0 henc (by linarith [src.omitted])
  have hm := src.cross_eq_zero_of_omitted_eq_zero ht
  obtain ⟨hr, _, hrs, _⟩ := henc
  have hp := product_mem hr (show w.pinnedMean ∈ Icc w.pinnedMean w.pinnedMean from ⟨le_rfl, le_rfl⟩)
  rw [hpin] at hm
  exact ⟨by unfold pinnedCrossLower; linarith [hrs.1, hp.2],
    by unfold pinnedCrossUpper; linarith [hrs.2, hp.1]⟩

theorem decision_eq {eps : ℝ} (h : w.decision eps ≠ .rejected) :
    w.decision eps = if w.omittedUpper = 0 then verdict 0 0 eps else verdict w.lower w.upper eps := by
  unfold decision at h ⊢
  split_ifs at h ⊢ <;> first | exact absurd rfl h | rfl

theorem decision_accept_sound {eps : ℝ} (h : w.decision eps = .accept)
    (henc : w.Encloses er es ers ess) (src : Admissible v (ess - es ^ 2) (ers - er * es)) :
    |2 * (ers - er * es) + (ess - es ^ 2)| ≤ eps := by
  rw [decision_eq (by rw [h]; decide)] at h
  split_ifs at h with h0
  · rw [change_zero_of_omittedUpper_zero h0 henc src]
    exact accept_sound h 0 ⟨le_rfl, le_rfl⟩
  · exact accept_sound h _ (change_mem henc (by linarith [src.omitted]))

theorem decision_violation_sound {eps : ℝ} (h : w.decision eps = .violation)
    (henc : w.Encloses er es ers ess) (src : Admissible v (ess - es ^ 2) (ers - er * es)) :
    eps < |2 * (ers - er * es) + (ess - es ^ 2)| := by
  rw [decision_eq (by rw [h]; decide)] at h
  split_ifs at h with h0
  · rw [change_zero_of_omittedUpper_zero h0 henc src]
    exact violation_sound h 0 ⟨le_rfl, le_rfl⟩
  · exact violation_sound h _ (change_mem henc (by linarith [src.omitted]))

/-- With `eps ≥ 0`, rejection means that no admissible source fits the box. -/
theorem decision_rejected {eps : ℝ} (h : w.decision eps = .rejected) (he : 0 ≤ eps) :
    ¬ ∃ er es ers ess v : ℝ, w.Encloses er es ers ess ∧
      Admissible v (ess - es ^ 2) (ers - er * es) := by
  rintro ⟨er, es, ers, ess, v, henc, src⟩
  have ht : es ^ 2 ≤ ess := by linarith [src.omitted]
  have hm := change_mem henc ht
  have hq := omitted_mem henc ht
  have henc' := henc
  obtain ⟨hr, hs, hrs, hss⟩ := henc
  unfold decision at h
  split_ifs at h with h1 h2
  · rcases h1 with h1 | h1 | h1 | h1 | h1 | ⟨h0, h1⟩
    · linarith [hr.1, hr.2]
    · linarith [hs.1, hs.2]
    · linarith [hrs.1, hrs.2]
    · linarith [hss.1, hss.2]
    · linarith [hq.1, hq.2]
    · have := pinned_cross_mem h0 henc' src
      rcases h1 with h1 | h1 <;> linarith [this.1, this.2]
  · rcases not_wellFormed_iff.mp (verdict_rejected_iff.mp h) with h3 | h3
    · linarith
    · linarith
  · rcases not_wellFormed_iff.mp (verdict_rejected_iff.mp h) with h3 | h3
    · linarith [hm.1, hm.2]
    · linarith

end MomentBox

/-! ### Cauchy-Schwarz cuts: only the upper ends `v_hi`, `t_hi` are sound -/

namespace Admissible

variable {v t m V T : ℝ}

theorem cross_sq_le_upper (h : Admissible v t m) (hv : v ≤ V) (ht : t ≤ T) : m ^ 2 ≤ V * T :=
  h.cauchySchwarz.trans (mul_le_mul hv ht h.omitted (h.retained.trans hv))

theorem abs_cross_le (h : Admissible v t m) (hv : v ≤ V) (ht : t ≤ T) :
    |m| ≤ Real.sqrt (V * T) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (h.cross_sq_le_upper hv ht)

theorem cross_sq_le_retained_upper (h : Admissible v t m) (hv : v ≤ V) : m ^ 2 ≤ V * t :=
  h.cross_sq_le_upper hv le_rfl

theorem omitted_ge (h : Admissible v t m) (hv : v ≤ V) (hV : 0 < V) : m ^ 2 / V ≤ t := by
  rw [div_le_iff₀ hV, mul_comm]
  exact h.cross_sq_le_retained_upper hv

theorem floor_upper (h : Admissible v t m) (hv : v ≤ V) : -V ≤ 2 * m + t := by
  linarith [h.floor]

end Admissible

/-! ### Joint decision (S7, H17), square-root free -/

/-- Sufficient for `-eps ≤ 2 m + t` on every admissible point with `v ≤ V`, `m ≥ mlo`,
`t ≥ tlo`: independent, floor, Cauchy-Schwarz parabola, or the large-`tlo` tangent. -/
def JointLowerAccept (V mlo tlo eps : ℝ) : Prop :=
  -eps ≤ 2 * mlo + tlo ∨ V ≤ eps ∨ (-V ≤ mlo ∧ 0 ≤ mlo ^ 2 + V * (2 * mlo + eps)) ∨
    (V ≤ tlo ∧ 0 ≤ tlo ∧ 4 * V * tlo ≤ (tlo + eps) ^ 2)

/-- Sufficient for `2 m + t ≤ eps`: independent, or the tangent `t_hi + 2 √(V t_hi) ≤ eps`
squared only after the sign `t_hi ≤ eps` is checked. -/
def JointUpperAccept (V mhi thi eps : ℝ) : Prop :=
  2 * mhi + thi ≤ eps ∨ (thi ≤ eps ∧ 4 * V * thi ≤ (eps - thi) ^ 2)

def JointLowViolation (mhi thi eps : ℝ) : Prop := 2 * mhi + thi < -eps

def JointHighViolation (V mlo tlo eps : ℝ) : Prop :=
  eps < 2 * mlo + tlo ∨ (0 < V ∧ -V ≤ mlo ∧ V * eps < mlo ^ 2 + 2 * V * mlo)

section Joint

variable {v t m V mlo mhi tlo thi eps : ℝ}

/-- The Cauchy-Schwarz parabola: `V (2 m + t) ≥ mlo² + 2 V mlo` once `m ≥ mlo ≥ -V`. -/
theorem parabola_bound (h : Admissible v t m) (hv : v ≤ V) (hlo : mlo ≤ m) (hV : -V ≤ mlo) :
    mlo ^ 2 + 2 * V * mlo ≤ V * (2 * m + t) := by
  have hcs := h.cross_sq_le_retained_upper hv
  nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (by linarith : 0 ≤ m + mlo + 2 * V)]

theorem joint_lower_sound (h : Admissible v t m) (hv : v ≤ V) (hm : mlo ≤ m) (ht : tlo ≤ t)
    (he : 0 ≤ eps) (hj : JointLowerAccept V mlo tlo eps) : -eps ≤ 2 * m + t := by
  have hV0 : 0 ≤ V := h.retained.trans hv
  rcases hj with hj | hj | ⟨hV, hq⟩ | ⟨hVt, htlo, hq⟩
  · linarith
  · linarith [h.floor_upper hv]
  · rcases hV0.lt_or_eq with hpos | hzero
    · have hp := parabola_bound h hv hm hV
      by_contra hlt
      push Not at hlt
      nlinarith
    · subst hzero
      linarith [h.floor_upper hv]
  · set a := Real.sqrt V
    have ha : 0 ≤ a := Real.sqrt_nonneg V
    have haa : a ^ 2 = V := Real.sq_sqrt hV0
    have hu0 := Real.sqrt_nonneg tlo
    have hu0u0 : Real.sqrt tlo ^ 2 = tlo := Real.sq_sqrt htlo
    have hu := Real.sqrt_nonneg t
    have huu : Real.sqrt t ^ 2 = t := Real.sq_sqrt h.omitted
    have hu0u : Real.sqrt tlo ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
    have hau0 : a ≤ Real.sqrt tlo := Real.sqrt_le_sqrt hVt
    have htan : 2 * a * Real.sqrt tlo ≤ tlo + eps := by
      have hsq : (2 * a * Real.sqrt tlo) ^ 2 ≤ (tlo + eps) ^ 2 := by
        rw [mul_pow, mul_pow, haa, hu0u0]; linarith
      exact (abs_le_of_sq_le_sq' hsq (by linarith)).2
    have hm' : -(a * Real.sqrt t) ≤ m := by
      have hsq : m ^ 2 ≤ (a * Real.sqrt t) ^ 2 := by
        rw [mul_pow, haa, huu]; exact h.cross_sq_le_retained_upper hv
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg ha hu)).1
    nlinarith [mul_nonneg (sub_nonneg.mpr hu0u)
      (by linarith : 0 ≤ Real.sqrt t + Real.sqrt tlo - 2 * a)]

theorem joint_upper_sound (h : Admissible v t m) (hv : v ≤ V) (hm : m ≤ mhi) (ht : t ≤ thi)
    (hj : JointUpperAccept V mhi thi eps) : 2 * m + t ≤ eps := by
  rcases hj with hj | ⟨h1, h2⟩
  · linarith
  · have hsq : (2 * m) ^ 2 ≤ (eps - thi) ^ 2 := by
      have := h.cross_sq_le_upper hv ht
      nlinarith
    have := (abs_le_of_sq_le_sq' hsq (by linarith)).2
    linarith

theorem joint_low_violation_sound (hm : m ≤ mhi) (ht : t ≤ thi)
    (hj : JointLowViolation mhi thi eps) : 2 * m + t < -eps := by
  unfold JointLowViolation at hj
  linarith

theorem joint_high_violation_sound (h : Admissible v t m) (hv : v ≤ V) (hm : mlo ≤ m)
    (ht : tlo ≤ t) (hj : JointHighViolation V mlo tlo eps) : eps < 2 * m + t := by
  rcases hj with hj | ⟨hV, hlo, hq⟩
  · linarith
  · have hp := parabola_bound h hv hm hlo
    by_contra hle
    push Not at hle
    nlinarith

/-- The parabola bound `2 mlo + max tlo (mlo² / V)` is attained with `v = V`. -/
theorem joint_lower_attained (hV : 0 < V) (htlo : 0 ≤ tlo) :
    Admissible V (max tlo (mlo ^ 2 / V)) mlo := by
  refine ⟨hV.le, le_max_of_le_left htlo, ?_⟩
  have : mlo ^ 2 / V ≤ max tlo (mlo ^ 2 / V) := le_max_right _ _
  rw [div_le_iff₀ hV] at this
  linarith

theorem joint_lower_bound (h : Admissible v t m) (hv : v ≤ V) (hm : mlo ≤ m) (ht : tlo ≤ t)
    (hV : 0 < V) (hlo : -V ≤ mlo) : 2 * mlo + max tlo (mlo ^ 2 / V) ≤ 2 * m + t := by
  rcases le_total tlo (mlo ^ 2 / V) with hle | hle
  · rw [max_eq_right hle]
    have hp := parabola_bound h hv hm hlo
    have hform : 2 * mlo + mlo ^ 2 / V = (mlo ^ 2 + 2 * V * mlo) / V := by field_simp; ring
    rw [hform, div_le_iff₀ hV]
    linarith
  · rw [max_eq_left hle]
    linarith

/-- The box with `v ≤ V` holds no admissible point: `thi < 0`, or `[mlo, mhi]` misses
`[-√(V thi), √(V thi)]`. The checker reads both from its own words, so it must reject them. -/
def JointEmpty (V mlo mhi thi : ℝ) : Prop :=
  thi < 0 ∨ (0 < mlo ∧ V * thi < mlo ^ 2) ∨ (mhi < 0 ∧ V * thi < mhi ^ 2)

/-- Joint verdict on a witness box: `v ≤ V`, `m ∈ [mlo, mhi]`, `t ∈ [tlo, thi]`. Malformed
order and an empty box are rejected before the thresholds. -/
def jointVerdict (V mlo mhi tlo thi eps : ℝ) : Verdict :=
  open Classical in
  if eps < 0 ∨ V < 0 ∨ mhi < mlo ∨ thi < tlo ∨ JointEmpty V mlo mhi thi then .rejected
  else if JointLowerAccept V mlo tlo eps ∧ JointUpperAccept V mhi thi eps then .accept
  else if JointLowViolation mhi thi eps ∨ JointHighViolation V mlo tlo eps then .violation
  else .unresolved

theorem jointVerdict_eq_accept (he : 0 ≤ eps) (hV : 0 ≤ V) (hm : mlo ≤ mhi) (ht : tlo ≤ thi)
    (hthi : 0 ≤ thi) (hlo : mlo ≤ 0 ∨ mlo ^ 2 ≤ V * thi) (hhi : 0 ≤ mhi ∨ mhi ^ 2 ≤ V * thi)
    (hl : JointLowerAccept V mlo tlo eps) (hu : JointUpperAccept V mhi thi eps) :
    jointVerdict V mlo mhi tlo thi eps = .accept := by
  have hne : ¬ JointEmpty V mlo mhi thi := by
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · linarith
    · rcases hlo with h | h <;> linarith
    · rcases hhi with h | h <;> linarith
  unfold jointVerdict
  rw [if_neg (by push Not; exact ⟨he, hV, hm, ht, hne⟩), if_pos ⟨hl, hu⟩]

/-- With well-formed order, rejection means that the box holds no admissible point. -/
theorem jointVerdict_rejected (h : jointVerdict V mlo mhi tlo thi eps = .rejected) (he : 0 ≤ eps)
    (hV : 0 ≤ V) (hm : mlo ≤ mhi) (ht : tlo ≤ thi) :
    ¬ ∃ v t m : ℝ, Admissible v t m ∧ v ≤ V ∧ m ∈ Icc mlo mhi ∧ t ∈ Icc tlo thi := by
  rintro ⟨v, t, m, hadm, hv, hmi, hti⟩
  have hcs := hadm.cross_sq_le_upper hv hti.2
  have t0 := hadm.omitted
  unfold jointVerdict at h
  split_ifs at h with h1
  · rcases h1 with h1 | h1 | h1 | h1 | h1 | ⟨h2, h3⟩ | ⟨h2, h3⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith [hti.2]
    · nlinarith [hmi.1]
    · nlinarith [hmi.2]

/-- A box the verdict does not reject holds the admissible point `(clamp 0, thi)` with `v = V`;
soundness is never vacuous. -/
theorem jointVerdict_nonempty (h : jointVerdict V mlo mhi tlo thi eps ≠ .rejected) :
    ∃ m : ℝ, m ∈ Icc mlo mhi ∧ Admissible V thi m ∧ thi ∈ Icc tlo thi := by
  unfold jointVerdict at h
  split_ifs at h with h1
  · exact absurd rfl h
  all_goals
    push Not at h1
    obtain ⟨_, hV, hm, ht, hne⟩ := h1
    simp only [JointEmpty, not_or, not_and_or, not_lt] at hne
    obtain ⟨hthi, hlo, hhi⟩ := hne
    refine ⟨max mlo (min 0 mhi), ⟨le_max_left _ _, max_le hm (min_le_right _ _)⟩,
      ⟨hV, hthi, ?_⟩, ⟨ht, le_rfl⟩⟩
    rcases le_total mlo 0 with h0 | h0
    · rcases le_total 0 mhi with h2 | h2
      · rw [min_eq_left h2, max_eq_right h0]; nlinarith
      · rw [min_eq_right h2, max_eq_right (by linarith)]
        rcases hhi with h3 | h3
        · nlinarith
        · exact h3
    · rcases lt_or_eq_of_le h0 with h0 | h0
      · rw [max_eq_left (le_trans (min_le_left _ _) h0.le)]
        rcases hlo with h3 | h3
        · linarith
        · exact h3
      · subst h0
        rw [max_eq_left (min_le_left _ _)]
        nlinarith

theorem jointVerdict_accept_sound (hj : jointVerdict V mlo mhi tlo thi eps = .accept)
    (h : Admissible v t m) (hv : v ≤ V) (hm : m ∈ Icc mlo mhi) (ht : t ∈ Icc tlo thi) :
    |2 * m + t| ≤ eps := by
  unfold jointVerdict at hj
  split_ifs at hj with h1 h2
  obtain ⟨hl, hu⟩ := h2
  have he : 0 ≤ eps := by
    push Not at h1
    exact h1.1
  exact abs_le.mpr ⟨joint_lower_sound h hv hm.1 ht.1 he hl, joint_upper_sound h hv hm.2 ht.2 hu⟩

theorem jointVerdict_violation_sound (hj : jointVerdict V mlo mhi tlo thi eps = .violation)
    (h : Admissible v t m) (hv : v ≤ V) (hm : m ∈ Icc mlo mhi) (ht : t ∈ Icc tlo thi) :
    eps < |2 * m + t| := by
  unfold jointVerdict at hj
  split_ifs at hj with h1 h2 h3
  have he : 0 ≤ eps := by
    push Not at h1
    exact h1.1
  rcases h3 with h3 | h3
  · have := joint_low_violation_sound hm.2 ht.2 h3
    rw [abs_of_neg (by linarith)]
    linarith
  · have := joint_high_violation_sound h hv hm.1 ht.1 h3
    rw [abs_of_pos (by linarith)]
    exact this

theorem jointVerdict_guard_core (h : jointVerdict V mlo mhi tlo thi eps ≠ .rejected) :
    0 ≤ eps ∧ 0 ≤ V ∧ mlo ≤ mhi ∧ tlo ≤ thi ∧ ¬ JointEmpty V mlo mhi thi := by
  unfold jointVerdict at h
  split_ifs at h with h1
  · exact absurd rfl h
  all_goals
    push Not at h1
    exact h1

end Joint



end
end Navier.Semantics.FreeSurfaceExposureCovariance

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.mul_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.mul_between

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.product_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.product_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.square_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.square_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Admissible.cross_eq_zero_of_omitted_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Admissible.cross_eq_zero_of_omitted_eq_zero

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Admissible.cross_eq_zero_of_retained_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Admissible.cross_eq_zero_of_retained_eq_zero

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.cross_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.cross_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.omitted_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.omitted_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.change_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.change_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.no_source_of_omittedUpper_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.no_source_of_omittedUpper_neg

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.weights_change_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.weights_change_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.omitted_zero_pins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.omitted_zero_pins

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.change_zero_of_omittedUpper_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.change_zero_of_omittedUpper_zero

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.pinned_cross_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.pinned_cross_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.decision_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.decision_eq

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.decision_accept_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.decision_accept_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.decision_violation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.decision_violation_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.decision_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.MomentBox.decision_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Admissible.cross_sq_le_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Admissible.cross_sq_le_upper

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Admissible.abs_cross_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Admissible.abs_cross_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Admissible.cross_sq_le_retained_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Admissible.cross_sq_le_retained_upper

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Admissible.omitted_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Admissible.omitted_ge

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Admissible.floor_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Admissible.floor_upper

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.parabola_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.parabola_bound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.joint_lower_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.joint_lower_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.joint_upper_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.joint_upper_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.joint_low_violation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.joint_low_violation_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.joint_high_violation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.joint_high_violation_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.joint_lower_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.joint_lower_attained

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.joint_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.joint_lower_bound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.jointVerdict_eq_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.jointVerdict_eq_accept

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.jointVerdict_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.jointVerdict_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.jointVerdict_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.jointVerdict_nonempty

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.jointVerdict_accept_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.jointVerdict_accept_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.jointVerdict_violation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.jointVerdict_violation_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.jointVerdict_guard_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.jointVerdict_guard_core
