import Navier.Semantics.FreeSurfaceExposureCovarianceEnclosure
import Navier.Semantics.FreeSurfaceExposureCovarianceHullRootFree

/-! Ladder D19, one `(m, t)` box under `v ≤ V`, `V > 0`. Closed forms
`jointUpper = t₁ + 2 min(m₁, √(V t₁))` and `jointLower = g(t*)` with
`g(t) = t + 2 max(m₀, -√(V t))`, `t* = clamp(min(V, m₀²/V), t_f, t₁)`, `t_f = jointFloor` a
lower bound on the `t` of every admissible point. When the box holds an admissible point
(`m₀ ≤ m₁`, `t_f ≤ t₁`), they are the least and greatest values of `2 m + t` there, both
attained (`joint_exact`). Root-free forms of the closed forms: `jointUpper ≤ eps` is
`JointUpperAccept`, `jointUpper < -eps` is `JointLowViolation` for `eps ≥ 0`, `t₁ ≥ 0`, and
`e ≤ jointLower`, `e < jointLower` are one comparison at `t*` each. -/

namespace Navier.Semantics.FreeSurfaceExposureCovarianceHull

open Set FreeSurfaceExposureCovariance

set_option autoImplicit false

noncomputable section

/-- A point of the box `[m₀, m₁] × [t₀, t₁]` admissible with some `v ≤ V`. -/
def JointPoint (V mlo mhi tlo thi m t : ℝ) : Prop :=
  m ∈ Icc mlo mhi ∧ t ∈ Icc tlo thi ∧ ∃ v, Admissible v t m ∧ v ≤ V

/-- Closed form; the greatest value of `2 m + t` on the box under `joint_exact`. -/
def jointUpper (V mhi thi : ℝ) : ℝ := thi + 2 * min mhi (Real.sqrt (V * thi))

/-- A lower bound on the `t` of every admissible point (`jointFloor_le`): `t₀`, `0`, and the
Cauchy-Schwarz floors of `m₀ > 0`, `m₁ < 0`. `t_f ≤ t₁` is the floor comparison
(`jointFloor_le_iff`); it does not test `m₀ ≤ m₁`. For `0 < V`, feasibility is the comparison
together with `m₀ ≤ m₁`. At `V = 0` the divisions are `0` and the comparison says nothing:
`V = 0`, `m₀ = m₁ = 1`, `t₀ = 0`, `t₁ = 1` passes on an empty box, since `V = 0` forces `m = 0`. -/
def jointFloor (V mlo mhi tlo : ℝ) : ℝ :=
  max (max tlo 0) (max (max mlo 0 ^ 2 / V) (min mhi 0 ^ 2 / V))

/-- `min(V, m₀²/V)`. `g` is nondecreasing on `[jointTurn, ∞)` (`jointG_monotone`); for
`m₀ ≤ 0` it is nonincreasing on `[0, jointTurn]` (`jointG_antitone`), so `jointTurn` then
minimizes `g` on `t ≥ 0`. For `m₀ > 0` it does not; `t_f ≥ m₀²/V ≥ jointTurn` keeps
`jointStar` right. -/
def jointTurn (V mlo : ℝ) : ℝ := min V (mlo ^ 2 / V)

def jointStar (V mlo mhi tlo thi : ℝ) : ℝ :=
  max (jointFloor V mlo mhi tlo) (min (jointTurn V mlo) thi)

def jointG (V mlo t : ℝ) : ℝ := t + 2 * max mlo (-Real.sqrt (V * t))

/-- Closed form; the least value of `2 m + t` on the box under `joint_exact`. -/
def jointLower (V mlo mhi tlo thi : ℝ) : ℝ := jointG V mlo (jointStar V mlo mhi tlo thi)

section Joint

variable {V mlo mhi tlo thi m t : ℝ}

theorem jointPoint_iff (hV : 0 ≤ V) :
    JointPoint V mlo mhi tlo thi m t ↔
      m ∈ Icc mlo mhi ∧ t ∈ Icc tlo thi ∧ 0 ≤ t ∧ m ^ 2 ≤ V * t := by
  constructor
  · rintro ⟨hm, ht, v, hadm, hv⟩
    exact ⟨hm, ht, hadm.omitted, hadm.cross_sq_le_retained_upper hv⟩
  · rintro ⟨hm, ht, h0, hcs⟩
    exact ⟨hm, ht, V, ⟨hV, h0, hcs⟩, le_rfl⟩

theorem sqrt_mul_split (hV : 0 ≤ V) (t : ℝ) : Real.sqrt (V * t) = Real.sqrt V * Real.sqrt t :=
  Real.sqrt_mul hV t

theorem jointFloor_le (hV : 0 < V) (h : JointPoint V mlo mhi tlo thi m t) :
    jointFloor V mlo mhi tlo ≤ t := by
  obtain ⟨hm, ht, h0, hcs⟩ := (jointPoint_iff hV.le).mp h
  refine max_le (max_le ht.1 h0) (max_le ?_ ?_)
  · rw [div_le_iff₀ hV]
    rcases le_total mlo 0 with h1 | h1
    · rw [max_eq_right h1]; nlinarith
    · rw [max_eq_left h1]; nlinarith [hm.1]
  · rw [div_le_iff₀ hV]
    rcases le_total mhi 0 with h1 | h1
    · rw [min_eq_left h1]; nlinarith [hm.2]
    · rw [min_eq_right h1]; nlinarith

theorem jointG_le_change (hm : mlo ≤ m) (hcs : m ^ 2 ≤ V * t) :
    jointG V mlo t ≤ 2 * m + t := by
  have : -Real.sqrt (V * t) ≤ m := Real.neg_sqrt_le_of_sq_le hcs
  unfold jointG
  linarith [max_le hm this]

theorem jointG_eq_max (V mlo t : ℝ) :
    jointG V mlo t = max (t + 2 * mlo) (t - 2 * Real.sqrt (V * t)) := by
  unfold jointG
  rcases le_total mlo (-Real.sqrt (V * t)) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h, max_eq_left (by linarith)]

/-- `g` falls on `[0, τ]` where `-√(V t) ≥ m₀` and `t ≤ V`. -/
theorem jointG_antitone (hV : 0 < V) {t1 t2 : ℝ} (h1 : 0 ≤ t1) (h12 : t1 ≤ t2) (h2V : t2 ≤ V)
    (hlo : mlo ≤ -Real.sqrt (V * t2)) : jointG V mlo t2 ≤ jointG V mlo t1 := by
  have hlo1 : mlo ≤ -Real.sqrt (V * t1) := by
    have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h12 hV.le)
    linarith
  unfold jointG
  rw [max_eq_right hlo, max_eq_right hlo1, sqrt_mul_split hV.le, sqrt_mul_split hV.le]
  set r := Real.sqrt V
  set s1 := Real.sqrt t1
  set s2 := Real.sqrt t2
  have hs1 : s1 ^ 2 = t1 := Real.sq_sqrt h1
  have hs2 : s2 ^ 2 = t2 := Real.sq_sqrt (h1.trans h12)
  have hs12 : s1 ≤ s2 := Real.sqrt_le_sqrt h12
  have hs2r : s2 ≤ r := Real.sqrt_le_sqrt h2V
  have h0 : 0 ≤ s1 := Real.sqrt_nonneg _
  nlinarith [mul_nonneg (sub_nonneg.mpr hs12) (by linarith : 0 ≤ 2 * r - s1 - s2)]

/-- `g` rises on `[τ, ∞)`. -/
theorem jointG_monotone (hV : 0 < V) {t1 t2 : ℝ} (h1 : jointTurn V mlo ≤ t1) (h12 : t1 ≤ t2)
    (h0 : 0 ≤ t1) : jointG V mlo t1 ≤ jointG V mlo t2 := by
  rcases le_or_gt V t1 with hVt | hVt
  · have hsq : t1 - 2 * Real.sqrt (V * t1) ≤ t2 - 2 * Real.sqrt (V * t2) := by
      rw [sqrt_mul_split hV.le, sqrt_mul_split hV.le]
      set r := Real.sqrt V
      have hs1 : Real.sqrt t1 ^ 2 = t1 := Real.sq_sqrt h0
      have hs2 : Real.sqrt t2 ^ 2 = t2 := Real.sq_sqrt (h0.trans h12)
      have hs12 : Real.sqrt t1 ≤ Real.sqrt t2 := Real.sqrt_le_sqrt h12
      have hrs : r ≤ Real.sqrt t1 := Real.sqrt_le_sqrt hVt
      nlinarith [mul_nonneg (sub_nonneg.mpr hs12)
        (by linarith : 0 ≤ Real.sqrt t1 + Real.sqrt t2 - 2 * r)]
    rw [jointG_eq_max, jointG_eq_max]
    exact max_le_max (by linarith) hsq
  · have hturn : mlo ^ 2 / V ≤ t1 := by
      unfold jointTurn at h1
      rcases min_choice V (mlo ^ 2 / V) with h | h
      · rw [h] at h1; linarith
      · rwa [h] at h1
    have hcs : mlo ^ 2 ≤ V * t1 := by rw [div_le_iff₀ hV] at hturn; linarith
    have habs : |mlo| ≤ Real.sqrt (V * t1) := Real.abs_le_sqrt hcs
    have hlo : -Real.sqrt (V * t1) ≤ mlo := by linarith [neg_abs_le mlo]
    unfold jointG
    rw [max_eq_left hlo]
    linarith [le_max_left mlo (-Real.sqrt (V * t2))]

theorem jointStar_mem (hF : jointFloor V mlo mhi tlo ≤ thi) :
    jointStar V mlo mhi tlo thi ∈ Icc (jointFloor V mlo mhi tlo) thi :=
  ⟨le_max_left _ _, max_le hF (min_le_right _ _)⟩

/-- `g(t*)` is the least value of `g` on `[t_f, t₁]`. -/
theorem jointG_star_le (hV : 0 < V) (hF : jointFloor V mlo mhi tlo ≤ thi)
    (ht : t ∈ Icc (jointFloor V mlo mhi tlo) thi) :
    jointG V mlo (jointStar V mlo mhi tlo thi) ≤ jointG V mlo t := by
  set tf := jointFloor V mlo mhi tlo
  set τ := jointTurn V mlo
  have hstar : jointStar V mlo mhi tlo thi = max tf (min τ thi) := rfl
  have htf0 : 0 ≤ tf := (le_max_right tlo 0).trans (le_max_left _ _)
  rcases le_or_gt τ t with hτt | hτt
  · have h1 : τ ≤ jointStar V mlo mhi tlo thi := by
      rw [hstar]
      rcases le_total tf τ with h | h
      · rw [min_eq_left (hτt.trans ht.2)]; exact le_max_right _ _
      · exact h.trans (le_max_left _ _)
    have h2 : jointStar V mlo mhi tlo thi ≤ t := by
      rw [hstar]; exact max_le ht.1 ((min_le_left _ _).trans hτt)
    exact jointG_monotone hV h1 h2 (htf0.trans (jointStar_mem hF).1)
  · have hmlo : mlo ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have : mlo ^ 2 / V ≤ tf :=
        (by rw [max_eq_left hpos.le] : max mlo 0 ^ 2 / V = mlo ^ 2 / V) ▸
          ((le_max_left _ _).trans (le_max_right _ _))
      have : τ ≤ tf := (min_le_right _ _).trans this
      linarith [ht.1]
    have h1 : t ≤ jointStar V mlo mhi tlo thi := by
      rw [hstar]; exact le_max_of_le_right (le_min hτt.le ht.2)
    have h2 : jointStar V mlo mhi tlo thi ≤ τ := by
      rw [hstar]; exact max_le (ht.1.trans hτt.le) (min_le_left _ _)
    have h2V : jointStar V mlo mhi tlo thi ≤ V := h2.trans (min_le_left _ _)
    have hlo : mlo ≤ -Real.sqrt (V * jointStar V mlo mhi tlo thi) := by
      have hle : V * jointStar V mlo mhi tlo thi ≤ mlo ^ 2 := by
        have := h2.trans (min_le_right V (mlo ^ 2 / V))
        rw [le_div_iff₀ hV] at this; linarith
      have := Real.sqrt_le_sqrt hle
      rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hmlo] at this
      linarith
    exact jointG_antitone hV (htf0.trans ht.1) h1 h2V hlo

theorem jointLower_le (hV : 0 < V) (h : JointPoint V mlo mhi tlo thi m t) :
    jointLower V mlo mhi tlo thi ≤ 2 * m + t := by
  have hF := jointFloor_le hV h
  obtain ⟨hm, ht, h0, hcs⟩ := (jointPoint_iff hV.le).mp h
  exact (jointG_star_le hV (hF.trans ht.2) ⟨hF, ht.2⟩).trans (jointG_le_change hm.1 hcs)

theorem jointLower_attained (hV : 0 < V) (hm : mlo ≤ mhi) (hF : jointFloor V mlo mhi tlo ≤ thi) :
    ∃ m t, JointPoint V mlo mhi tlo thi m t ∧ 2 * m + t = jointLower V mlo mhi tlo thi := by
  set ts := jointStar V mlo mhi tlo thi
  have hts := jointStar_mem hF
  have hfl : jointFloor V mlo mhi tlo ≤ ts := hts.1
  have h0 : 0 ≤ ts := ((le_max_right tlo 0).trans (le_max_left _ _)).trans hfl
  have htlo : tlo ≤ ts := ((le_max_left tlo 0).trans (le_max_left _ _)).trans hfl
  set r := Real.sqrt (V * ts)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = V * ts := Real.sq_sqrt (mul_nonneg hV.le h0)
  have hlo : mlo ≤ r := by
    rcases le_total mlo 0 with h | h
    · linarith
    · have : max mlo 0 ^ 2 / V ≤ ts := ((le_max_left _ _).trans (le_max_right _ _)).trans hfl
      rw [max_eq_left h, div_le_iff₀ hV] at this
      exact Real.le_sqrt_of_sq_le (by linarith)
  have hhi : -r ≤ mhi := by
    rcases le_total 0 mhi with h | h
    · linarith
    · have : min mhi 0 ^ 2 / V ≤ ts := ((le_max_right _ _).trans (le_max_right _ _)).trans hfl
      rw [min_eq_left h, div_le_iff₀ hV] at this
      exact Real.neg_sqrt_le_of_sq_le (by linarith)
  refine ⟨max mlo (-r), ts, (jointPoint_iff hV.le).mpr ⟨⟨le_max_left _ _, max_le hm hhi⟩,
    ⟨htlo, hts.2⟩, h0, ?_⟩, by unfold jointLower jointG; ring⟩
  rw [← hrr]
  have h1 : -r ≤ max mlo (-r) := le_max_right _ _
  have h2 : max mlo (-r) ≤ r := max_le hlo (by linarith)
  nlinarith

theorem jointUpper_ge (hV : 0 ≤ V) (h : JointPoint V mlo mhi tlo thi m t) :
    2 * m + t ≤ jointUpper V mhi thi := by
  obtain ⟨hm, ht, h0, hcs⟩ := (jointPoint_iff hV).mp h
  have h1 : m ≤ Real.sqrt (V * t) := Real.le_sqrt_of_sq_le hcs
  have h2 : Real.sqrt (V * t) ≤ Real.sqrt (V * thi) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht.2 hV)
  unfold jointUpper
  linarith [le_min hm.2 (h1.trans h2), ht.2]

theorem jointUpper_attained (hV : 0 < V) (hm : mlo ≤ mhi) (hF : jointFloor V mlo mhi tlo ≤ thi) :
    ∃ m t, JointPoint V mlo mhi tlo thi m t ∧ 2 * m + t = jointUpper V mhi thi := by
  have h0 : 0 ≤ thi := ((le_max_right tlo 0).trans (le_max_left _ _)).trans hF
  have htlo : tlo ≤ thi := ((le_max_left tlo 0).trans (le_max_left _ _)).trans hF
  set r := Real.sqrt (V * thi)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = V * thi := Real.sq_sqrt (mul_nonneg hV.le h0)
  have hlo : mlo ≤ r := by
    rcases le_total mlo 0 with h | h
    · linarith
    · have : max mlo 0 ^ 2 / V ≤ thi := ((le_max_left _ _).trans (le_max_right _ _)).trans hF
      rw [max_eq_left h, div_le_iff₀ hV] at this
      exact Real.le_sqrt_of_sq_le (by linarith)
  have hhi : -r ≤ mhi := by
    rcases le_total 0 mhi with h | h
    · linarith
    · have : min mhi 0 ^ 2 / V ≤ thi := ((le_max_right _ _).trans (le_max_right _ _)).trans hF
      rw [min_eq_left h, div_le_iff₀ hV] at this
      exact Real.neg_sqrt_le_of_sq_le (by linarith)
  refine ⟨min mhi r, thi, (jointPoint_iff hV.le).mpr ⟨⟨le_min hm hlo, min_le_left _ _⟩,
    ⟨htlo, le_rfl⟩, h0, ?_⟩, by unfold jointUpper; ring⟩
  rw [← hrr]
  have h1 : -r ≤ min mhi r := le_min hhi (by linarith)
  have h2 : min mhi r ≤ r := min_le_right _ _
  nlinarith

/-- The floor comparison in root-free words: `t_f ≤ t₁` is order of the omitted bounds plus
`¬ JointEmpty`. It does not test `mlo ≤ mhi`: with `V = 1`, `mlo = 1`, `mhi = -1`, `tlo = 0`,
`thi = 1` it holds on an empty box. For `0 < V`, which this theorem assumes, feasibility is this
comparison together with `mlo ≤ mhi`, as the attainment theorems require. The statement is not
claimed at `V = 0`. -/
theorem jointFloor_le_iff (hV : 0 < V) :
    jointFloor V mlo mhi tlo ≤ thi ↔ tlo ≤ thi ∧ ¬ JointEmpty V mlo mhi thi := by
  simp only [jointFloor, max_le_iff, JointEmpty, not_or, not_and_or, not_lt, div_le_iff₀ hV]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · rcases le_total mlo 0 with h | h
      · exact Or.inl h
      · rw [max_eq_left h] at h3; exact Or.inr (by linarith)
    · rcases le_total 0 mhi with h | h
      · exact Or.inl h
      · rw [min_eq_left h] at h4; exact Or.inr (by linarith)
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, h2⟩, ?_, ?_⟩
    · rcases h3 with h3 | h3
      · rw [max_eq_right h3]; nlinarith
      · rcases le_total mlo 0 with h | h
        · rw [max_eq_right h]; nlinarith
        · rw [max_eq_left h]; linarith
    · rcases h4 with h4 | h4
      · rw [min_eq_right h4]; nlinarith
      · rcases le_total 0 mhi with h | h
        · rw [min_eq_right h]; nlinarith
        · rw [min_eq_left h]; linarith

/-- H17: on a box holding an admissible point, `2 m + t` has least value `jointLower` and
greatest value `jointUpper`. -/
theorem joint_exact (hV : 0 < V) (hm : mlo ≤ mhi) (hF : jointFloor V mlo mhi tlo ≤ thi) :
    IsLeast {x | ∃ m t, JointPoint V mlo mhi tlo thi m t ∧ 2 * m + t = x}
        (jointLower V mlo mhi tlo thi) ∧
      IsGreatest {x | ∃ m t, JointPoint V mlo mhi tlo thi m t ∧ 2 * m + t = x}
        (jointUpper V mhi thi) := by
  refine ⟨⟨jointLower_attained hV hm hF, ?_⟩, ⟨jointUpper_attained hV hm hF, ?_⟩⟩
  · rintro _ ⟨m, t, h, rfl⟩; exact jointLower_le hV h
  · rintro _ ⟨m, t, h, rfl⟩; exact jointUpper_ge hV.le h

/-! ### Root-free thresholds -/

/-- `jointUpper ≤ eps` is exactly the existing `JointUpperAccept`. -/
theorem jointUpper_le_iff {eps : ℝ} :
    jointUpper V mhi thi ≤ eps ↔ JointUpperAccept V mhi thi eps := by
  have hs : thi + 2 * Real.sqrt (V * thi) ≤ eps ↔ thi ≤ eps ∧ 4 * V * thi ≤ (eps - thi) ^ 2 := by
    rw [show thi + 2 * Real.sqrt (V * thi) = thi + 2 * 1 * Real.sqrt (V * thi) by ring, surdLe_iff]
    simp only [SurdLe, zero_le_one, true_implies, one_pow, mul_one, not_lt.mpr zero_le_one,
      false_implies, and_true]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  unfold jointUpper JointUpperAccept
  rw [← hs]
  constructor
  · intro h
    rcases min_choice mhi (Real.sqrt (V * thi)) with e | e <;> rw [e] at h
    · exact Or.inl (by linarith)
    · exact Or.inr h
  · rintro (h | h)
    · linarith [min_le_left mhi (Real.sqrt (V * thi))]
    · linarith [min_le_right mhi (Real.sqrt (V * thi))]

/-- `jointUpper < -eps` is exactly the existing `JointLowViolation` once `eps ≥ 0`. -/
theorem jointUpper_lt_iff (hthi : 0 ≤ thi) {eps : ℝ} (he : 0 ≤ eps) :
    jointUpper V mhi thi < -eps ↔ JointLowViolation mhi thi eps := by
  unfold jointUpper JointLowViolation
  constructor
  · intro h
    rcases min_choice mhi (Real.sqrt (V * thi)) with e | e <;> rw [e] at h
    · linarith
    · linarith [Real.sqrt_nonneg (V * thi)]
  · intro h
    linarith [min_le_left mhi (Real.sqrt (V * thi))]

/-- `e ≤ g(t)`, root-free (`le_jointG_iff`); at `t = t*` it is `e ≤ jointLower`. -/
def JointLowerGe (V mlo ts e : ℝ) : Prop :=
  e ≤ ts + 2 * mlo ∨ (e ≤ ts ∧ 4 * V * ts ≤ (ts - e) ^ 2)

/-- `e < g(t)`, root-free (`lt_jointG_iff`); at `t = t*` it is `e < jointLower`. -/
def JointLowerGt (V mlo ts e : ℝ) : Prop :=
  e < ts + 2 * mlo ∨ (e < ts ∧ 4 * V * ts < (ts - e) ^ 2)

theorem le_jointG_iff {t e : ℝ} : e ≤ jointG V mlo t ↔ JointLowerGe V mlo t e := by
  rw [jointG_eq_max, le_max_iff]
  have : e ≤ t - 2 * Real.sqrt (V * t) ↔ e ≤ t ∧ 4 * V * t ≤ (t - e) ^ 2 := by
    rw [show (e ≤ t - 2 * Real.sqrt (V * t)) ↔ e + 2 * 1 * Real.sqrt (V * t) ≤ t from
      ⟨fun h => by linarith, fun h => by linarith⟩, surdLe_iff]
    simp only [SurdLe, zero_le_one, true_implies, one_pow, mul_one, not_lt.mpr zero_le_one,
      false_implies, and_true]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [this]; rfl

theorem lt_jointG_iff {t e : ℝ} : e < jointG V mlo t ↔ JointLowerGt V mlo t e := by
  rw [jointG_eq_max, lt_max_iff]
  have : e < t - 2 * Real.sqrt (V * t) ↔ e < t ∧ 4 * V * t < (t - e) ^ 2 := by
    rw [show (e < t - 2 * Real.sqrt (V * t)) ↔ e + 2 * 1 * Real.sqrt (V * t) < t from
      ⟨fun h => by linarith, fun h => by linarith⟩, surdLt_iff]
    simp only [SurdLt, zero_le_one, true_implies, one_pow, mul_one, not_lt.mpr zero_le_one,
      false_implies, and_true]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [this]; rfl

/-- D19: `e ≤ jointLower`, root-free through `t*`. `jointLower` is the least value of the
box under the hypotheses of `joint_exact`. -/
theorem le_jointLower_iff {e : ℝ} :
    e ≤ jointLower V mlo mhi tlo thi ↔ JointLowerGe V mlo (jointStar V mlo mhi tlo thi) e :=
  le_jointG_iff

/-- D19: `e < jointLower`, root-free through `t*`, under the same reading. -/
theorem lt_jointLower_iff {e : ℝ} :
    e < jointLower V mlo mhi tlo thi ↔ JointLowerGt V mlo (jointStar V mlo mhi tlo thi) e :=
  lt_jointG_iff

/-- The existing sufficient tests imply the closed-form ones on a box with an admissible
point. -/
theorem jointLowerAccept_exact (hV : 0 < V) (hm : mlo ≤ mhi) (hF : jointFloor V mlo mhi tlo ≤ thi)
    {eps : ℝ} (he : 0 ≤ eps) (h : JointLowerAccept V mlo tlo eps) :
    -eps ≤ jointLower V mlo mhi tlo thi := by
  obtain ⟨m, t, ⟨hmm, htt, v, hadm, hv⟩, e⟩ := jointLower_attained hV hm hF
  rw [← e]
  exact joint_lower_sound hadm hv hmm.1 htt.1 he h

theorem jointHighViolation_exact (hV : 0 < V) (hm : mlo ≤ mhi)
    (hF : jointFloor V mlo mhi tlo ≤ thi) {eps : ℝ} (h : JointHighViolation V mlo tlo eps) :
    eps < jointLower V mlo mhi tlo thi := by
  obtain ⟨m, t, ⟨hmm, htt, v, hadm, hv⟩, e⟩ := jointLower_attained hV hm hF
  rw [← e]
  exact joint_high_violation_sound hadm hv hmm.1 htt.1 h

end Joint

end
end Navier.Semantics.FreeSurfaceExposureCovarianceHull

-- axiom guards (generated)

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointPoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointPoint_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.sqrt_mul_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.sqrt_mul_split

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointFloor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointFloor_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointG_le_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointG_le_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointG_eq_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointG_eq_max

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointG_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointG_antitone

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointG_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointG_monotone

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointStar_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointStar_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointG_star_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointG_star_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointLower_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointLower_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointLower_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointLower_attained

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointUpper_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointUpper_ge

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointUpper_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointUpper_attained

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointFloor_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointFloor_le_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.joint_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.joint_exact

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointUpper_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointUpper_le_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointUpper_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointUpper_lt_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.le_jointG_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.le_jointG_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.lt_jointG_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.lt_jointG_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.le_jointLower_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.le_jointLower_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.lt_jointLower_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.lt_jointLower_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointLowerAccept_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointLowerAccept_exact

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointHighViolation_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.jointHighViolation_exact
