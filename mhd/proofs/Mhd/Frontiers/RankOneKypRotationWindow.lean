import Mhd.Frontiers.RankOneKypRotationBracket

/-! Eliminate the two free cross terms at fixed positive Y. -/

namespace Mhd.RankOneKypRotation

open RankOneKypSparseLift

noncomputable section

/-- Reversed endpoints encode the empty interval. -/
structure Window where
  lo : ℝ
  hi : ℝ

namespace Window

def Has (w : Window) (x : ℝ) : Prop := w.lo ≤ x ∧ x ≤ w.hi

def inter (w v : Window) : Window := ⟨max w.lo v.lo, min w.hi v.hi⟩

theorem inter_iff (w v : Window) (x : ℝ) : (w.inter v).Has x ↔ w.Has x ∧ v.Has x := by
  simp only [Has, inter, max_le_iff, le_min_iff]
  tauto

/-- A vanishing pivot gives a singleton if the other pivot is nonnegative. -/
def schur (m : Block) (r q : ℝ) : Window :=
  let γ := 15 / 4 / q
  let a := m.d₁ - γ * m.u ^ 2
  let b := m.d₂ - γ * m.v ^ 2
  let c := γ * m.u * m.v
  let rad := Real.sqrt (a * b)
  if 0 ≤ a ∧ 0 ≤ b then ⟨(c - rad) / (2 * r), (c + rad) / (2 * r)⟩
  else ⟨1, 0⟩

theorem schur_iff (m : Block) {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (u : ℝ) :
    (schur m r q).Has u ↔ (({m with off := 2 * r * u} : Block).matrix q).PosSemidef := by
  rw [Block.matrix_psd_iff _ hq, Block.passes_iff]
  simp only [schur, Has]
  split
  · rename_i h
    rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity),
      and_iff_right h.1, and_iff_right h.2, sub_nonneg, ← sq_abs (2 * r * u - _),
      ← Real.le_sqrt (abs_nonneg _) (mul_nonneg h.1 h.2), abs_le]
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
  · rename_i h
    constructor
    · rintro ⟨hl, hu⟩
      linarith
    · rintro ⟨ha, hb, _⟩
      exact (h ⟨ha, hb⟩).elim

end Window

/-- Fix the storage coordinates Z,V,Y and the two products P,B. -/
structure Fiber where
  Z : ℝ
  V : ℝ
  Y : ℝ
  P : ℝ
  B : ℝ

namespace Fiber

variable (f : Fiber)

def slice (h k : ℝ) : Slice := ⟨f.Z, f.V, f.P, f.B, h, k⟩

structure Valid : Prop where
  chart : (f.slice 0 0).Valid
  pos : 0 < f.Y

def hWindow (ρ q : ℝ) : Window :=
  let m := (f.slice 0 0).block14 f.Y
  (Window.schur (m 1) 1 q).inter (Window.schur (m ρ) ρ q)

def kWindow (ρ q : ℝ) : Window :=
  let m := (f.slice 0 0).block23 f.Y
  (Window.schur (m 1) 1 q).inter (Window.schur (m ρ) ρ q)

def H (a : ℝ) := f.B / f.Y * f.Z - a * f.V - f.Y
def K (a : ℝ) := a * f.Z - f.B / f.Y * f.V - f.P / a

/-- Positive inverse of K. No division by the transverse coordinate. -/
def rotation (k : ℝ) :=
  let t := k + f.B / f.Y * f.V
  (t + Real.sqrt (t ^ 2 + 4 * f.Z * f.P)) / (2 * f.Z)

/-- Intersect the image of the K window with the H window. -/
def passes (ρ q : ℝ) : Prop :=
  let u := f.hWindow ρ q
  let v := f.kWindow ρ q
  let l := f.H (f.rotation v.lo)
  let r := f.H (f.rotation v.hi)
  v.lo ≤ v.hi ∧ max u.lo (min l r) ≤ min u.hi (max l r)

variable {f} {ρ q h k a b : ℝ}

theorem windows_iff (f : Fiber) (hr : 0 < ρ) (hq : 0 < q) (h k : ℝ) :
    (f.hWindow ρ q).Has h ∧ (f.kWindow ρ q).Has k ↔
      (f.slice h k).admissible f.Y ρ q := by
  unfold hWindow kWindow
  simp only [Window.inter_iff, Window.schur_iff _ zero_lt_one hq, Window.schur_iff _ hr hq,
    Slice.admissible, Slice.lifted, Slice.block14, Slice.block23, slice]
  tauto

theorem Valid.inverse (hf : f.Valid) (k : ℝ) :
    0 < f.rotation k ∧ f.K (f.rotation k) = k := by
  have hz : 0 < f.Z := hf.chart.z
  have hp : 0 < f.P := hf.chart.left
  let t := k + f.B / f.Y * f.V
  have hd : 0 < 4 * f.Z * f.P := by positivity
  have he := Real.sq_sqrt (show 0 ≤ t ^ 2 + 4 * f.Z * f.P by positivity)
  have ha : 0 < f.rotation k := by
    apply div_pos _ (by positivity)
    change 0 < t + Real.sqrt _
    by_contra! h
    have hn := Real.sqrt_nonneg (t ^ 2 + 4 * f.Z * f.P)
    linarith only [he, hd, mul_self_le_mul_self hn (show Real.sqrt _ ≤ -t by linarith)]
  refine ⟨ha, ?_⟩
  have hh : f.rotation k * (f.rotation k * f.Z - t) = f.P := by
    unfold rotation
    dsimp only [t] at he ⊢
    rw [div_mul_eq_mul_div] at he
    field_simp
    linarith only [he]
  unfold K
  rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_div_iff ha.ne']
  unfold t at hh
  linarith only [hh]

theorem Valid.order (hf : f.Valid) (ha : 0 < a) (hb : 0 < b) :
    f.K a ≤ f.K b ↔ a ≤ b := by
  have hz : 0 < f.Z := hf.chart.z
  have hp : 0 < f.P := hf.chart.left
  unfold K
  constructor
  · intro h
    by_contra! hba
    linarith only [h, mul_lt_mul_of_pos_right hba hz, div_le_div_of_nonneg_left hp.le hb hba.le]
  · intro h
    exact sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_right h hz.le) le_rfl)
      (div_le_div_of_nonneg_left hp.le ha h)

private theorem compatible_iff (hf : f.Valid) :
    (∃ x, (f.slice h k).Compatible x f.Y) ↔ ∃ a, 0 < a ∧ f.H a = h ∧ f.K a = k := by
  constructor
  · rintro ⟨x, hc⟩
    have hs : (f.slice h k).Valid := ⟨hf.chart.transverse, hf.chart.left, hf.chart.right⟩
    obtain ⟨a, b, ha, _, he⟩ := hc.recover hs
    have hp : a * x = f.P := congrArg Slice.P he
    have hb : -(b * -f.Y) = f.B := congrArg Slice.B he
    have heh : b * f.Z - a * f.V + -f.Y = h := congrArg Slice.H he
    have hek : a * f.Z - b * f.V - x = k := congrArg Slice.K he
    have hb' : f.B / f.Y = b := by rw [← hb, mul_neg, neg_neg, mul_div_cancel_right₀ _ hf.pos.ne']
    refine ⟨a, ha, ?_, ?_⟩
    · rw [H, hb', sub_eq_add_neg _ f.Y]
      exact heh
    · rw [K, hb', ← hp, mul_div_cancel_left₀ _ ha.ne']
      exact hek
  · rintro ⟨a, ha, rfl, rfl⟩
    let w : ScaledStorage := ⟨f.P / a, f.Z, f.V, -f.Y⟩
    have hx : 0 < w.X := div_pos hf.chart.left ha
    have ht : w.T < 0 := neg_neg_of_pos hf.pos
    have hc := Slice.encode_compatible (a := a) (b := f.B / f.Y) hx ht
    simp only [Slice.encode, w, neg_neg, mul_div_cancel₀ _ ha.ne', mul_neg,
      div_mul_cancel₀ _ hf.pos.ne'] at hc
    exact ⟨_, by simpa only [H, K, slice, sub_eq_add_neg] using hc⟩

private theorem interval_iff (hf : f.Valid) {u v : Window} :
    (∃ a, 0 < a ∧ u.Has (f.H a) ∧ v.Has (f.K a)) ↔
      v.lo ≤ v.hi ∧ max u.lo (min (f.H (f.rotation v.lo)) (f.H (f.rotation v.hi))) ≤
        min u.hi (max (f.H (f.rotation v.lo)) (f.H (f.rotation v.hi))) := by
  obtain ⟨hl, el⟩ := hf.inverse v.lo
  obtain ⟨hr, er⟩ := hf.inverse v.hi
  have ord {a : ℝ} (ha : 0 < a) :
      v.Has (f.K a) ↔ a ∈ Set.Icc (f.rotation v.lo) (f.rotation v.hi) := by
    simp only [Window.Has, Set.mem_Icc, ← hf.order hl ha, ← hf.order ha hr, el, er]
  constructor
  · rintro ⟨a, ha, ⟨hu, hw⟩, hv⟩
    refine ⟨hv.1.trans hv.2, ?_⟩
    obtain ⟨h₁, h₂⟩ := (ord ha).mp hv
    have hmem : f.H a ∈ Set.uIcc (f.H (f.rotation v.lo)) (f.H (f.rotation v.hi)) := by
      rw [Set.mem_uIcc]
      unfold H
      rcases le_total 0 f.V with h | h
      · exact .inr ⟨by linarith only [mul_le_mul_of_nonneg_right h₂ h],
          by linarith only [mul_le_mul_of_nonneg_right h₁ h]⟩
      · exact .inl ⟨by linarith only [mul_le_mul_of_nonpos_right h₁ h],
          by linarith only [mul_le_mul_of_nonpos_right h₂ h]⟩
    exact (max_le hu hmem.1).trans (le_min hw hmem.2)
  · rintro ⟨hv, he⟩
    have hab := (hf.order hl hr).mp (by rwa [el, er])
    let w := max u.lo (min (f.H (f.rotation v.lo)) (f.H (f.rotation v.hi)))
    have hw : u.Has w := ⟨le_max_left .., he.trans (min_le_left ..)⟩
    have hm : w ∈ Set.uIcc (f.H (f.rotation v.lo)) (f.H (f.rotation v.hi)) :=
      ⟨le_max_right .., he.trans (min_le_right ..)⟩
    obtain ⟨a, ha, heq⟩ := intermediate_value_uIcc (f := f.H)
      (by unfold H; fun_prop) hm
    rw [Set.uIcc_of_le hab] at ha
    have hp := hl.trans_le ha.1
    exact ⟨a, hp, heq.symm ▸ hw, (ord hp).mpr ha⟩

/-- Both matrix pairs and both product equations share a single positive X.
This includes singleton windows and either sign of V. -/
theorem passes_iff (hf : f.Valid) (hr : 0 < ρ) (hq : 0 < q) :
    f.passes ρ q ↔ ∃ h k x, (f.slice h k).Compatible x f.Y ∧
      (f.slice h k).admissible f.Y ρ q := by
  rw [show f.passes ρ q ↔ _ from (interval_iff (u := f.hWindow ρ q)
    (v := f.kWindow ρ q) hf).symm]
  constructor
  · rintro ⟨a, ha, hh, hk⟩
    obtain ⟨x, hx⟩ := (compatible_iff (h := f.H a) (k := f.K a) hf).mpr ⟨a, ha, rfl, rfl⟩
    exact ⟨_, _, x, hx, (f.windows_iff hr hq _ _).mp ⟨hh, hk⟩⟩
  · rintro ⟨h, k, x, hx, hs⟩
    obtain ⟨a, ha, rfl, rfl⟩ := (compatible_iff hf).mp ⟨x, hx⟩
    exact ⟨a, ha, (f.windows_iff hr hq _ _).mpr hs⟩

/-- Even allowing both cross terms to vary freely, separate nonempty windows
can require incompatible rotations. The example lies inside the localized bands. -/
theorem incompatible_windows :
    ∃ f : Fiber, f.Valid ∧ 1 / 5 < f.V / f.Z ∧ f.V / f.Z < 7 / 15 ∧
      (∃ h k, (f.slice h k).admissible f.Y 1 (2293 / 640)) ∧ ¬ f.passes 1 (2293 / 640) := by
  let f : Fiber := ⟨620 / 1000, 200 / 1000, 380 / 1000, 265 / 1000, 310 / 1000⟩
  have hv : f.Valid := by
    constructor
    · constructor <;> norm_num [f, slice]
    · norm_num [f]
  have hq : (0 : ℝ) < 2293 / 640 := by norm_num
  refine ⟨f, hv, by norm_num [f], by norm_num [f], ⟨-124 / 1000, -40 / 1000, ?_⟩, ?_⟩
  · simp only [Slice.admissible, Slice.lifted, Block.matrix_psd_iff _ hq]
    norm_num [f, slice, Slice.block14, Slice.block23, Block.passes]
  rw [passes_iff hv zero_lt_one hq]
  rintro ⟨h, k, x, hc, hp⟩
  obtain ⟨a, ha, hh, hk⟩ := (compatible_iff hv).mp ⟨x, hc⟩
  have h₁ := (((f.slice h k).block14 f.Y 1).matrix_psd_iff hq |>.mp hp.1.1).2.2
  have h₂ := (((f.slice h k).block23 f.Y 1).matrix_psd_iff hq |>.mp hp.1.2).2.2
  norm_num [f, slice, Slice.block14, Slice.block23] at h₁ h₂
  have hn : h < -1 / 10 := by linarith only [h₁, sq_nonneg (h + 1 / 10)]
  have hkn : k < 0 := by linarith only [h₂, sq_nonneg k]
  norm_num [f, H] at hh
  have ha' : 1 ≤ a := by linarith only [hh, hn]
  have hka := (hv.order zero_lt_one ha).mpr ha'
  rw [hk] at hka
  norm_num [f, K] at hka
  linarith only [hkn, hka]

end Fiber

open RankOneKypCostSaturation RankOneKypRecoveryArcs

/-- Only five storage and product coordinates remain at fixed ratio and price. -/
theorem terminal_iff_window {ρ C : ℝ} (hp : 0 < C) (hc : C ≤ 2293 / 10) :
    (∃ U a b W, TerminalFeasible U a b W ρ ∧ 32 * W ^ 2 * ρ * (7 - 5 * ρ) ≤ C) ↔
      1 ≤ ρ ∧ ρ < 11 / 10 ∧ ∃ f : Fiber, f.Valid ∧ 1 / 5 < f.V / f.Z ∧ f.V / f.Z < 7 / 15 ∧
        f.passes ρ (C / coefficient ρ) := by
  rw [terminal_iff_localized hc]
  refine and_congr_right fun hl => and_congr_right fun hu => ?_
  have hr : 0 < ρ := by linarith
  have hq := div_pos hp (coefficient_pos hl (by linarith))
  constructor
  · rintro ⟨s, hs, hmin, hmax, hb⟩
    obtain ⟨x, y, hxy, ha⟩ := (Slice.bracket_iff hs).mp hb
    let f : Fiber := ⟨s.Z, s.V, y, s.P, s.B⟩
    have hf : f.Valid := ⟨⟨hs.transverse, hs.left, hs.right⟩, hxy.y_pos⟩
    exact ⟨f, hf, hmin, hmax, (Fiber.passes_iff hf hr hq).mpr ⟨s.H, s.K, x, hxy, ha⟩⟩
  · rintro ⟨f, hf, hmin, hmax, h⟩
    obtain ⟨a, b, x, hxy, ha⟩ := (Fiber.passes_iff hf hr hq).mp h
    have hs : (f.slice a b).Valid := ⟨hf.chart.transverse, hf.chart.left, hf.chart.right⟩
    exact ⟨_, hs, hmin, hmax, (Slice.bracket_iff hs).mpr ⟨x, f.Y, hxy, ha⟩⟩

end
end Mhd.RankOneKypRotation
