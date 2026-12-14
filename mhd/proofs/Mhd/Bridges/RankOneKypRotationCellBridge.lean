import Mhd.Bridges.RankOneKypRotationBridge
import Mhd.Frontiers.RankOneKypRotationCell

/-! Two extracted scalar comparisons describe the exact real range on a closed cell. -/

namespace Mhd.RankOneKypRotationBridge

open Aeneas Aeneas.Std Result
open Mhd.Generated.RankOneKypRotation.rotation kernel cell
open RankOneKypRotation (Cell)

set_option autoImplicit false

noncomputable section

def box (c : RotationCell) (u : ℝ) : Cell :=
  ⟨scaled (decode c.lo) u, scaled (decode c.hi) u⟩

private def low (c : RotationCell) := { c.hi with z := c.lo.z, b := c.lo.b }
private def high (c : RotationCell) := { c.lo with z := c.hi.z, b := c.hi.b }

variable {c : RotationCell} {cut : I16} {r : CutRange} {u : ℝ}

private theorem ordered_iff (c : RotationCell) (hu : 0 < u) :
    ordered c.lo c.hi = ok true ↔ (box c u).lo.Bounds (box c u).hi := by
  simp only [ordered, box, scaled, decode, IScalar.le_equiv]
  constructor
  · intro h
    iterate 5 (split at h <;> [skip; cases h])
    have hk := of_decide_eq_true (Result.ok.inj h)
    constructor <;> rw [mul_le_mul_iff_right₀ hu, Int.cast_le] <;> assumption
  · rintro ⟨hz, hv, hp, hb, hh, hk⟩
    simp only [mul_le_mul_iff_right₀ hu, Int.cast_le] at hz hv hp hb hh hk
    simp [hz, hv, hp, hb, hh, hk]

private theorem scalar_guards {f : RotationSlice} {p : Position}
    (h : locate f cut = ok (.Ok p)) : (decode f).Valid ∧ 0 ≤ cut.val := by
  rw [locate_eq] at h
  split at h <;> [cases h; skip]
  split at h <;> [cases h; skip]
  split at h <;> [cases h; skip]
  split at h <;> [cases h; skip]
  split at h <;> [cases h; skip]
  rename_i hz hs hp hb hy
  refine ⟨⟨?_, ?_, ?_⟩, le_of_not_gt hy⟩
  · simp only [decode, abs_lt]
    exact ⟨by exact_mod_cast (show -f.z.val < f.v.val by omega),
      by exact_mod_cast (lt_of_not_ge hz)⟩
  · change (0 : ℝ) < f.p.val
    exact_mod_cast lt_of_not_ge hp
  · change (0 : ℝ) < f.b.val
    exact_mod_cast lt_of_not_ge hb

private theorem ordered_total (c : RotationCell) : ∃ b, ordered c.lo c.hi = ok b := by
  unfold ordered
  split_ifs <;> exact ⟨_, rfl⟩

private theorem scalar_total (f : RotationSlice) (cut : I16) : ∃ out, locate f cut = ok out :=
  ⟨_, locate_eq f cut⟩

private theorem success (h : locate_cell c cut = ok (.Ok r)) :
    ordered c.lo c.hi = ok true ∧ 0 ≤ c.lo.v.val ∧
    locate (low c) cut = ok (.Ok r.minimum) ∧ locate (high c) cut = ok (.Ok r.maximum) := by
  obtain ⟨b, ho⟩ := ordered_total c
  obtain ⟨l, hl⟩ := scalar_total (low c) cut
  obtain ⟨r', hr⟩ := scalar_total (high c) cut
  unfold low at hl
  unfold high at hr
  simp only [locate_cell, ho, hl, hr, bind_tc_ok, IScalar.lt_equiv, show (0#i16).val = 0 from rfl] at h
  split at h <;> [skip; cases h]
  rename_i hb
  subst b
  split at h <;> [cases h; skip]
  cases l <;> [skip; cases h]
  cases r' <;> cases h
  exact ⟨ho, le_of_not_gt (by assumption), hl, hr⟩

theorem cell_guards (h : locate_cell c cut = ok (.Ok r)) (hu : 0 < u) :
    (box c u).Valid ∧ 0 ≤ cut.val := by
  obtain ⟨ho, hv, hl, hr⟩ := success h
  obtain ⟨hl', hc⟩ := scalar_guards hl
  have hr' := (scalar_guards hr).1
  have hn : (0 : ℝ) ≤ c.lo.v.val := by exact_mod_cast hv
  have hmin : (box c u).minimum.Valid := scaled_valid hl' hu
  have hmax : (box c u).maximum.Valid := scaled_valid hr' hu
  exact ⟨⟨(ordered_iff c hu).mp ho, mul_nonneg hu.le hn,
    (abs_lt.mp hmin.transverse).2, hmax.left, hmin.right⟩, hc⟩

theorem locate_cell_total (c : RotationCell) (cut : I16) : ∃ out, locate_cell c cut = ok out := by
  obtain ⟨b, he⟩ := ordered_total c
  obtain ⟨l, hl⟩ := scalar_total (low c) cut
  obtain ⟨r, hr⟩ := scalar_total (high c) cut
  unfold low at hl
  unfold high at hr
  simp only [locate_cell, he, hl, hr, bind_tc_ok]
  split_ifs <;> cases l <;> cases r <;> exact ⟨_, rfl⟩

/-- The two orders are relative to attained extrema in any common positive unit. -/
theorem locate_cell_eq (hv : (box c u).Valid) (hu : 0 < u) (hy : 0 ≤ cut.val)
    {x y a b : ℝ} (hl : (box c u).minimum.Compatible x a)
    (hr : (box c u).maximum.Compatible y b) :
    locate_cell c cut = ok (.Ok ⟨side (u * cut.val - a), side (u * cut.val - b)⟩) := by
  have hn : ¬ c.lo.v < 0#i16 := by
    have he : 0 ≤ u * (c.lo.v.val : ℝ) := hv.nonneg
    have hh := nonneg_of_mul_nonneg_right he hu
    exact not_lt.mpr (show 0 ≤ c.lo.v.val by exact_mod_cast hh)
  have unscale {f : RotationSlice} (hs : (scaled (decode f) u).Valid) : (decode f).Valid := by
    obtain ⟨ht, hp, hb⟩ := hs
    simp only [scaled, abs_mul, abs_of_pos hu, mul_lt_mul_iff_right₀ hu,
      mul_pos_iff_of_pos_left hu] at ht hp hb
    exact ⟨ht, hp, hb⟩
  have ha := locate_correct (unscale (f := low c) (hv.slice hv.minimum_mem)) hu hy hl
  have hb := locate_correct (unscale (f := high c) (hv.slice hv.maximum_mem)) hu hy hr
  simp only [low, high] at ha hb
  simp only [locate_cell, (ordered_iff c hu).mpr hv.ordered, hn, if_false, if_true,
    ha, hb, bind_tc_ok]

private theorem attained_iff (r : CutRange) :
    attained r = ok true ↔ r.minimum ≠ .Below ∧ r.maximum ≠ .Above := by
  rcases r with ⟨a, b⟩
  cases a <;> cases b <;> simp [attained, bind_tc_ok]

private theorem not_below (x y : ℝ) : side (x - y) ≠ .Below ↔ y ≤ x := by
  unfold side
  split_ifs <;> simp <;> linarith

private theorem not_above (x y : ℝ) : side (x - y) ≠ .Above ↔ x ≤ y := by
  unfold side
  split_ifs <;> simp <;> linarith

theorem cell_attained_iff (h : locate_cell c cut = ok (.Ok r)) (hu : 0 < u) :
    attained r = ok true ↔ (box c u).Attains (u * cut.val) := by
  obtain ⟨hv, hy⟩ := cell_guards h hu
  obtain ⟨a, hl⟩ := (hv.slice hv.minimum_mem).exists_compatible
  obtain ⟨b, hr⟩ := (hv.slice hv.maximum_mem).exists_compatible
  rw [locate_cell_eq hv hu hy hl hr] at h
  cases h
  rw [attained_iff, hv.attains_iff hl hr]
  exact and_congr (not_below ..) (not_above ..)

variable {s : RankOneKypRotation.Slice} {x y ρ q : ℝ}

theorem minimum_bound (h : locate_cell c cut = ok (.Ok r)) (hu : 0 < u)
    (hmin : r.minimum ≠ .Above) (hs : (box c u).Contains s) (hc : s.Compatible x y) :
    u * cut.val ≤ y := by
  obtain ⟨hv, hy⟩ := cell_guards h hu
  obtain ⟨a, hl⟩ := (hv.slice hv.minimum_mem).exists_compatible
  obtain ⟨b, hr⟩ := (hv.slice hv.maximum_mem).exists_compatible
  rw [locate_cell_eq hv hu hy hl hr] at h
  cases h
  exact ((not_above ..).mp hmin).trans (hv.bounds hl hr hs hc).1

theorem maximum_bound (h : locate_cell c cut = ok (.Ok r)) (hu : 0 < u)
    (hmax : r.maximum ≠ .Below) (hs : (box c u).Contains s) (hc : s.Compatible x y) :
    y ≤ u * cut.val := by
  obtain ⟨hv, hy⟩ := cell_guards h hu
  obtain ⟨a, hl⟩ := (hv.slice hv.minimum_mem).exists_compatible
  obtain ⟨b, hr⟩ := (hv.slice hv.maximum_mem).exists_compatible
  rw [locate_cell_eq hv hu hy hl hr] at h
  cases h
  exact (hv.bounds hl hr hs hc).2.trans ((not_below ..).mp hmax)

/-- A cut below the whole range can contradict the first block's bottom diagonal. -/
theorem exclude_bottom (h : locate_cell c cut = ok (.Ok r)) (hu : 0 < u)
    (hmin : r.minimum ≠ .Above) (hq : 0 < q)
    (hbot : 7 / 5 - 4 * (box c u).lo.B < 15 / 4 / q * (u * cut.val)^2)
    (hs : (box c u).Contains s) (hc : s.Compatible x y) : ¬ s.admissible y ρ q := by
  intro ha
  have hcut := mul_nonneg hu.le (show (0 : ℝ) ≤ cut.val by exact_mod_cast (cell_guards h hu).2)
  have hh := minimum_bound h hu hmin hs hc
  have hb := (((s.block14 y 1).matrix_psd_iff hq).mp ha.1.1).2.1
  simp only [RankOneKypRotation.Slice.block14, neg_sq, mul_one] at hb
  linarith only [hb, hs.1.b, hbot, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcut hh 2)
    (show (0 : ℝ) ≤ 15 / 4 / q by positivity)]

end
end Mhd.RankOneKypRotationBridge
