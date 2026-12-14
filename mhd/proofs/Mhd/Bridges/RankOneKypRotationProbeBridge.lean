import Mhd.Bridges.RankOneKypRotationProbeArithmetic

/-! Successful probe replay excludes compatible witnesses over the full benchmark ratio interval. -/

namespace Mhd.RankOneKypRotationBridge

open Mhd.Certificates.Arithmetic (Word)
open Aeneas Aeneas.Std Result
open Mhd.Generated.RankOneKypRotation.rotation kernel cell exclusion
open RankOneKypRotation (Direction)
open RankOneKypCostSaturation

set_option autoImplicit false

noncomputable section

variable {c : RotationCell} {p : CellProbe} {n cap : U16} {r : CutRange}

def Oriented (r : CutRange) (w : ℝ) : Prop :=
  (0 < w → r.minimum ≠ .Above) ∧ (w < 0 → r.maximum ≠ .Below)

private theorem orientation_eq (r : CutRange) {w : ℝ} {v : I128} (hv : (v.val : ℝ) = w) :
    ∃ b, supports_cut r v = ok b ∧ (b = true ↔ Oriented r w) := by
  have hpos : v > 0#i128 ↔ 0 < w := by rw [← hv, Int.cast_pos]; rfl
  have hneg : v < 0#i128 ↔ w < 0 := by rw [← hv, Int.cast_lt_zero]; rfl
  rcases r with ⟨l, h⟩
  unfold supports_cut
  rcases lt_trichotomy 0 w with hp | he | hn
  · rw [if_pos (hpos.mpr hp)]
    cases l <;> refine ⟨_, rfl, ?_⟩ <;> simp [Oriented, hp, hp.not_gt]
  · rw [if_neg (mt hpos.mp he.not_lt), if_neg (mt hneg.mp he.not_gt)]
    exact ⟨true, rfl, by simp [Oriented, ← he]⟩
  · rw [if_neg (mt hpos.mp hn.not_gt), if_pos (hneg.mpr hn)]
    cases h <;> refine ⟨_, rfl, ?_⟩ <;> simp [Oriented, hn, hn.not_gt]

/-- The complete acceptance predicate includes the chart and orientation guards. -/
theorem probe_replay (c : RotationCell) (n cap : U16) (p : CellProbe) :
    ∃ out, verify_cell_exclusion c n cap p = ok out ∧
      (out = .Ok () ↔ n ≠ 0#u16 ∧ ∃ r, locate_cell c p.cut = ok (.Ok r) ∧
        Oriented r ((direction p).y * (direction p).z) ∧
        (direction p).Separates (envelope c p) n.val cap.val p.cut.val) := by
  by_cases hn : n = 0#u16
  · simp [verify_cell_exclusion, hn]
  obtain ⟨u, hu⟩ := locate_cell_total c p.cut
  cases u with
  | Err e =>
    simp [verify_cell_exclusion, hn, hu, bind_tc_ok]
  | Ok r =>
    obtain ⟨v, hv, hw⟩ := (Word.ofI16 p.y).mul (Word.ofI16 p.z) (by decide)
    obtain ⟨b, hb, ho⟩ := orientation_eq r hw.value
    obtain ⟨t, ht, he⟩ := separates_eq c p n cap hw
    change b = true ↔ Oriented r ((direction p).y * (direction p).z) at ho
    simp only [verify_cell_exclusion, hn, if_false, hu, bind_tc_ok, lift, hv, hb, ht]
    cases b <;> cases t <;> simp [← ho, ← he]
    scalar_tac

private theorem numerators_mem {s : RankOneKypRotation.Slice} {v : ℝ} (hv : 0 < v)
    (hs : (box c (1 / v)).Contains s) : (raw c).Contains (Direction.numerators s v) := by
  rcases hs with ⟨⟨hz, hw, hp, hb, hh, hk⟩, ⟨hz', hw', hp', hb', hh', hk'⟩⟩
  simp only [box, scaled, one_div, inv_mul_le_iff₀ hv, le_inv_mul_iff₀ hv]
    at hz hw hp hb hh hk hz' hw' hp' hb' hh' hk'
  exact ⟨⟨hz, hw, hp, hb, hh, hk⟩, ⟨hz', hw', hp', hb', hh', hk'⟩⟩

private theorem Oriented.bound {s : RankOneKypRotation.Slice} {v w X Y : ℝ} {cut : I16}
    (h : Oriented r w) (hl : locate_cell c cut = ok (.Ok r)) (hv : 0 < v)
    (hs : (box c (1 / v)).Contains s) (hc : s.Compatible X Y) :
    w * cut.val ≤ w * (v * Y) := by
  rcases lt_trichotomy 0 w with hp | he | hn
  · have hb := minimum_bound hl (one_div_pos.mpr hv) (h.1 hp) hs hc
    rw [one_div, inv_mul_le_iff₀ hv] at hb
    exact mul_le_mul_of_nonneg_left hb hp.le
  · rw [← he, zero_mul, zero_mul]
  · have hb := maximum_bound hl (one_div_pos.mpr hv) (h.2 hn) hs hc
    rw [one_div, le_inv_mul_iff₀ hv] at hb
    exact mul_le_mul_of_nonpos_left hb hn.le

theorem verify_cell_exclusion_sound (h : verify_cell_exclusion c n cap p = ok (.Ok ()))
    {s : RankOneKypRotation.Slice} {X Y ρ q : ℝ}
    (hs : (box c (1 / n.val)).Contains s) (hc : s.Compatible X Y)
    (hl : 1 ≤ ρ) (hh : ρ ≤ 11 / 10) (hj : coefficient ρ * q ≤ (cap.val : ℝ) / 10) :
    ¬ s.admissible Y ρ q := by
  obtain ⟨out, he, hok⟩ := probe_replay c n cap p
  obtain ⟨hn, r, hr, ho, ht⟩ := hok.mp (Result.ok.inj (he.symm.trans h))
  have hn' : (0 : ℝ) < n.val := by
    exact_mod_cast (show 0 < n.val by scalar_tac)
  have hide : (direction p).Separates ((direction p).upper14 (raw c)) n.val cap.val p.cut.val ∨
      (direction p).Separates ((direction p).upper23 (raw c)) n.val cap.val p.cut.val := by
    unfold envelope at ht
    split at ht
    · exact .inl ht
    · exact .inr ht
  intro ha
  exact (direction p).excludes hide hn' (by positivity) hl hh hj
    (ho.bound hr hn' hs hc) (numerators_mem hn' hs) ha.2

/-- A successful leaf rules out the existential bracket in the localized decision theorem. -/
theorem no_bracket (h : verify_cell_exclusion c n cap p = ok (.Ok ()))
    {s : RankOneKypRotation.Slice} {ρ C : ℝ}
    (hs : (box c (1 / n.val)).Contains s) (hv : s.Valid) (hl : 1 ≤ ρ)
    (hh : ρ ≤ 11 / 10) (hc : C ≤ (cap.val : ℝ) / 10) :
    ¬ ∃ l u, s.Bracket l u ρ (C / coefficient ρ) := by
  rw [RankOneKypRotation.Slice.bracket_iff hv]
  rintro ⟨X, Y, hxy, ha⟩
  exact verify_cell_exclusion_sound h hs hxy hl hh
    (by rwa [mul_div_cancel₀ _ (coefficient_pos hl (by linarith)).ne']) ha

end
end Mhd.RankOneKypRotationBridge
