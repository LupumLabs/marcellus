import Mhd.Bridges.RankOneKypRotationProbeBridge
import Mhd.Bridges.RankOneKypRotationExample

/-! A full-dimensional cell passes the relaxed tests everywhere and has no compatible witness. -/

namespace Mhd.RankOneKypRotationCellExample

open Mhd.Generated.RankOneKypRotation.rotation.cell
open Mhd.Generated.RankOneKypRotation.rotation.exclusion
open RankOneKypRotationBridge RankOneKypRotation RankOneKypSparseLift
open RankOneKypCostSaturation
open RankOneKypRotationExample (ratio scale)

noncomputable section

private def sample : RotationCell :=
  ⟨⟨620#i16, 200#i16, 265#i16, 310#i16, (-124)#i16, (-40)#i16⟩,
   ⟨621#i16, 201#i16, 266#i16, 311#i16, (-123)#i16, (-39)#i16⟩⟩

def domain := box sample (1 / 1000)

private theorem located : locate_cell sample 400#i16 = .ok (.Ok ⟨.Below, .Below⟩) := by rfl

theorem valid : domain.Valid := (cell_guards located (u := 1 / 1000) (by norm_num)).1

/-- The local obstruction survives both ratio restrictions. -/
theorem localized {s : Slice} (hs : domain.Contains s) :
    1 ≤ ratio ∧ ratio < 11 / 10 ∧ 1 / 5 < s.V / s.Z ∧ s.V / s.Z < 7 / 15 := by
  have hz := (valid.slice hs).z
  rw [lt_div_iff₀ hz, div_lt_iff₀ hz]
  have hlo := hs.1.v
  have hhi := hs.2.v
  have hz₀ := hs.1.z
  have hz₁ := hs.2.z
  norm_num [domain, box, scaled, decode, sample, ratio] at hlo hhi hz₀ hz₁ ⊢
  constructor <;> linarith

private theorem scale_pos : 0 < scale := by norm_num [scale, coefficient, ratio]

private theorem checked :
    verify_cell_exclusion sample 1000#u16 2293#u16 ⟨.Block14, 0#i16, 9#i16, 1#i16, 400#i16⟩ =
      .ok (.Ok ()) := by rfl

theorem excludes_benchmark {s : Slice} (hs : domain.Contains s) {ρ C : ℝ}
    (hl : 1 ≤ ρ) (hu : ρ ≤ 11 / 10) (hc : C ≤ 2293 / 10) :
    ¬ ∃ l u, s.Bracket l u ρ (C / coefficient ρ) := by
  apply no_bracket checked _ (valid.slice hs) hl hu
  · simpa using hc
  · simpa [domain] using hs

theorem excluded {s : Slice} (hs : domain.Contains s) :
    ¬ ∃ x y, s.Compatible x y ∧ s.admissible y ratio scale := by
  rw [← Slice.bracket_iff (valid.slice hs)]
  exact excludes_benchmark hs (by norm_num [ratio]) (by norm_num [ratio]) (by norm_num)

private theorem margin {d e f : ℝ} (hd : 3 / 1000 ≤ d) (hf : 45 / 10000 ≤ f)
    (he : -(35 / 10000) ≤ e ∧ e ≤ 35 / 10000) :
    0 ≤ d ∧ 0 ≤ f ∧ 0 ≤ d * f - e ^ 2 := by
  have hf' : 0 ≤ f := by linarith
  refine ⟨by linarith, hf', ?_⟩
  linarith only [mul_le_mul hd hf (by norm_num) (by linarith : 0 ≤ d),
    mul_nonneg (sub_nonneg.mpr he.1) (sub_nonneg.mpr he.2)]

private theorem relaxed_at {s : Slice} (hs : domain.Contains s) {r : ℝ}
    (hr : r = 1 ∨ r = ratio) : s.lifted (38 / 100) r scale := by
  rcases hs with ⟨⟨hz, hv, hp, hb, hh, hk⟩, ⟨hz', hv', hp', hb', hh', hk'⟩⟩
  norm_num [domain, box, scaled, decode, sample] at hz hv hp hb hh hk hz' hv' hp' hb' hh' hk'
  have hzz := mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hz')
  have hvv := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hv')
  rcases hr with rfl | rfl <;> constructor <;>
    rw [Block.matrix_psd_iff _ scale_pos, Block.passes_iff] <;> apply margin
  all_goals try constructor
  all_goals
    norm_num [Slice.block14, Slice.block23, scale, coefficient, ratio]
    linarith only [hz, hv, hp, hb, hh, hk, hz', hv', hp', hb', hh', hk', hzz, hvv]

theorem relaxed {s : Slice} (hs : domain.Contains s) : s.admissible (38 / 100) ratio scale :=
  ⟨relaxed_at hs (.inl rfl), relaxed_at hs (.inr rfl)⟩

end
end Mhd.RankOneKypRotationCellExample
