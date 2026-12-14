import Mhd.Bridges.RankOneKypRotationCellBridge
import Mhd.Frontiers.RankOneKypRotationProbe

/-! Exact replay of signed support functions and both cleared endpoint scores. -/

namespace Mhd.RankOneKypRotationBridge

open Mhd.Certificates.Arithmetic (Word)
open Aeneas Aeneas.Std Result
open Mhd.Generated.RankOneKypRotation.rotation kernel cell exclusion
open RankOneKypRotation (Cell Direction)

set_option autoImplicit false

noncomputable section

def direction (p : CellProbe) : Direction := ⟨p.x.val, p.y.val, p.z.val⟩

def raw (c : RotationCell) : Cell := ⟨decode c.lo, decode c.hi⟩

def envelope (c : RotationCell) (p : CellProbe) : ℝ → ℝ :=
  match p.block with
  | .Block14 => (direction p).upper14 (raw c)
  | .Block23 => (direction p).upper23 (raw c)

private theorem support_eq {w : I128} {a : ℝ} {m : ℤ} (hw : Word w a m)
    (lo hi : I16) (hm : m * 32768 ≤ 2 ^ 127 - 1) :
    ∃ t, support w lo hi = ok t ∧
      Word t (RankOneKypRotation.support a lo.val hi.val) (m * 32768) := by
  have hsign : w < 0#i128 ↔ a < 0 := by
    rw [← hw.value, Int.cast_lt_zero]
    rfl
  unfold support RankOneKypRotation.support
  by_cases ha : a < 0
  · rw [if_pos (hsign.mpr ha), if_pos ha]
    exact hw.mul (Word.ofI16 lo) hm
  · rw [if_neg (mt hsign.mp ha), if_neg ha]
    exact hw.mul (Word.ofI16 hi) hm

private theorem affine_eq (c : RotationCell) (p : CellProbe)
    {r : I128} {a : ℝ} (hr : Word r a 88) :
    ∃ t, affine c p r = ok t ∧ Word t (envelope c p a) (502 * 32768 ^ 3) := by
  have x := Word.ofI16 p.x
  have y := Word.ofI16 p.y
  have z := Word.ofI16 p.z
  have k : Word 150#i128 150 150 := ⟨by norm_num, by decide⟩
  obtain ⟨_, h₁, rx⟩ := hr.mul x (by decide)
  obtain ⟨_, h₂, xx⟩ := rx.mul x (by decide)
  obtain ⟨_, h₃, xy⟩ := rx.mul y (by decide)
  obtain ⟨_, h₄, ry⟩ := hr.mul y (by decide)
  obtain ⟨_, h₅, yy⟩ := ry.mul y (by decide)
  obtain ⟨_, h₆, kx⟩ := k.mul x (by decide)
  obtain ⟨_, h₇, xz⟩ := kx.mul z (by decide)
  cases hb : p.block with
  | Block14 =>
    obtain ⟨_, h₈, w⟩ := xx.add xz (by decide)
    obtain ⟨_, h₉, s⟩ := support_eq w c.lo.z c.hi.z (by decide)
    obtain ⟨_, h₁₀, t⟩ := support_eq xy c.lo.h c.hi.h (by decide)
    obtain ⟨_, h₁₁, sum⟩ := s.add t (by decide)
    obtain ⟨_, h₁₂, u⟩ := xx.mul (Word.ofI16 c.lo.p) (by decide)
    obtain ⟨_, h₁₃, sub⟩ := sum.sub u (by decide)
    obtain ⟨_, h₁₄, v⟩ := yy.mul (Word.ofI16 c.lo.b) (by decide)
    obtain ⟨out, h₁₅, ho⟩ := sub.sub v (by decide)
    refine ⟨out, ?_, ?_⟩
    · simp only [affine, lift, bind_tc_ok, hb, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
        h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅]
    · rw [envelope, hb]
      exact ho
  | Block23 =>
    obtain ⟨_, h₈, s⟩ := xx.mul (Word.ofI16 c.hi.p) (by decide)
    obtain ⟨_, h₉, t⟩ := support_eq xy c.lo.k c.hi.k (by decide)
    obtain ⟨_, h₁₀, sum⟩ := s.add t (by decide)
    obtain ⟨_, h₁₁, w⟩ := (Word.ofI16 c.hi.b).sub (Word.ofI16 c.lo.z) (by decide)
    obtain ⟨_, h₁₂, u⟩ := yy.mul w (by decide)
    obtain ⟨_, h₁₃, total⟩ := sum.add u (by decide)
    obtain ⟨_, h₁₄, v⟩ := support_eq xz c.lo.v c.hi.v (by decide)
    obtain ⟨out, h₁₅, ho⟩ := total.add v (by decide)
    refine ⟨out, ?_, ?_⟩
    · simp only [affine, lift, bind_tc_ok, hb, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
        h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅]
    · rw [envelope, hb]
      exact ho

private theorem test_sign {x : I128} {a : ℝ} {m : ℤ} (h : Word x a m) :
    x < 0#i128 ↔ a < 0 := by
  rw [← h.value, Int.cast_lt_zero]
  rfl

theorem separates_eq (c : RotationCell) (p : CellProbe) (n cap : U16) {yz : I128}
    (hyz : Word yz ((direction p).y * (direction p).z) (32768 * 32768)) :
    ∃ b, separates c p n cap yz = ok b ∧
      (b = true ↔ (direction p).Separates (envelope c p) n.val cap.val p.cut.val) := by
  have x := Word.ofI16 p.x
  have y := Word.ofI16 p.y
  have z := Word.ofI16 p.z
  have k28 : Word 28#i128 28 28 := ⟨by norm_num, by decide⟩
  have k20 : Word 20#i128 20 20 := ⟨by norm_num, by decide⟩
  have k150 : Word 150#i128 150 150 := ⟨by norm_num, by decide⟩
  have k75 : Word 75#i128 75 75 := ⟨by norm_num, by decide⟩
  have k640 : Word 640#i128 640 640 := ⟨by norm_num, by decide⟩
  have k528 : Word 528#i128 528 528 := ⟨by norm_num, by decide⟩
  obtain ⟨_, h₁, ky⟩ := k28.mul y (by decide)
  obtain ⟨_, h₂, yy⟩ := ky.mul y (by decide)
  obtain ⟨_, h₃, kx⟩ := k20.mul x (by decide)
  obtain ⟨_, h₄, xx⟩ := kx.mul x (by decide)
  obtain ⟨_, h₅, diff⟩ := yy.sub xx (by decide)
  obtain ⟨_, h₆, diag⟩ := (Word.ofU16 n).mul diff (by decide)
  obtain ⟨_, h₇, kyz⟩ := k150.mul hyz (by decide)
  obtain ⟨_, h₈, cross⟩ := kyz.mul (Word.ofI16 p.cut) (by decide)
  obtain ⟨_, h₉, base⟩ := diag.sub cross (by decide)
  obtain ⟨_, h₁₀, kn⟩ := k75.mul (Word.ofU16 n) (by decide)
  obtain ⟨_, h₁₁, knc⟩ := kn.mul (Word.ofU16 cap) (by decide)
  obtain ⟨_, h₁₂, kncz⟩ := knc.mul z (by decide)
  obtain ⟨_, h₁₃, scale⟩ := kncz.mul z (by decide)
  obtain ⟨_, h₁₄, lo⟩ := affine_eq c p (r := 80#i128) (a := 80) ⟨by norm_num, by decide⟩
  obtain ⟨_, h₁₅, left⟩ := base.add lo (by decide)
  obtain ⟨_, h₁₆, l⟩ := k640.mul left (by decide)
  obtain ⟨_, h₁₇, low⟩ := l.add scale (by decide)
  obtain ⟨_, h₁₈, hi⟩ := affine_eq c p (r := 88#i128) (a := 88) ⟨by norm_num, by decide⟩
  obtain ⟨_, h₁₉, right⟩ := base.add hi (by decide)
  obtain ⟨_, h₂₀, r⟩ := k528.mul right (by decide)
  obtain ⟨_, h₂₁, high⟩ := r.add scale (by decide)
  simp only [separates, lift, bind_tc_ok, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉,
    h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈, h₁₉, h₂₀, h₂₁, Direction.Separates,
    Direction.base, test_sign low, test_sign high, direction]
  split <;> rename_i h <;> refine ⟨_, rfl, ?_⟩ <;> simp [h]

end
end Mhd.RankOneKypRotationBridge
