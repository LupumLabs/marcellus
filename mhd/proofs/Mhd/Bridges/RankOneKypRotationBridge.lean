import Mhd.Bridges.RankOneKypRotationArithmetic
import Mhd.Frontiers.RankOneKypRotationBracket

/-! The extracted comparison is total and selects the positive solution of both product equations. -/

namespace Mhd.RankOneKypRotationBridge

open Mhd.Certificates.Arithmetic (Word)
open Aeneas Aeneas.Std Result
open Mhd.Generated.RankOneKypRotation.rotation kernel

set_option autoImplicit false

noncomputable section

def side (r : ℝ) : Position :=
  if r < 0 then .Below else if 0 < r then .Above else .Equal

private theorem side_mul (r : ℝ) {t : ℝ} (ht : 0 < t) : side (r * t) = side r := by
  have hn : r * t < 0 ↔ r < 0 :=
    ⟨fun h => lt_of_not_ge fun hr => h.not_ge (mul_nonneg hr ht.le),
      fun h => mul_neg_of_neg_of_pos h ht⟩
  simp only [side, hn, mul_pos_iff_of_pos_right ht]

private theorem compare_eq (a b : I128) :
    kernel.compare a b = ok (side ((a.val : ℝ) - b.val)) := by
  simp [kernel.compare, side, sub_neg, sub_pos, gt_iff_lt, apply_ite ok]

private theorem position_eq {z l dp c m : I128} {Z L D C M X : ℝ}
    (hz : Word z Z 32768) (hl : Word l L (3 * 32768^2)) (hd : Word dp D (2 * 32768^3))
    (hc : Word c C (5 * 32768^3)) (hm : Word m M (32768^2))
    (hz' : 0 < Z) (hd' : 0 < D) (hx : 0 < X) (he : X * (Z * X + L) = D) :
    position z l dp c m = ok (side (C + M * X)) := by
  have hroot : 0 < Z * X + L := pos_of_mul_pos_right (he.symm ▸ hd' :
    0 < X * (Z * X + L)) hx.le
  obtain ⟨r, hr, hv⟩ := resultant_eq hz hl hd hc hm
  have hf : (r.val : ℝ) = (C + M * X) * (Z * C - (Z * X + L) * M) := by
    rw [hv, ← he]
    ring
  have h0 : m = 0#i128 ↔ M = 0 := by rw [← hm.value, IScalar.eq_equiv]; norm_num
  have hm' : m > 0#i128 ↔ 0 < M := by rw [← hm.value]; norm_num [gt_iff_lt]
  have hc' : c ≥ 0#i128 ↔ 0 ≤ C := by rw [← hc.value]; norm_num [ge_iff_le]
  have hc'' : c ≤ 0#i128 ↔ C ≤ 0 := by rw [← hc.value]; norm_num
  unfold position
  simp only [h0, hm', hc', hc'', hr, bind_tc_ok, compare_eq]
  split
  · rename_i heq
    simp [heq, hc.value]
  rename_i hn
  split
  · rename_i hp
    split
    · rename_i hcp
      have h := add_pos_of_nonneg_of_pos hcp (mul_pos hp hx)
      simp [side, h, h.not_gt]
    · rename_i hcn
      have ht := sub_pos.mpr ((mul_neg_of_pos_of_neg hz' (lt_of_not_ge hcn)).trans
        (mul_pos hroot hp))
      rw [hf, show ((0#i128).val : ℝ) = 0 by norm_num, zero_sub, ← mul_neg, neg_sub,
        side_mul _ ht]
  · rename_i hp
    have hm₀ := lt_of_le_of_ne (le_of_not_gt hp) hn
    split
    · rename_i hcn
      have h := add_neg_of_nonpos_of_neg hcn (mul_neg_of_neg_of_pos hm₀ hx)
      simp [side, h]
    · rename_i hcp
      have ht := sub_pos.mpr ((mul_neg_of_pos_of_neg hroot hm₀).trans
        (mul_pos hz' (lt_of_not_ge hcp)))
      rw [hf, show ((0#i128).val : ℝ) = 0 by norm_num, sub_zero, side_mul _ ht]


def decode (f : RotationSlice) : RankOneKypRotation.Slice :=
  ⟨f.z.val, f.v.val, f.p.val, f.b.val, f.h.val, f.k.val⟩

/-- Includes all refusals in the order enforced by the kernel. -/
theorem locate_eq (f : RotationSlice) (cut : I16) :
    locate f cut = ok (
      if f.z.val ≤ f.v.val then .Err .Transverse
      else if f.z.val + f.v.val ≤ 0 then .Err .Transverse
      else if f.p.val ≤ 0 then .Err .Product
      else if f.b.val ≤ 0 then .Err .Product
      else if cut.val < 0 then .Err .Cut
      else .Ok (side ((decode f).residual cut.val))) := by
  have z := Word.ofI16 f.z
  have v := Word.ofI16 f.v
  obtain ⟨sum, hs, ws⟩ := z.add v (by decide)
  have he : sum.val = f.z.val + f.v.val := by exact_mod_cast ws.value
  have cast (i : I16) : (IScalar.cast .I128 i).val = i.val :=
    IScalar.cast_inBounds_spec .I128 i (by scalar_tac)
  simp only [locate, lift, bind_tc_ok, hs, IScalar.le_equiv, IScalar.lt_equiv, he, cast,
    show (0#i128).val = 0 from rfl, show (0#i16).val = 0 from rfl]
  split <;> [rfl; skip]
  split <;> [rfl; skip]
  split <;> [rfl; skip]
  split <;> [rfl; skip]
  split <;> [rfl; skip]
  rename_i hzv hsum hp hb _
  have valid : (decode f).Valid := by
    constructor
    · simp only [decode, abs_lt]
      exact ⟨by exact_mod_cast (show -f.z.val < f.v.val by omega),
        by exact_mod_cast (lt_of_not_ge hzv)⟩
    · change (0 : ℝ) < f.p.val
      exact_mod_cast lt_of_not_ge hp
    · change (0 : ℝ) < f.b.val
      exact_mod_cast lt_of_not_ge hb
  have y := Word.ofI16 cut
  have k := Word.ofI16 f.k
  obtain ⟨_, h1, w1⟩ := z.mul z (by decide)
  obtain ⟨_, h2, w2⟩ := v.mul v (by decide)
  obtain ⟨_, h3, wd⟩ := w1.sub w2 (by decide)
  obtain ⟨_, h4, w4⟩ := z.mul k (by decide)
  obtain ⟨_, h5, w5⟩ := y.add (Word.ofI16 f.h) (by decide)
  obtain ⟨_, h6, w6⟩ := v.mul w5 (by decide)
  obtain ⟨_, h7, wl⟩ := w4.add w6 (by decide)
  obtain ⟨_, h8, w8⟩ := z.mul w5 (by decide)
  obtain ⟨_, h9, w9⟩ := v.mul k (by decide)
  obtain ⟨_, h10, w10⟩ := w8.add w9 (by decide)
  obtain ⟨_, h11, w11⟩ := y.mul w10 (by decide)
  obtain ⟨_, h12, w12⟩ := wd.mul (Word.ofI16 f.b) (by decide)
  obtain ⟨_, h13, wc⟩ := w11.sub w12 (by decide)
  obtain ⟨_, h14, wm⟩ := y.mul v (by decide)
  obtain ⟨_, h15, wp⟩ := wd.mul (Word.ofI16 f.p) (by decide)
  obtain ⟨hx, hroot⟩ := valid.root cut.val
  simp only [RankOneKypRotation.Slice.det, decode, sq] at hroot
  have hd := mul_pos valid.det_pos valid.left
  simp only [RankOneKypRotation.Slice.det, decode, sq] at hd
  have hr := position_eq z wl wp wc wm valid.z hd hx hroot
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    bind_tc_ok, hr, RankOneKypRotation.Slice.residual_eq, RankOneKypRotation.Slice.constant,
    RankOneKypRotation.Slice.det, RankOneKypRotation.Slice.slope, decode, sq]

/-- A common change of grid unit rescales the residual cubically. -/
def scaled (s : RankOneKypRotation.Slice) (u : ℝ) : RankOneKypRotation.Slice :=
  ⟨u*s.Z, u*s.V, u*s.P, u*s.B, u*s.H, u*s.K⟩

variable {s : RankOneKypRotation.Slice} {u : ℝ}

theorem scaled_valid (hs : s.Valid) (hu : 0 < u) : (scaled s u).Valid := by
  refine ⟨?_, mul_pos hu hs.left, mul_pos hu hs.right⟩
  simpa only [scaled, abs_mul, abs_of_pos hu] using mul_lt_mul_of_pos_left hs.transverse hu

private theorem scale_residual (hs : s.Valid) (hu : 0 < u) (y : ℝ) :
    (scaled s u).residual (u*y) = s.residual y * u^3 := by
  obtain ⟨hx, he⟩ := hs.root y
  have hx' : u * s.rootX y = (scaled s u).rootX (u*y) := by
    apply (scaled_valid hs hu).eq_root (mul_pos hu hx)
    simp only [scaled, RankOneKypRotation.Slice.linear, RankOneKypRotation.Slice.det] at he ⊢
    linarith only [congrArg (fun t => u^3 * t) he]
  unfold RankOneKypRotation.Slice.residual RankOneKypRotation.Slice.numerator
  rw [← hx']
  simp only [scaled, RankOneKypRotation.Slice.det]
  ring

variable {f : RotationSlice} {cut : I16}

theorem locate_scaled (hs : (decode f).Valid) (hu : 0 < u) (hy : 0 ≤ cut.val) :
    locate f cut = ok (.Ok (side ((scaled (decode f) u).residual (u * cut.val)))) := by
  have ht := abs_lt.mp hs.transverse
  simp only [decode] at ht
  have ha : f.v.val < f.z.val := by exact_mod_cast ht.2
  have hb : -f.z.val < f.v.val := by exact_mod_cast ht.1
  have hp : 0 < f.p.val := by exact_mod_cast (show (0 : ℝ) < f.p.val from hs.left)
  have hq : 0 < f.b.val := by exact_mod_cast (show (0 : ℝ) < f.b.val from hs.right)
  rw [locate_eq, if_neg ha.not_ge, if_neg (by omega), if_neg hp.not_ge, if_neg hq.not_ge,
    if_neg hy.not_gt, scale_residual hs hu, side_mul _ (pow_pos hu 3)]

/-- In physical units the reported position is exactly the order relative to Y. -/
theorem locate_correct {x y : ℝ} (hs : (decode f).Valid) (hu : 0 < u) (hy : 0 ≤ cut.val)
    (hc : (scaled (decode f) u).Compatible x y) :
    locate f cut = ok (.Ok (side (u * cut.val - y))) := by
  rw [locate_scaled hs hu hy]
  have h := scaled_valid hs hu
  have he := hc.zero h
  have hp : 0 ≤ u * cut.val := mul_nonneg hu.le (by exact_mod_cast hy)
  rcases lt_trichotomy (u * cut.val) y with hl | heq | hg
  · have hn : (scaled (decode f) u).residual (u * cut.val) < 0 :=
      lt_of_not_ge fun ht => he.not_gt (h.cross hp hl ht)
    simp [side, hn, sub_neg.mpr hl]
  · simp [side, heq, he]
  · have ht := h.cross hc.y_pos.le hg he.ge
    have hd := sub_pos.mpr hg
    simp [side, ht, ht.not_gt, hd, hd.not_gt]

theorem bracket_of_cuts {lo hi : I16} {ρ q : ℝ}
    (hs : (decode f).Valid) (hu : 0 < u) (hl : 0 ≤ lo.val) (ho : lo.val ≤ hi.val)
    (hlow : locate f lo = ok (.Ok .Below)) (hhigh : locate f hi = ok (.Ok .Above))
    (h₁ : (scaled (decode f) u).admissible (u * lo.val) ρ q)
    (h₂ : (scaled (decode f) u).admissible (u * hi.val) ρ q) :
    (scaled (decode f) u).Bracket (u * lo.val) (u * hi.val) ρ q := by
  rw [locate_scaled hs hu hl] at hlow
  rw [locate_scaled hs hu (hl.trans ho)] at hhigh
  refine ⟨mul_nonneg hu.le (by exact_mod_cast hl),
    mul_le_mul_of_nonneg_left (by exact_mod_cast ho) hu.le, ?_, ?_, h₁, h₂⟩
  · unfold side at hlow
    split at hlow
    · exact le_of_lt (by assumption)
    · split at hlow <;> cases hlow
  · unfold side at hhigh
    split at hhigh
    · cases hhigh
    · exact le_of_not_gt (by assumption)

end
end Mhd.RankOneKypRotationBridge
