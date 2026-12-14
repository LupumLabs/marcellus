import Mhd.Bridges.HallLayer.Values
import Mhd.Bridges.HallLayer.Wide

/-! Exact signed arithmetic for one five-layer stencil. -/

namespace Mhd.LayerCertificate

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallLayer

open Wide core.convert.num

private theorem i16_bound (x : I16) : |(FromI128I16.from x).val| ≤ 2 ^ 15 := by
  rw [FromI128I16.from_val_eq]
  exact abs_le.mpr ⟨x.hmin, le_of_lt x.hmax⟩

private theorem delta (x y : I32) :
    ∃ z, FromI128I32.from x - FromI128I32.from y = ok z ∧
      z.val = x.val - y.val ∧ |z.val| ≤ 2 ^ 32 := by
  obtain ⟨z, ez, vz, hz⟩ := difference _ _ (i32_bound x) (i32_bound y) (by decide)
  exact ⟨z, ez, by simpa using vz, hz⟩

private theorem flux_spec (l : I32) (m : I16) (r : I32) :
    ∃ z, flux l m r = ok z ∧ z.val = m.val * (r.val - l.val) ∧ |z.val| ≤ 2 ^ 47 := by
  obtain ⟨d, ed, vd, hd⟩ := delta r l
  obtain ⟨z, ez, vz, hz⟩ := product _ _ (i16_bound m) hd (by decide)
  exact ⟨z, by simp [flux, lift, ed, ez], by simpa [vd] using vz, hz⟩

private theorem narrow (ty : UScalarTy) (x : I128) {a : ℤ} (h : |x.val| ≤ a)
    (hx : a < 2 ^ 127) (hy : a < 2 ^ ty.numBits) :
    ∃ y, magnitude x = ok y ∧ ((UScalar.cast ty y).val : ℤ) = |x.val| := by
  obtain ⟨y, ey, vy⟩ := magnitude_spec x (abs_lt.mp (h.trans_lt hx)).1
  have hb : y.val < 2 ^ ty.numBits := by
    exact_mod_cast (vy.trans_lt (h.trans_lt hy))
  exact ⟨y, ey, by rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt hb, vy]⟩

/-- Each flux is bounded by 2^47, each bend by 2^48 and each residual numerator by
2^64 + 2^94. All casts and arithmetic are exact for every choice of input words. -/
theorem row_spec (p : Parameters) (ll l c r rr : Layer) :
    ∃ s, row p ll l c r rr = ok s ∧ Matches p ll l c r rr s := by
  obtain ⟨yl, eyl, vyl, hyl⟩ := flux_spec ll.trial_y l.material c.trial_y
  obtain ⟨yc, eyc, vyc, hyc⟩ := flux_spec l.trial_y c.material r.trial_y
  obtain ⟨yr, eyr, vyr, hyr⟩ := flux_spec c.trial_y r.material rr.trial_y
  obtain ⟨zl, ezl, vzl, hzl⟩ := flux_spec ll.trial_z l.material c.trial_z
  obtain ⟨zc, ezc, vzc, hzc⟩ := flux_spec l.trial_z c.material r.trial_z
  obtain ⟨zr, ezr, vzr, hzr⟩ := flux_spec c.trial_z r.material rr.trial_z
  have hq := u32_bound p.denominator
  obtain ⟨g, eg, vg, hg⟩ := product _ _ (i16_bound p.numerator) (i32_bound p.guide) (by decide)
  obtain ⟨dy, edy, vdy, hdy⟩ := delta c.trial_y c.initial_y
  obtain ⟨ay, eay, vay, hay⟩ := product _ _ hq hdy (by decide)
  obtain ⟨bendZ, ebz, vbz, hbz⟩ := difference _ _ hzr hzl (by decide)
  obtain ⟨gz, egz, vgz, hgz⟩ := product _ _ hg hbz (by decide)
  obtain ⟨ry, ery, vry, hry⟩ := difference _ _ hay hgz (by decide)
  obtain ⟨y, ey, vy⟩ := magnitude_spec ry (abs_lt.mp (hry.trans_lt (by decide))).1
  obtain ⟨dz, edz, vdz, hdz⟩ := delta c.trial_z c.initial_z
  obtain ⟨az, eaz, vaz, haz⟩ := product _ _ hq hdz (by decide)
  obtain ⟨bendY, eby, vby, hby⟩ := difference _ _ hyr hyl (by decide)
  obtain ⟨gy, egy, vgy, hgy⟩ := product _ _ hg hby (by decide)
  obtain ⟨rz, erz, vrz, hrz⟩ := sum _ _ haz hgy (by decide)
  obtain ⟨z, ez, vz⟩ := magnitude_spec rz (abs_lt.mp (hrz.trans_lt (by decide))).1
  obtain ⟨jy, ejy, vjy, hjy⟩ := difference _ _ hyr hyc (by decide)
  obtain ⟨my, emy, vmy⟩ := narrow .U64 _ hjy (by decide) (by decide)
  obtain ⟨jz, ejz, vjz, hjz⟩ := difference _ _ hzr hzc (by decide)
  obtain ⟨mz, emz, vmz⟩ := narrow .U64 _ hjz (by decide) (by decide)
  obtain ⟨k, ek, vk⟩ := narrow .U16 _ (i16_bound c.material) (by decide) (by decide)
  refine ⟨⟨y, z, UScalar.cast .U64 my, UScalar.cast .U64 mz, UScalar.cast .U16 k⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [row, lift, bind_tc_ok, eyl, eyc, eyr, ezl, ezc, ezr, eg, edy, eay, ebz, egz,
      ery, ey, edz, eaz, eby, egy, erz, ez, ejy, emy, ejz, emz, ek]
  · simpa only [vry, vay, widen_u32, vdy, vgz, vg, FromI128I16.from_val_eq, FromI128I32.from_val_eq,
      vbz, vzr, vzl, Fz] using vy
  · simpa only [vrz, vaz, widen_u32, vdz, vgy, vg, FromI128I16.from_val_eq, FromI128I32.from_val_eq,
      vby, vyr, vyl, Fy] using vz
  · simpa only [vjy, vyr, vyc, Fy] using vmy
  · simpa only [vjz, vzr, vzc, Fz] using vmz
  · simpa only [FromI128I16.from_val_eq] using vk

/-- info: 'Mhd.LayerCertificate.row_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms row_spec

end Mhd.LayerCertificate
