import Mhd.Generated.HallLayer

/-! Integer values for one five-layer stencil. -/

namespace Mhd.LayerCertificate

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallLayer

def Fy (l c r : Layer) : ℤ := c.material.val * (r.trial_y.val - l.trial_y.val)

def Fz (l c r : Layer) : ℤ := c.material.val * (r.trial_z.val - l.trial_z.val)

structure Matches (p : Parameters) (ll l c r rr : Layer) (s : Sample) : Prop where
  residual_y : (s.residual_y.val : ℤ) =
    |(p.denominator.val : ℤ) * (c.trial_y.val - c.initial_y.val) -
      p.numerator.val * p.guide.val * (Fz c r rr - Fz ll l c)|
  residual_z : (s.residual_z.val : ℤ) =
    |(p.denominator.val : ℤ) * (c.trial_z.val - c.initial_z.val) +
      p.numerator.val * p.guide.val * (Fy c r rr - Fy ll l c)|
  jump_y : (s.jump_y.val : ℤ) = |Fy c r rr - Fy l c r|
  jump_z : (s.jump_z.val : ℤ) = |Fz c r rr - Fz l c r|
  material : (s.material.val : ℤ) = |c.material.val|

private theorem cast_nonneg (x : I128) (hx : 0 ≤ x.val) :
    ((IScalar.hcast .U128 x).val : ℤ) = x.val := by
  have h : x.val < 2 ^ 127 := x.hmax
  rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt hx, Int.toNat_of_nonneg hx]
  change x.val < 2 ^ 128
  omega

theorem magnitude_spec (x : I128) (hx : -(2 ^ 127) < x.val) :
    ∃ y, magnitude x = ok y ∧ (y.val : ℤ) = |x.val| := by
  unfold magnitude
  split
  · rename_i h
    change x.val < 0 at h
    obtain ⟨z, ez, vz⟩ := spec_imp_exists (HNeg.hNeg.step x (by rw [IScalar.min]; exact hx.ne'))
    refine ⟨_, by rw [ez, bind_tc_ok], ?_⟩
    rw [cast_nonneg z (by omega), vz, abs_of_neg h]
  · rename_i h
    change ¬ x.val < 0 at h
    exact ⟨_, rfl, (cast_nonneg x (le_of_not_gt h)).trans (abs_of_nonneg (le_of_not_gt h)).symm⟩

end Mhd.LayerCertificate
