import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayCalculus

/-! # A positive three-site cluster against a constant axial field

In coordinates centered at the pair of transverse sites, the third site
is one unit to the left. Each has unit strength. Subtract the unit
background at the center. The axial field now has a strict second-order
minimum, with no use of the sign of an off-axis continuation.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinShape

open ReplaySites Filter Topology

set_option autoImplicit false
noncomputable section

def profile (u : ℝ) := 1/(1+u)^2 + 2*u/radius u^3 - 1

def velocity (u : ℝ) := -2/(1+u)^3 + (2/radius u^3 - 6*u^2/radius u^5)

theorem value : profile 0 = 0 := by norm_num [profile,radius]

theorem first {u : ℝ} (h : 1+u ≠ 0) : HasDerivAt profile (velocity u) u := by
  have d := hasDerivAt_id' u
  have b := (radius_pos u).ne'
  have a := (hasDerivAt_const u (1:ℝ)).div ((d.const_add 1).pow 2) (pow_ne_zero _ h)
  have e := (d.const_mul 2).div ((ReplayCalculus.dr u).pow 3) (pow_ne_zero _ b)
  convert (a.add e).sub_const 1 using 1 <;> try rfl
  unfold velocity
  norm_num [Pi.pow_apply]
  field_simp
  ring

theorem flat : HasDerivAt profile 0 0 := by
  simpa [velocity,radius] using first (u := 0) (by norm_num)

theorem second : HasDerivAt (deriv profile) 6 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  have b := (radius_pos 0).ne'
  have e := (hasDerivAt_const (0:ℝ) (-2:ℝ)).div ((d.const_add 1).pow 3)
    (by norm_num)
  have l := (hasDerivAt_const (0:ℝ) (2:ℝ)).div ((ReplayCalculus.dr 0).pow 3)
    (pow_ne_zero _ b)
  have r := ((d.pow 2).const_mul 6).div ((ReplayCalculus.dr 0).pow 5) (pow_ne_zero _ b)
  have g : HasDerivAt velocity 6 0 := by
    convert e.add (l.sub r) using 1 <;> try rfl
    norm_num [radius]
  refine g.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with u hu
  exact (first (by linarith : 1+u ≠ 0)).deriv

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinShape
