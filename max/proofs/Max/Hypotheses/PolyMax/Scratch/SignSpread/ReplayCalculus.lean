import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayAxis

/-! # The scalar fold at the origin

The derivative of the demanded charge has the sign of the axial
eigenvalue at equilibrium. That eigenvalue vanishes simply with
derivative 18. At the center this derivative is unchanged when the
inserted charge is held fixed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayCalculus

open Electrostatics ReplaySites ReplayAxis Filter Topology

set_option autoImplicit false
noncomputable section

variable {s : ℝ}

theorem dr (s : ℝ) : HasDerivAt radius (s / radius s) s := by
  have h := (((hasDerivAt_id' s).pow 2).const_add 1).sqrt
    (show 1 + s^2 ≠ 0 by positivity)
  convert h using 1 <;> try rfl
  simp only [radius,Pi.pow_apply]
  ring

theorem dd (h : Inside s) :
    HasDerivAt demand ((1-s)^2 * axial s (demand s)) s := by
  have a : 0 < 1-s := sub_pos.mpr h.2
  have b : 0 < s+1/2 := by linarith [h.1]
  have c := radius_pos s
  have x := hasDerivAt_id' s
  have l := (hasDerivAt_const s ((1:ℝ)/4)).div ((x.add_const (1/2)).pow 2)
    (pow_ne_zero 2 b.ne')
  have r := (x.const_mul 6).div ((dr s).pow 3) (pow_ne_zero 3 c.ne')
  have d := ((x.const_sub 1).pow 2).mul (l.add r)
  convert d using 1 <;> try rfl
  simp only [demand,axial,base,background,Pi.pow_apply,Pi.div_apply,Pi.add_apply]
  generalize s+1/2 = z at b ⊢
  field_simp
  ring

theorem stationary : HasDerivAt demand 0 0 := by
  simpa only [center.1,center.2.1,mul_zero] using dd near.self_of_nhds

theorem slope {f : ℝ → ℝ} (h : HasDerivAt f 0 0) (v : f 0 = 1) :
    HasDerivAt (fun s => axial s (f s)) 18 0 := by
  have x := hasDerivAt_id' (0:ℝ)
  have a := h.div ((x.const_sub 1).pow 3) (by norm_num)
  have b := (hasDerivAt_const (0:ℝ) ((1:ℝ)/4)).div ((x.add_const (1/2)).pow 3) (by norm_num)
  have c := (hasDerivAt_const (0:ℝ) (6:ℝ)).div ((dr 0).pow 3) (by norm_num [radius])
  have d := ((x.pow 2).const_mul 18).div ((dr 0).pow 5) (by norm_num [radius])
  convert ((((a.add b).const_mul (-2)).add c).sub d) using 1 <;> try rfl
  norm_num [v,radius]

theorem transverse :
    ∀ᶠ s in 𝓝 (0:ℝ), side s (demand s) ≠ 0 ∧ normal s (demand s) ≠ 0 := by
  have a : ContinuousAt (fun s => side s (demand s)) 0 := by
    have hd := stationary.continuousAt
    have hr := (dr 0).continuousAt
    unfold side base
    fun_prop (disch := norm_num [radius])
  have b : ContinuousAt (fun s => normal s (demand s)) 0 := by
    have hd := stationary.continuousAt
    have hr := (dr 0).continuousAt
    unfold normal base
    fun_prop (disch := norm_num [radius])
  exact (a.eventually_ne (by rw [center.1,center.2.2.1]; norm_num)).and
    (b.eventually_ne (by rw [center.1,center.2.2.2]; norm_num))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayCalculus
