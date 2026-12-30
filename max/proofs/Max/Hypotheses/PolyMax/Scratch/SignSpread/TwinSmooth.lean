import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinModel

/-! # A common neighborhood where the two small parameters are independent

All derivatives here are taken on a regular extension through the
vanishing scale. The formulas are used physically only at positive scale.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinSmooth

open TwinJet TwinShape TwinLayout TwinModel ReplaySites Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {m k : ℕ} {g h : Fin m}

theorem offset_smooth (k : ℕ) (ne : h ≠ g) :
    ContDiffAt ℝ 2 (fun x : TwinJet.Box => remote k h (atRow g x) x.1) (0,0,0) := by
  have a : center g - center h ≠ 0 := sub_ne_zero.mpr (centers.ne ne.symm)
  have b : (center g - center h)^2 + (0:ℝ)^2 ≠ 0 := by positivity
  have c : offset h (atRow g (0,0,0)) 0 ≠ 0 := by simpa [offset,position] using a
  have d : ContDiffAt ℝ 2 (fun x : TwinJet.Box => offset h (atRow g x) x.1) (0,0,0) := by
    unfold offset atRow location
    fun_prop
  have e : ContDiffAt ℝ 2 (fun x : TwinJet.Box => |offset h (atRow g x) x.1|) (0,0,0) := by
    simpa only [Real.norm_eq_abs] using d.norm ℝ c
  have l : ContDiffAt ℝ 2 (fun x : TwinJet.Box => sideDist h (atRow g x) x.1) (0,0,0) := by
    unfold sideDist
    apply ContDiffAt.sqrt
    · unfold atRow location
      fun_prop
    rw [position]
    exact b
  have f : sideDist h (atRow g (0,0,0)) 0 ≠ 0 := by
    rw [sideDist,position]
    positivity
  have st : ContDiffAt ℝ 2 (atRow g) (0,0,0) := by unfold atRow location; fun_prop
  unfold remote
  exact ((contDiffAt_fst.pow 2).mul contDiffAt_const).mul
    ((d.div (e.pow 3) (pow_ne_zero _ (abs_ne_zero.mpr c))).add
      ((contDiffAt_const.mul (st.sub contDiffAt_const)).div (l.pow 3) (pow_ne_zero _ f)))

theorem poles_smooth (k : ℕ) (g : Fin m) :
    ContDiffAt ℝ 2 (fun x : TwinJet.Box => poles k (atRow g x) x.2.1) (0,0,0) := by
  have st : ContDiffAt ℝ 2 (atRow g) (0,0,0) := by unfold atRow location; fun_prop
  unfold poles
  apply ContDiffAt.add
  · apply ContDiffAt.div
    · fun_prop
    · exact (contDiffAt_const.sub st).pow 2
    rw [position]
    exact pow_ne_zero _ (show 2-center g ≠ 0 by linarith [nonpos g])
  apply ContDiffAt.sum
  intro j _
  apply contDiffAt_const.div ((contDiffAt_const.sub st).pow 2)
  rw [position]
  exact pow_ne_zero _ (show label j-center g ≠ 0 by linarith [right j,nonpos g])

theorem start_smooth (k : ℕ) (g : Fin m) : ContDiffAt ℝ 2 (start k g) (0,0,0) := by
  unfold start
  apply ContDiffAt.add
  · refine ContDiffAt.sub ?_ (poles_smooth k g)
    unfold profile radius
    fun_prop (disch := norm_num)
  apply ContDiffAt.sum
  intro h hh
  exact offset_smooth k (Finset.mem_erase.mp hh).1

theorem origin (g : Fin m) (j : Fin k) : ContDiffAt ℝ 2 (turn g j) (0,0,0) := by
  refine ContDiffAt.mul ?_ (start_smooth k g)
  unfold atRow location
  fun_prop

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinSmooth
