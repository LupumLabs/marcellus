import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsHomogeneous
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsScale

/-! # A normalized chart outside the collision window

Write h=ηz and probe the field at height zy with y near one. The
normalized limit is 2y^(2m+1). Differentiating in y at fixed η and z
therefore measures the actual height derivative at fixed h.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsOuter

open BranchPairsScale BranchPairsTaylor
open Filter Topology
open scoped ContDiff

set_option autoImplicit false
noncomputable section

abbrev Params := (ℝ × ℝ) × ℝ

abbrev W := Params × ℝ

theorem joint (m : ℕ) :
    ∃ U : W → ℝ, ContDiffAt ℝ ω U (0,1) ∧ (∀ y, U (0,y) = 2*y^(2*m+1)) ∧
      ∀ᶠ w : W in 𝓝 (0,1),
        axial m w.1.1.1 (w.1.1.2*w.1.2) (w.1.2*w.2) =
          w.1.1.1^m * w.1.2^(2*m+1) * U w := by
  obtain ⟨G,cg,base,eq⟩ := BranchPairsHomogeneous.joint m
  let v := fun w : W => w.2^2/(1+(w.1.2*w.2)^2)
  let u := fun w : W => arg w.1.1.1 (w.1.2*w.2)
  let U := fun w : W => 2*w.2 * atom 1 ((w.1.2*w.2)^2) * G ((w.1.1.2^2,v w),u w)
  have z (y) : u (0,y) = 0 := by simp [u,arg]
  have cv : ContDiffAt ℝ ω v (0,1) := by unfold v; fun_prop (disch := positivity)
  have cu : ContDiffAt ℝ ω u (0,1) := by unfold u arg; fun_prop (disch := positivity)
  have ca : ContDiffAt ℝ ω (fun w : W => atom 1 ((w.1.2*w.2)^2)) (0,1) :=
    (show ContDiffAt ℝ ω (atom 1) (((0:Params).2*1)^2) by simpa using smooth 1).comp
      (f := fun w : W => (w.1.2*w.2)^2) (0,1) (by fun_prop)
  refine ⟨U,?_,?_,?_⟩
  · have cont : ContDiffAt ℝ ω G ((((0:Params).1.2)^2,v (0,1)),u (0,1)) := by
      rw [z]
      exact cg _ _
    exact ((contDiffAt_const.mul contDiffAt_snd).mul ca).mul (cont.comp
      (f := fun w : W => ((w.1.1.2^2,v w),u w)) (0,1)
        (((show ContDiffAt ℝ ω (fun w : W => w.1.1.2^2) (0,1) by fun_prop).prodMk cv).prodMk cu))
  · intro y
    simp [U,z,v,base,atom]
    ring
  have lim : Tendsto u (𝓝 (0,1)) (𝓝 0) := by simpa only [z] using cu.continuousAt.tendsto
  filter_upwards [lim.eventually eq] with w hw
  have rel : u w = w.1.1.1*w.1.2^2*v w := by unfold u arg v; ring
  have mul : w.1.1.1*(w.1.1.2*w.1.2)^2 = w.1.1.1*w.1.2^2*w.1.1.2^2 := by ring
  change 2*(w.1.2*w.2)*atom 1 ((w.1.2*w.2)^2)*BranchPairsSource.value m
    (w.1.1.1*(w.1.1.2*w.1.2)^2) (u w) = _
  rw [mul,hw _ _ _ rel]
  unfold U
  rw [mul_pow]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsOuter
