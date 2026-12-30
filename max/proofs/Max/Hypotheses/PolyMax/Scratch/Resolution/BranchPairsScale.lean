import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsSource

/-! # Splitting a root of exact order 2m+1 at a free scale

The squared reciprocal radii are 1+i·t. The axial coordinate is z.
At h=0 the leading coefficient is 2t^m. Observing z=h·y on the
perturbed family and removing 2h(t·h²)^m gives the target y·P(y²)
in the joint limit. The two parameters need no ordering.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsScale

open BranchPairsMoments BranchPairsTaylor BranchPairsPacket BranchPairsTarget BranchPairsSource
open Filter Topology
open scoped ContDiff

set_option autoImplicit false
noncomputable section

def arg (t z : ℝ) := t*z^2/(1+z^2)

def axial (m : ℕ) (t h z : ℝ) :=
  2*z*atom 1 (z^2)*value m (t*h^2) (arg t z)

def size (m : ℕ) (t h : ℝ) := 2*h*(t*h^2)^m

theorem flip (m : ℕ) (t h z : ℝ) : axial m t h (-z) = -axial m t h z := by
  simp [axial,arg]

theorem smooth_arg (t : ℝ) : ContDiffAt ℝ ω (arg t) 0 := by
  unfold arg
  fun_prop (disch := positivity)

theorem contact (m : ℕ) (t : ℝ) :
    BranchCircleOrder.Coeff (axial m t 0) (2*m+1) (2*t^m) := by
  obtain ⟨g,cg,base,eq⟩ := normalized (le_refl m)
  let G := fun z : ℝ => 2*t^m*atom 1 (z^2)*g (arg t z)/(1+z^2)^m
  have c : ContDiffAt ℝ ω G 0 := by
    have a : ContDiffAt ℝ ω (fun z : ℝ => atom 1 (z^2)) 0 :=
      (show ContDiffAt ℝ ω (atom 1) ((0:ℝ)^2) by simpa using smooth 1).comp
        (f := fun z : ℝ => z^2) 0 (by fun_prop)
    have d : ContDiffAt ℝ ω (fun z => g (arg t z)) 0 :=
      (show ContDiffAt ℝ ω g (arg t 0) by simpa [arg] using cg).comp 0 (smooth_arg t)
    exact ((contDiffAt_const.mul a).mul d).div (by fun_prop) (by simp)
  have lim : Tendsto (arg t) (𝓝 0) (𝓝 0) := by
    simpa [arg] using (smooth_arg t).continuousAt.tendsto
  have eq' : ∀ᶠ z in 𝓝 (0:ℝ), axial m t 0 z = z^(2*m+1)*G z := by
    filter_upwards [lim.eventually eq] with z hz
    rw [axial,zero_pow (by decide : 2 ≠ 0),mul_zero,unsplit,hz]
    unfold G arg
    rw [div_pow,mul_pow]
    ring
  simpa [G,arg,base,atom] using BranchCircleOrder.leading eq' c

theorem scaled (m : ℕ) (y : ℝ) :
    ∃ R : ℝ × ℝ → ℝ, ContDiffAt ℝ ω R 0 ∧ R 0 = odd m y ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 0, axial m z.1 z.2 (z.2*y) = size m z.1 z.2 * R z := by
  obtain ⟨G,cg,eq⟩ := extract m
  let v := fun z : ℝ × ℝ => y^2/(1+(z.2*y)^2)
  let u := fun z : ℝ × ℝ => arg z.1 (z.2*y)
  have u0 : u 0 = 0 := by simp [u,arg]
  have v0 : v 0 = y^2 := by simp [v]
  have cv : ContDiffAt ℝ ω v 0 := by unfold v; fun_prop (disch := positivity)
  have cu : ContDiffAt ℝ ω u 0 := by unfold u arg; fun_prop (disch := positivity)
  have a : ContDiffAt ℝ ω (fun z : ℝ × ℝ => atom 1 ((z.2*y)^2)) 0 :=
    (show ContDiffAt ℝ ω (atom 1) (((0:ℝ × ℝ).2*y)^2) by simpa using smooth 1).comp
      (f := fun z : ℝ × ℝ => (z.2*y)^2) 0 (by fun_prop)
  let R := fun z : ℝ × ℝ => y * atom 1 ((z.2*y)^2) * G (v z,u z)
  have c : ContDiffAt ℝ ω R 0 :=
    (contDiffAt_const.mul a).mul ((show ContDiffAt ℝ ω G (v 0,u 0)
      by rw [v0,u0]; exact (cg _).1).comp 0 (cv.prodMk cu))
  have lim : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [u0] using cu.continuousAt.tendsto
  refine ⟨R,c,?_,?_⟩
  · simp [R,u0,v0,odd,atom,(cg _).2]
  filter_upwards [lim.eventually eq] with z hz
  have rel : u z = z.1*z.2^2*v z := by unfold u arg v; ring
  change 2*(z.2*y)*atom 1 ((z.2*y)^2)*value m (z.1*z.2^2) (u z) = _
  rw [hz _ _ rel]
  unfold size R
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsScale
