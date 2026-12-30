import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsScale

/-! # A common analytic germ with fixed order after removing the radial factor

Removing t^m alone is legitimate jointly in both parameters and
unscaled height. The remaining germ has order 2m+1 in height at
the origin, even though the original equation vanishes on that axis.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsUniform

open BranchPairsMoments BranchPairsTaylor BranchPairsPacket BranchPairsSource BranchPairsScale
open Filter Topology Finset
open scoped ContDiff

set_option autoImplicit false
noncomputable section

abbrev W := (ℝ × ℝ) × ℝ

def V (z : ℝ) := z^2/(1+z^2)

theorem extract (m : ℕ) :
    ∃ G : W → ℝ, ContDiffAt ℝ ω G 0 ∧
      (∀ᶠ w : W in 𝓝 0, axial m w.1.1 w.1.2 w.2 = w.1.1^m * G w) ∧
      BranchCircleOrder.Coeff (fun z => G (0,z)) (2*m+1) 2 := by
  obtain ⟨g,ok,hg⟩ := joint m
  let u := fun w : W => arg w.1.1 w.2
  let G := fun w : W => 2*w.2*atom 1 (w.2^2) * ∑ j : Idx m,
    (BranchPairsTarget.target m).coeff j * (w.1.2^2)^(m-j.val) * V w.2^j.val * g j (u w)
  have u0 : u 0 = 0 := by simp [u,arg]
  have cu : ContDiffAt ℝ ω u 0 := by unfold u arg; fun_prop (disch := positivity)
  have ca : ContDiffAt ℝ ω (fun z : ℝ => atom 1 (z^2)) 0 :=
    (show ContDiffAt ℝ ω (atom 1) ((0:ℝ)^2) by simpa using smooth 1).comp
      (f := fun z : ℝ => z^2) 0 (by fun_prop)
  refine ⟨G,?_,?_,?_⟩
  · apply ContDiffAt.mul
    · exact (contDiffAt_const.mul contDiffAt_snd).mul
        (ca.comp (f := fun z : W => z.2) (0:W) contDiffAt_snd)
    apply ContDiffAt.sum
    intro j _
    have d : ContDiffAt ℝ ω (fun w => g j (u w)) 0 :=
      (show ContDiffAt ℝ ω (g j) (u 0) by rw [u0]; exact (ok j).1).comp 0 cu
    exact ContDiffAt.mul (by unfold V; fun_prop (disch := positivity)) d
  · have lim : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [u0] using cu.continuousAt.tendsto
    filter_upwards [lim.eventually hg] with w hw
    unfold G
    rw [axial,decompose,mul_left_comm (w.1.1^m),mul_sum _ _ (w.1.1^m)]
    congr 1
    apply sum_congr rfl
    intro j _
    have pow : w.1.1^(m-j.val)*w.1.1^j.val = w.1.1^m := by
      rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)]
    have rel : u w = w.1.1*V w.2 := by unfold u arg V; ring
    change _ * packet m j (u w) = _
    rw [hw,mul_pow]
    nth_rw 1 [rel]
    rw [mul_pow]
    linear_combination (BranchPairsTarget.target m).coeff j * (w.1.2^2)^(m-j.val)
      * V w.2^j.val * g j (u w) * pow
  let F := fun z : ℝ => 2*atom 1 (z^2)/(1+z^2)^m
  have c : ContDiffAt ℝ ω F 0 :=
    (contDiffAt_const.mul ca).div (by fun_prop) (by simp)
  have eq : ∀ᶠ z in 𝓝 (0:ℝ), G (0,z) = z^(2*m+1)*F z := by
    refine Eventually.of_forall fun z => ?_
    unfold G
    rw [sum_eq_single_of_mem (Fin.last m) (mem_univ _)]
    · simp [u,arg,V,F,BranchPairsTarget.top,(ok _).2,div_pow]
      ring
    intro j _ ne
    have lt : j.val < m := by
      have h := j.isLt
      have nz : j.val ≠ m := fun eq => ne (Fin.ext eq)
      omega
    simp [Nat.sub_ne_zero_of_lt lt]
  simpa [F,atom] using BranchCircleOrder.leading eq c

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsUniform
