import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinData

/-! # Every equilibrium lies on the symmetry axis

The in-plane equation supplies the actual signed mass fraction
without assuming a sign on the transverse coordinate. The squared
charge test contradicts the off-axis lower bound.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinAxis

open Electrostatics BranchPairsRayTwinData BranchPairsRayTwinWeights BranchPairsRayTwinHeight

set_option autoImplicit false
noncomputable section


variable {A : ℝ} {v : Space}

private theorem normalize {W y x U t r : ℝ} (rp : 0 < r)
    (ap : 0 < A) (up : 0 < U) (rel : U = 1-A⁻¹*y) (xt : x = t*U)
    (ax : W*y + load A 2 / r^3 * (y-A) = 0)
    (rad : r^2 = (y-A)^2+x^2) :
    (1-A⁻¹)^4 = 2*W^2*y^2*U^4*(1+(A⁻¹)^2*t^2)^3 := by
  have e : A-y = A*U := by rw [rel]; field_simp
  have hq : load A 2 ^ 2 * 2 = (A-1)^4 := by
    change ((A-1)^2/Real.sqrt 2)^2*2 = (A-1)^4
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have rr : r^2 = U^2*A^2*(1+(A⁻¹)^2*t^2) := by
    rw [rad,← neg_sub A y,e,xt]
    field_simp
  have eq : W*y*r^3 = load A 2 * (A*U) := by
    rw [← e]
    field_simp at ax
    linarith only [ax]
  have eq2 := congrArg (fun z : ℝ => 2*z^2) eq
  simp only [mul_pow,← pow_mul] at eq2
  rw [show 3*2 = 2*3 by rfl,pow_mul,rr] at eq2
  apply mul_left_cancel₀ (show A^6*U^2 ≠ 0 by positivity)
  calc
    _ = (A-1)^4*A^2*U^2 := by field_simp
    _ = _ := by rw [← hq]; linear_combination -eq2

theorem axis (h : Range A) (root : Equilibrium (site A) (load A) v) : v 1 = 0 := by
  by_contra xn
  have ap : 0 < A := by linarith [h.lo]
  have loc := locate h root
  let a := dist v (site A 0)
  let b := dist v (site A 1)
  let c := dist v (site A 2)
  let W := 1/a^3 + 1/b^3
  let U := 1-A⁻¹*v 0
  let t := v 1/U
  have pa : 0 < a := dist_pos.mpr (root.1 0)
  have pb : 0 < b := dist_pos.mpr (root.1 1)
  have pc : 0 < c := dist_pos.mpr (root.1 2)
  have up : 0 < U := sub_pos.mpr (by rw [← div_eq_inv_mul]; exact (div_lt_one ap).mpr loc.ya)
  have xt : v 1 = t*U := (div_mul_cancel₀ _ up.ne').symm
  have mid : W * v 0 + load A 2 / c^3 * (v 0-A) = 0 := by
    rw [show W = 1/a^3+1/b^3 from rfl,add_mul]
    exact (by simpa [a,b,c,site,atY] using equate root 0)
  have pair : Pair (v 1) (v 0) t U W a b := by
    refine ⟨pa,pb,?_,?_,xn,xt,up,rfl,?_⟩
    · simp [a,BranchPairsRayTwinData.sq,site,loc.plane,add_comm]
    · simp [b,BranchPairsRayTwinData.sq,site,loc.plane,add_comm]
    have sub : 1/a^3*(v 1-1)+1/b^3*(v 1- -1)+load A 2 / c^3 * v 1 = 0 :=
      by simpa [a,b,c,site,atY] using equate root 1
    have f : W* (v 1) + load A 2/c^3 * v 1 = 1/a^3-1/b^3 := by
      unfold W
      linarith only [sub]
    have e : A-v 0 = A*U := by unfold U; field_simp
    apply mul_right_cancel₀ (show A*U ≠ 0 by positivity)
    rw [← f]
    linear_combination (v 1)*mid - (W*A)*xt + (W+load A 2/c^3)*(v 1)*e
  obtain ⟨R,w,S⟩ := shape pair
  obtain ⟨T,pitch⟩ := exists_pitch
    (show 1/3 < A⁻¹ by rw [← one_div]; exact one_div_lt_one_div_of_lt ap h.hi)
    (inv_lt_one_of_one_lt₀ (by linarith [h.lo]))
  refine exclude pitch loc.yp up rfl S (normalize pc ap up rfl xt mid ?_)
  simp [c,BranchPairsRayTwinData.sq,site,atY,loc.plane]

theorem line (h : Range A) (root : Equilibrium (site A) (load A) v) :
    v = atY (v 0) := by
  ext i
  fin_cases i <;> simp [atY,axis h root,(locate h root).plane]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinAxis
