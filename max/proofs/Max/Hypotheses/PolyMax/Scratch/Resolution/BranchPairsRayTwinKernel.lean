import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinSix

/-! # No hidden zero eigenvalue at any of the six points

At a planar hit, failure of the three-dimensional derivative forces
the radial score to be stationary. At a nonplanar hit, the first
component forces the derivative of the radial term to vanish.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinKernel

open BranchPairsRayTwinCurve BranchPairsRayTwinRadii BranchPairsRayTwinModel
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section


variable {h r : ℝ} {v w : Space}

def shot (h r : ℝ) := second h r ^ 2 / (2*h^3+r^3) + third h r ^ 2 / (2+r^3)

set_option maxHeartbeats 900000 in
theorem identity (hp : 0 < h) (rp : 0 < r) :
    r * deriv (score h) r = 2*score h r - 6*r^5*shot h r := by
  rw [(slope hp rp).deriv,BranchPairsRayTwinCurve.eval,score,shot,second,third,bump,bump]
  norm_num
  field_simp
  ring

theorem tangent (hp : 0 < h) (rp : 0 < r) (m : ℝ)
    (eq : D h w + r^3 • w = (3*r^5*m) • v) :
    (r^3 - axial h) * w 0 = 3*r^5*m*(v 0) ∧
    w 1 = 3*r^5*m*(v 1)/(2*h^3+r^3) ∧ w 2 = 3*r^5*m*(v 2)/(2+r^3) := by
  have f (i : Fin 3) := congrArg (fun y : Space => y i) eq
  refine ⟨?_,?_,?_⟩
  · have a := f 0
    simp [D,BranchPairsRayTwinDerivative.diagonal] at a
    linarith only [a]
  · have b := f 1
    simp [D,BranchPairsRayTwinDerivative.diagonal] at b
    field_simp
    linarith only [b]
  have c := f 2
  simp [D,BranchPairsRayTwinDerivative.diagonal] at c
  field_simp
  linarith only [c]

theorem clear (g : Radii h) (root : Root h v)
    (eq : D h w + (‖v‖⁻¹)^3 • w = (3*(‖v‖⁻¹)^5*⟪v,w⟫) • v) : w = 0 := by
  let r := ‖v‖⁻¹
  let m := ⟪v,w⟫
  obtain ⟨rp,id,len,_⟩ := read g.positive root (r := r) rfl
  obtain ⟨a,b,c⟩ := tangent g.positive rp m eq
  have one : v 1 = second h r := congrArg (fun z : Space => z 1) id
  have two : v 2 = third h r := congrArg (fun z : Space => z 2) id
  have dot : m = v 0*w 0 + 3*r^5*m*shot h r := by
    change ⟪v,w⟫ = _
    rw [PiLp.inner_apply,Fin.sum_univ_three]
    simp [b,c,one,two,shot]
    ring
  have kill : m = 0 := by
    by_contra ne
    by_cases fst : v 0 = 0
    · have hit : level h r := ⟨rp,by simpa [fst] using len⟩
      have corr : 3*r^5 * shot h r = 1 := by
        apply mul_left_cancel₀ ne
        rw [fst,zero_mul] at dot
        linarith only [dot]
      have der := identity g.positive rp
      rw [hit.2] at der
      exact g.simple _ hit (mul_eq_zero.mp (show r * deriv (score h) r = 0 by
        linarith only [corr,der]) |>.resolve_left rp.ne')
    have pole : r^3 = axial h := by
      unfold r
      rw [(BranchPairsRayTwinSix.pole_root g v root fst).1,g.equation]
      rfl
    rw [pole,sub_self,zero_mul] at a
    exact (mul_ne_zero (mul_ne_zero (by positivity) ne) fst) a.symm
  rw [kill] at a b c dot
  simp only [mul_zero,zero_mul,zero_div,add_zero] at a b c dot
  have first : w 0 = 0 := by
    by_cases fst : v 0 = 0
    · have hit : level h r := ⟨rp,by simpa [fst] using len⟩
      have le := g.below r ((g.complete _).mp hit)
      have ne : r^3 ≠ axial h := by
        change r^3 ≠ 2+2*h^3
        rw [← g.equation]
        exact (pow_lt_pow_left₀ (le.trans g.high) rp.le (by decide : (3:ℕ) ≠ 0)).ne
      exact (mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr ne)
    exact (mul_eq_zero.mp dot.symm).resolve_left fst
  ext i
  fin_cases i <;> simp [first,b,c]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinKernel
