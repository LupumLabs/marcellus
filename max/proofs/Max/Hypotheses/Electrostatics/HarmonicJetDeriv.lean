import Max.Hypotheses.Electrostatics.HarmonicJetBasic

/-! # Fréchet derivatives of the adjacent-plane model -/

namespace Max.Hypotheses.Electrostatics.HarmonicJet

set_option autoImplicit false
noncomputable section

open Complex Matrix

private theorem value_deriv (n : ℕ) (w : V →L[ℝ] ℂ) (u : V) :
    HasFDerivAt (fun v => α * w v ^ n) (first n (w u) • w) u := by
  simpa only [first, nsmul_eq_mul, smul_smul, ← mul_assoc, mul_comm α (n : ℂ)] using
    ((w.hasFDerivAt (x := u)).pow n).const_mul α

private theorem first_deriv (n : ℕ) (w : V →L[ℝ] ℂ) (u : V) :
    HasFDerivAt (fun v => first n (w v)) (second n (w u) • w) u := by
  simpa only [first, second, nsmul_eq_mul, smul_smul] using
    ((w.hasFDerivAt (x := u)).pow (n - 1)).const_mul ((n : ℂ) * α)

def differential (p q : ℕ) (u : V) : V →L[ℝ] ℝ :=
  reCLM.comp (first p (plane 0 1 u) • plane 0 1) +
    reCLM.comp (first q (plane 1 2 u) • plane 1 2)

theorem hasFDerivAt_potential (p q : ℕ) (u : V) :
    HasFDerivAt (potential p q) (differential p q u) u :=
  (reCLM.hasFDerivAt.comp u (value_deriv p (plane 0 1) u)).add
    (reCLM.hasFDerivAt.comp u (value_deriv q (plane 1 2) u))

theorem fderiv_potential (p q : ℕ) (u v : V) :
    fderiv ℝ (potential p q) u v = grad p q u ⬝ᵥ v := by
  rw [(hasFDerivAt_potential p q u).fderiv, vec3_dotProduct]
  simp [differential, grad, plane_apply]
  ring

def jacobian (p q : ℕ) (u : V) : V →L[ℝ] V :=
  let L := second p (plane 0 1 u) • plane 0 1
  let R := second q (plane 1 2 u) • plane 1 2
  ContinuousLinearMap.pi ![reCLM.comp L, reCLM.comp R - imCLM.comp L, -(imCLM.comp R)]

theorem hasFDerivAt_grad (p q : ℕ) (u : V) : HasFDerivAt (grad p q) (jacobian p q u) u := by
  have hL := first_deriv p (plane 0 1) u
  have hR := first_deriv q (plane 1 2) u
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · exact reCLM.hasFDerivAt.comp u hL
  · exact (reCLM.hasFDerivAt.comp u hR).sub (imCLM.hasFDerivAt.comp u hL)
  · exact (imCLM.hasFDerivAt.comp u hR).neg

theorem fderiv_grad (p q : ℕ) (u v : V) :
    fderiv ℝ (grad p q) u v = (hessian p q u).mulVec v := by
  rw [(hasFDerivAt_grad p q u).fderiv]
  funext i
  rw [Matrix.mulVec, vec3_dotProduct]
  fin_cases i <;> simp [jacobian, hessian, block, plane_apply] <;> ring

end
end Max.Hypotheses.Electrostatics.HarmonicJet
