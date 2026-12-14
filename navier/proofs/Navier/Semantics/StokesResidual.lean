import Navier.Semantics.TransientStokes

/-! Finite complete-pair error bounds with explicit inverse witnesses.

The witnesses solve three stated linear equations. Their existence, certified
native construction, gauged pressure coercivity and continuum accuracy are not
assumed to follow from a small recursive solver residual.
-/

namespace Navier.Semantics.StokesResidual

open TransientStokes

noncomputable section

variable {cells faces links walls : ℕ}

theorem momentum_error (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces) (alpha : ℝ)
    (u exact b : Fin faces → ℝ) (pressure exactPressure : Fin cells → ℝ)
    (solved : helmholtz m alpha exact + p.gradient exactPressure = b) :
    helmholtz m alpha (u - exact) + p.gradient (pressure - exactPressure) =
      helmholtz m alpha u + p.gradient pressure - b := by
  rw [← solved, map_sub]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, CartesianProjection.Model.gradient]
  ring

/-- The H-dual residual, minimum divergence lift and pressure-gradient lift
identify the H-inverse and Schur-inverse quadratic forms without choosing a solver. -/
theorem complete_pair_error
    (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces) (alpha : ℝ) (ha : 0 < alpha)
    (e r z ell w : Fin faces → ℝ) (q psi : Fin cells → ℝ)
    (momentum : helmholtz m alpha e + p.gradient q = r)
    (dual : helmholtz m alpha z = r)
    (lift : helmholtz m alpha ell = -p.gradient psi)
    (divergence : p.divergence ell = p.divergence e)
    (pressure : helmholtz m alpha w = p.gradient q)
    (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hr : metric m alpha z z ≤ a ^ 2)
    (hd : metric m alpha ell ell ≤ b ^ 2) :
    metric m alpha e e ≤ a ^ 2 + b ^ 2 ∧
      metric m alpha w w ≤ (a + b) ^ 2 := by
  let y := e - ell
  have closed : p.divergence y = 0 := by
    dsimp [y]
    rw [divergence_sub, divergence, sub_self]
  have yl : metric m alpha y ell = 0 := by
    have h := gradient_orthogonal p y psi closed
    simpa [metric, lift, dot, Finset.sum_neg_distrib] using congrArg Neg.neg h
  have yw : metric m alpha y w = 0 := by
    simpa [metric, pressure] using gradient_orthogonal p y q closed
  have reconstruction : e + w = z := by
    apply helmholtz_injective m alpha ha
    simpa only [map_add, pressure, dual] using momentum
  have ye : metric m alpha y e = metric m alpha y y := by
    have h := metric_sub m alpha y e ell
    change metric m alpha y y = metric m alpha y e - metric m alpha y ell at h
    rw [yl, sub_zero] at h
    exact h.symm
  have yz : metric m alpha y z = metric m alpha y y := by
    rw [← reconstruction, metric_add, ye, yw, add_zero]
  have yy : metric m alpha y y ≤ metric m alpha z z := by
    have cs := metric_cauchy m alpha ha.le y z
    rw [yz] at cs
    have hy := metric_nonnegative m alpha ha.le y
    have hz := metric_nonnegative m alpha ha.le z
    nlinarith
  have el : metric m alpha e ell = metric m alpha ell ell := by
    have h := metric_sub m alpha ell e ell
    rw [metric_symm m alpha y ell] at yl
    change metric m alpha ell y = metric m alpha ell e - metric m alpha ell ell at h
    rw [yl, metric_symm m alpha ell e] at h
    linarith
  have decomposition : metric m alpha y y =
      metric m alpha e e - metric m alpha ell ell := by
    dsimp [y]
    rw [metric_difference, el]
    ring
  have zz : metric m alpha (z - y) (z - y) ≤ a ^ 2 := by
    rw [metric_difference, metric_symm m alpha z y, yz]
    have hy := metric_nonnegative m alpha ha.le y
    linarith
  have returned : w = (z - y) - ell := by
    rw [← reconstruction]
    dsimp [y]
    abel
  constructor
  · linarith
  · rw [returned]
    exact metric_difference_bound m alpha ha.le (z - y) ell a b ha0 hb0 zz hd

end
end Navier.Semantics.StokesResidual

/-- info: 'Navier.Semantics.StokesResidual.momentum_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.StokesResidual.momentum_error

/-- info: 'Navier.Semantics.StokesResidual.complete_pair_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.StokesResidual.complete_pair_error
