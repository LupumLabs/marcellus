import Navier.Analysis.ShearColumnBlockLift

/-!
# Signed curvature on four coupled axes

The ordered axes are the real phases selected at (1,0), (2,0),
(1,2) and (2,2). M rounds the negative of the main symmetric form
in millionths. The Schur test subtracts 160010 ticks from every
diagonal. Each measured entry may cost one tick, leaving six ticks
above 0.16 for work against tangent residuals.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block

open BranchWork Navier.Shear.Joint.Schur
open scoped InnerProductSpace

set_option autoImplicit false

/-- The integer centers of the entry enclosures, with reversed sign. -/
def M : Fin 4 → Fin 4 → ℤ :=
  ![![674491,47761,24839,30687],
    ![47761,251851,-2797,11794],
    ![24839,-2797,197955,-27492],
    ![30687,11794,-27492,207950]]

def entry (i k : Fin 4) := M i k - if i = k then 160010 else 0

theorem verified : (∀ i k, entry i k = entry k i) ∧
    check integerStep (List.finRange 4) entry = true := by
  decide +kernel

noncomputable section

variable {H V X W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {j : Jet H V X W} {c : Trial H V X W}
  {u : Fin 4 → V} {w : V}

/-- The measured work includes the scalar launch price and both base
adjoints. It excludes all work against tangent residuals. -/
def measured (j : Jet H V X W) (c : Trial H V X W) (u : Fin 4 → V) (i k : Fin 4) :=
  -0.192 * (if i = k then 1 else 0) - ⟪j.r₀ (u i),j.r₀ (u k)⟫_ℝ / 0.768 -
    (⟪c.adjoint,j.NB (u i) (u k)⟫_ℝ + ⟪c.adjoint,j.NB (u k) (u i)⟫_ℝ)/2 -
    (⟪c.p,j.NU (u i) (u k)⟫_ℝ + ⟪c.p,j.NU (u k) (u i)⟫_ℝ)/2

/-- Zero out precisely the four residuals paired against tangent
adjoints, so that Jet.curvature applies to the measured part. -/
private def mainJet (j : Jet H V X W) : Jet H V X W :=
  { j with RB := 0, RU := 0, t₀ := LinearMap.id, a₀ := (0.384:ℝ)⁻¹ • j.r₀ }

private theorem mainForm (j : Jet H V X W) (c : Trial H V X W) (w h : V) :
    (mainJet j).form c w h =
      -0.192 * ⟪w,h⟫_ℝ - ⟪j.r₀ w,j.r₀ h⟫_ℝ / 0.768 -
        ⟪c.adjoint,j.NB w h⟫_ℝ - ⟪c.p,j.NU w h⟫_ℝ := by
  simp only [Jet.form,Jet.mismatch,mainJet,LinearMap.zero_apply,LinearMap.id_apply,
    LinearMap.smul_apply,sub_self,inner_zero_right,add_zero,sub_zero]

private theorem mainSym (basis : Orthonormal ℝ u) (i k : Fin 4) :
    (mainJet j).sym c u i k = measured j c u i k := by
  rw [Jet.sym,mainForm,mainForm,real_inner_comm (u i) (u k),
    real_inner_comm (j.r₀ (u i)) (j.r₀ (u k)),orthonormal_iff_ite.mp basis]
  unfold measured
  ring

private theorem mainBound (basis : Orthonormal ℝ u)
    (interval : ∀ i k, |1000000 * measured j c u i k + M i k| ≤ 1)
    (x : Fin 4 → ℝ) (assemble : w = ∑ i, x i • u i) (mass : ‖w‖^2 = ∑ i, (x i)^2) :
    (mainJet j).form c w w ≤ -0.160006*‖w‖^2 := by
  refine (mainJet j).curvature c u (List.finRange 4) entry (scale := 1000000)
    (by norm_num) (List.nodup_finRange _) (fun i _ k _ => verified.1 i k)
    verified.2 ?_ x (by rwa [List.toFinset_finRange]) (by rwa [List.toFinset_finRange])
  intro i _
  rw [List.toFinset_finRange]
  apply le_trans (b := ∑ k : Fin 4, ((1:ℝ) - if i = k then 160010 else 0))
  · refine Finset.sum_le_sum fun k _ => ?_
    have h := interval i k
    by_cases eq : i = k
    · simp only [charge,entry,eq,if_true,Int.cast_sub,mainSym basis] at h ⊢
      norm_num only [Int.cast_ofNat]
      linarith only [(abs_le.mp h).2]
    · simp only [charge,entry,if_neg eq,sub_zero,mainSym basis]
      rwa [add_comm]
  · norm_num [Finset.sum_sub_distrib]

theorem pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    |⟪x,y⟫_ℝ| ≤ a*b :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

/-- All four omitted pairings are bounded in absolute value. -/
theorem curvature (basis : Orthonormal ℝ u)
    (interval : ∀ i k, |1000000 * measured j c u i k + M i k| ≤ 1)
    (x : Fin 4 → ℝ) (assemble : w = ∑ i, x i • u i) (mass : ‖w‖^2 = ∑ i, (x i)^2)
    (s : Slope j w) (start : ‖w-j.t₀ w‖ ≤ 0.000000000001*‖w‖)
    (velocity : ‖j.RB w‖ ≤ 0.000000021*‖w‖) (scalar : ‖j.RU w‖ ≤ 0.00000027*‖w‖)
    (launch : ‖j.mismatch w‖ ≤ 0.000000000001*‖w‖) :
    j.form c w w ≤ -0.16*‖w‖^2 := by
  have main := mainBound basis interval x assemble mass
  rw [mainForm] at main
  rw [Jet.form]
  linarith only [main,(abs_le.mp (pair s.trace start)).2,(abs_le.mp (pair s.adjoint velocity)).1,
    (abs_le.mp (pair s.reverse scalar)).1,(abs_le.mp (pair s.detector launch)).1,sq_nonneg ‖w‖]

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.verified' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.verified

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.pair

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.curvature' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.curvature
