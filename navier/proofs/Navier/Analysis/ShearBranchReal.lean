import Navier.Analysis.ShearBranch

/-!
# A larger radius from real adjoint bounds

A smaller free adjoint and a sharper real normalization estimate allow
a wider adjoint box. The same residual argument works with weight 250.
The four scalar checks are kept separate from the operator inequalities.
-/

namespace Navier.Shear.Nonlinear.MildSystem

set_option autoImplicit false
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : MildSystem X) {ε δ : ℝ} {z y : X × X}

structure RealBounds : Prop where
  p_le : ‖D.p‖ ≤ 12
  seed_le : ‖D.N D.p‖ ≤ 150
  lip : ∀ ψ φ : X, ‖ψ - D.p‖ ≤ 0.4 → ‖φ - D.p‖ ≤ 0.4 →
    ‖D.N ψ - D.N φ‖ ≤ 206 * ‖ψ - φ‖
  B_le : ∀ x y : X, ‖D.B x y‖ ≤ 50 * ‖x‖ * ‖y‖
  A_le : ∀ x y : X, ‖D.A x y‖ ≤ 100 * ‖x‖ * ‖y‖

structure RealChecks (ε : ℝ) : Prop where
  forward : 206 * 0.4 + ε * 50 * 250^2 ≤ 100
  backward : ε * 100 * 250 * 12.4 ≤ 0.4
  row₁ : 206 / 250 + ε * 50 * 500 ≤ 0.86
  row₂ : ε * 100 * (250 + 250 * 12.4) ≤ 0.86

def InRealBall (z : X × X) : Prop := InBox (D.N D.p, D.p) 100 0.4 z

def realBudget (h : D.RealBounds) (hε : 0 ≤ ε) (checks : RealChecks ε) :
    D.Budget ε (D.N D.p, D.p) 100 0.4 :=
  D.seedBudget (k := 250) (q := 0.86) (L := 206) (v := 12)
    hε (by norm_num) (by norm_num) (by norm_num) (by norm_num [Set.mem_Ico])
    h.p_le h.seed_le h.lip h.B_le h.A_le checks.forward
    (by rw [show (12 : ℝ) + 0.4 = 12.4 by norm_num]; exact checks.backward)
    checks.row₁
    (by rw [show (12 : ℝ) + 0.4 = 12.4 by norm_num]; exact checks.row₂)

theorem norm_le_real (h : D.RealBounds) (hz : D.InRealBall z) :
    ‖z.1‖ ≤ 250 ∧ ‖z.2‖ ≤ 12.4 := by
  have checks : RealChecks 0 := by constructor <;> norm_num
  obtain ⟨hw, hp⟩ := (D.realBudget h le_rfl checks).norm_le hz
  change ‖z.1‖ ≤ 150 + 100 at hw
  change ‖z.2‖ ≤ 12 + 0.4 at hp
  constructor <;> linarith only [hw, hp]

theorem existsUnique_real [CompleteSpace X] (h : D.RealBounds) (hε : 0 ≤ ε)
    (checks : RealChecks ε) : ∃! z, D.InRealBall z ∧ D.Solves ε z :=
  (D.realBudget h hε checks).existsUnique

theorem error_real (h : D.RealBounds) (hε : 0 ≤ ε) (checks : RealChecks ε)
    (hz : D.InRealBall z) (hy : D.InRealBall y) (sz : D.Solves ε z) :
    max ‖y.1 - z.1‖ (250 * ‖y.2 - z.2‖) ≤
      max ‖y.1 - (D.update ε y).1‖ (250 * ‖y.2 - (D.update ε y).2‖) / (1 - 0.86) :=
  (D.realBudget h hε checks).error hz hy sz

theorem lipschitz_real (h : D.RealBounds) (hε : 0 ≤ ε) (checks : RealChecks ε)
    (hz : D.InRealBall z) (hy : D.InRealBall y) (sz : D.Solves ε z) (sy : D.Solves δ y) :
    max ‖y.1 - z.1‖ (250 * ‖y.2 - z.2‖) ≤ 77500000 * |δ - ε| / (1 - 0.86) := by
  refine (D.param_error (D.realBudget h hε checks) hz hy sz sy).trans ?_
  change max (|δ - ε| * (50 * (150 + 100) * (150 + 100)))
    (250 * (|δ - ε| * (100 * (150 + 100) * (12 + 0.4)))) / (1 - 0.86) ≤ _
  exact div_le_div_of_nonneg_right (max_le (by linarith only [abs_nonneg (δ - ε)])
    (by linarith only [abs_nonneg (δ - ε)])) (by norm_num)

end
end Navier.Shear.Nonlinear.MildSystem

/-- info: 'Navier.Shear.Nonlinear.MildSystem.existsUnique_real' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.MildSystem.existsUnique_real

/-- info: 'Navier.Shear.Nonlinear.MildSystem.error_real' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.MildSystem.error_real

/-- info: 'Navier.Shear.Nonlinear.MildSystem.lipschitz_real' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.MildSystem.lipschitz_real
