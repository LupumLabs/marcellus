import Navier.Analysis.ShearColumnSupport

/-!
# Signed launch-tail comparison at the column price

Both responses use full evolution. Test first with the core optimal
scalar launch, then restore the exact benefit of reoptimization.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail

open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def value (c : Response E) := c.forced + ‖c.passive‖^2 / 0.768
def price (c : Response E) := value c - 0.192*c.spend

/-- Hold the scalar launch fixed at the optimum for a reference trace.
Subtract only the passive price of that reference. -/
def frozen (c : Response E) (reference : E) :=
  c.forced + ⟪c.passive-reference, (0.384:ℝ)⁻¹ • reference⟫_ℝ

theorem reoptimize (c : Response E) (reference : E) :
    value c - ‖reference‖^2 / 0.768 =
      frozen c reference + ‖c.passive-reference‖^2 / 0.768 := by
  rw [value, frozen, real_inner_smul_right, inner_sub_left,
    real_inner_self_eq_norm_sq, norm_sub_sq_real]
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {full core : Response E} {q h : V} {K B η γ slack : ℝ}

/-- K bounds the squared space-time velocity change per unit tail
energy. Work is tested at the frozen scalar launch. The reverse energy
test uses the maximum principle bound two on the core detector. -/
structure Comparison (full core : Response E) (q h : V) (K B : ℝ) where
  integral : ℝ
  split : full.spend = core.spend + ‖h‖^2
  path : integral ≤ K * ‖h‖^2
  work : frozen full core.passive - core.forced ≤ ⟪q,h⟫_ℝ + B * integral
  reverse : ‖full.passive-core.passive‖^2 ≤ 2 * integral

theorem signed (e : Comparison full core q h K B) (hb : 0 ≤ B)
    (cost : (B + 2/0.768)*K ≤ γ) :
    price full ≤ price core + ⟪q,h⟫_ℝ - (0.192-γ)*‖h‖^2 := by
  rw [price, price, e.split]
  have fix := reoptimize full core.passive
  unfold value at fix ⊢
  norm_num only [div_eq_mul_inv] at fix ⊢
  linarith only [fix,e.work,e.reverse,
    mul_le_mul_of_nonneg_left e.path (show 0 ≤ B + 2/0.768 by positivity),
    mul_le_mul_of_nonneg_right cost (sq_nonneg ‖h‖)]

theorem price_iff_supports : price full ≤ 1.68 ↔ full.Supports 1.68 0.192 := by
  rw [Response.supports_iff _ (by norm_num), Response.Reduced]
  unfold price value
  norm_num only [div_eq_mul_inv]
  constructor <;> intro h <;> linarith only [h]

theorem supports (e : Comparison full core q h K B) (hb : 0 ≤ B)
    (cost : (B + 2/0.768)*K ≤ γ) (gap : γ < 0.192) (grad : ‖q‖ ≤ η)
    (base : price core ≤ 1.68 - slack) (fit : η^2 ≤ 4*(0.192-γ)*slack) :
    full.Supports 1.68 0.192 := by
  have gain : price full ≤ 1.68 := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*(0.192-γ) by linarith only [gap])
    have bound : price full ≤ 1.68 - slack + η*‖h‖ - (0.192-γ)*‖h‖^2 := by
      refine (signed e hb cost).trans (sub_le_sub ?_ le_rfl)
      exact add_le_add base ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right grad
        (norm_nonneg _)))
    linarith only [fit,sq_nonneg (η-2*(0.192-γ)*‖h‖),
      mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr gap.le)]
  exact price_iff_supports.mp gain

/-- If the missed gradient vanishes, a dissipative remainder suffices.
Conversely, crossing the cutoff profitably forces an aligned response. -/
theorem necessary (e : Comparison full core q h K B) (hb : 0 ≤ B)
    (cost : (B + 2/0.768)*K ≤ γ) (gain : price core < price full) :
    (0.192-γ)*‖h‖^2 < ⟪q,h⟫_ℝ := by
  linarith only [signed e hb cost,gain]

end
end Navier.Shear.Nonlinear.Column.LaunchTail

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.reoptimize' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.reoptimize

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.signed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.signed

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.supports' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.supports

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.necessary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.necessary
