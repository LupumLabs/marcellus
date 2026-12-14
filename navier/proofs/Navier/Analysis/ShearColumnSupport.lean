import Navier.Analysis.ShearNonlinearTime
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp

/-!
# An affine upper test on the transverse launch alone

Fix one transverse flow. Its forced reading and its passive adjoint must
come from the same flow. Pricing energy before optimizing the scalar
launch removes both the launch and the local budget coordinate.
-/

namespace Navier.Shear.Nonlinear.Column

open Finset Real
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- H is the mean-free scalar launch space in the energy pairing.
Transverse spend includes drift. Only the fluctuating roll drives the detector. -/
structure Response (H : Type*) [NormedAddCommGroup H] where
  spend : ℝ
  roll : ℝ
  forced : ℝ
  passive : H
  nonneg : 0 ≤ roll
  budget : roll^2 ≤ spend

namespace Response

variable (c : Response H) {α β T : ℝ}

def energy (u : H) := c.spend + ‖u‖^2

def amplitude (u : H) := c.forced + ⟪c.passive, u⟫_ℝ

def Supports (α β : ℝ) : Prop :=
  ∀ u, c.amplitude u ≤ α + β * c.energy u

/-- No division or square root is needed to check a proposed line. -/
def Reduced (α β : ℝ) : Prop :=
  ‖c.passive‖^2 ≤ 4 * β * (α + β * c.spend - c.forced)

theorem supports_iff (hb : 0 < β) : c.Supports α β ↔ c.Reduced α β := by
  constructor
  · intro h
    have best := h ((2 * β)⁻¹ • c.passive)
    rw [amplitude, energy, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at best
    field_simp at best
    unfold Reduced
    linarith only [best]
  · intro h u
    have gap := sq_nonneg ‖c.passive - (2 * β) • u‖
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at gap
    apply le_of_mul_le_mul_left _ (show 0 < 4 * β by positivity)
    unfold Reduced at h
    unfold amplitude energy
    linarith only [gap, h]

/-- Consequences required from the passive transport and forced scalar estimates. -/
structure Bounds (T : ℝ) : Prop where
  passive : ‖c.passive‖ ≤ exp (-T)
  forced : c.forced ≤ 6
  transport : c.forced ≤ 12 * T * exp (-T) * c.roll

end Response

/-- Both comparisons use the upper endpoint of the same linear peak box. -/
structure Margins : Prop where
  small : (0.52293663821005 : ℝ)^2 < 0.768 * (1.68 + 0.192 * 0.330^2 - 4.07 * 0.330)
  large : (0.52293663821005 : ℝ)^2 < 0.768 * (1.68 + 0.192 * 24.355 - 6)

variable {T : ℝ} {c : Response H}

/-- The omitted region is unbounded in both drift and local energy. -/
theorem core_iff (peak : LinearPeak T) (m : Margins) (bounds : c.Bounds T) :
    c.Supports 1.68 0.192 ↔
      (0.330 < c.roll → c.spend < 24.355 → c.Reduced 1.68 0.192) := by
  rw [c.supports_iff (by norm_num)]
  refine ⟨fun h _ _ => h, fun core => ?_⟩
  have passive := pow_le_pow_left₀ (norm_nonneg _)
    (bounds.passive.trans peak.coordinate.2.le) 2
  by_cases big : 24.355 ≤ c.spend
  · unfold Response.Reduced
    refine (passive.trans m.large.le).trans ?_
    linarith only [big, bounds.forced]
  rcases lt_or_ge 0.330 c.roll with high | small
  · exact core high (lt_of_not_ge big)
  have gain : 12 * T * exp (-T) ≤ 4.07 := by
    have product := mul_le_mul peak.time.2.le peak.coordinate.2.le (exp_pos _).le (by norm_num)
    linarith only [product]
  have forced := bounds.transport.trans (mul_le_mul_of_nonneg_right gain c.nonneg)
  have step := mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ 4.07 - 0.192 * (0.330 + c.roll)
    by linarith only [small])
  unfold Response.Reduced
  refine (passive.trans m.small.le).trans ?_
  linarith only [step, forced, c.budget]

/-- Applies also before drift balancing. No support size or local budget cap. -/
theorem mixture_le {ι : Type*} {s : Finset ι} {w : ι → ℝ} {q α β : ℝ}
    (C : ι → Response H) (u : ι → H) (hb : 0 ≤ β)
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (budget : ∑ i ∈ s, w i * (C i).energy (u i) ≤ q)
    (line : ∀ i ∈ s, (C i).Supports α β) :
    ∑ i ∈ s, w i * (C i).amplitude (u i) ≤ α + β * q := by
  refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (line i hi (u i)) (hw i hi)).trans ?_
  simp only [mul_add, mul_left_comm (w _) β, sum_add_distrib, ← sum_mul, ← mul_sum, mass, one_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left budget hb) _

end
end Navier.Shear.Nonlinear.Column

/-- info: 'Navier.Shear.Nonlinear.Column.Response.supports_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Response.supports_iff

/-- info: 'Navier.Shear.Nonlinear.Column.core_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.core_iff

/-- info: 'Navier.Shear.Nonlinear.Column.mixture_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.mixture_le
