import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# What a quadratic storage test must forget

An all-state bound kills the cubic coefficient on every ray. To use this
on the witness it suffices to test translations and a single vertical shear.
The two sidebands of that shear are retained. The resulting identities
concern only vertical mean and scalar cosine rows and do not require a
classification of velocity invariants or any continuity in the energy norm.
-/

namespace Navier.Shear.Nonlinear.Column.Ensemble

open Filter
open scoped Topology

set_option autoImplicit false
noncomputable section

private theorem cubic_nonpos {a b c d : ℝ}
    (h : ∀ z : ℝ, a + b * z + c * z ^ 2 + d * z ^ 3 ≤ 0) : d ≤ 0 := by
  have inv : Tendsto (fun z : ℝ => z⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have lim := (((inv.pow 3).const_mul a).add ((inv.pow 2).const_mul b)).add
    (inv.const_mul c) |>.add_const d
  norm_num at lim
  apply le_of_tendsto lim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have step := div_nonpos_of_nonpos_of_nonneg (h z) (pow_nonneg hz.le 3)
  convert step using 1
  field_simp

/-- An arbitrary state-independent defect enters only the constant term. -/
theorem cubic_zero {a b c d : ℝ}
    (h : ∀ z : ℝ, a + b * z + c * z ^ 2 + d * z ^ 3 ≤ 0) : d = 0 := by
  refine le_antisymm (cubic_nonpos h) (neg_nonpos.mp ?_)
  apply cubic_nonpos (a := a) (b := -b) (c := c)
  intro z
  linarith only [h (-z)]

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A quadratic and its directional derivative on smooth states. -/
structure Storage (X : Type*) [AddCommGroup X] [Module ℝ X] where
  offset : ℝ
  L : X →ₗ[ℝ] ℝ
  Q : X →ₗ[ℝ] X →ₗ[ℝ] ℝ
  symm : ∀ x y, Q x y = Q y x

def Storage.value (V : Storage X) (x : X) := V.offset + V.L x + V.Q x x

def Storage.slope (V : Storage X) (x v : X) := V.L v + 2 * V.Q x v

/-- Source, heat and quadratic advection. Only homogeneity is needed
outside the explicit Fourier tests. -/
structure Flow (X : Type*) [AddCommGroup X] [Module ℝ X] where
  source : X
  heat : X →ₗ[ℝ] X
  adv : X → X
  scale : ∀ (r : ℝ) x, adv (r • x) = (r ^ 2) • adv x

def Flow.field (F : Flow X) (x : X) := F.source + F.heat x + F.adv x

def AllStates (F : Flow X) (V W : Storage X) (defect : ℝ) :=
  ∀ x, W.value x + V.slope x (F.field x) ≤ defect

variable {F : Flow X} {V W : Storage X} {defect : ℝ}

/-- W is the partial time derivative at the given time. -/
theorem AllStates.cancel (h : AllStates F V W defect) (x : X) : V.Q x (F.adv x) = 0 := by
  have id : 2 * V.Q x (F.adv x) = 0 := by
    apply cubic_zero (a := W.offset + V.L F.source - defect)
      (b := W.L x + V.L (F.heat x) + 2 * V.Q x F.source)
      (c := W.Q x x + V.L (F.adv x) + 2 * V.Q x (F.heat x))
    intro z
    have hz := h (z • x)
    simp only [Storage.value, Storage.slope, Flow.field, F.scale, map_add, map_smul,
      LinearMap.smul_apply, smul_eq_mul] at hz
    linarith only [hz]
  linarith only [id]

/-- On each of the velocity probes the velocity nonlinearity is zero,
and scalar advection changes sign under reversal of the scalar. -/
def Probe (F : Flow X) (m u v : X) :=
  F.adv (m + u) = v ∧ F.adv (m - u) = -v

private theorem split_probe (h : AllStates F V W defect) {m u v : X} (p : Probe F m u v) :
    V.Q m v = 0 ∧ V.Q u v = 0 := by
  have plus := h.cancel (m + u)
  have minus := h.cancel (m - u)
  rw [p.1, map_add, LinearMap.add_apply] at plus
  rw [p.2, map_sub, LinearMap.sub_apply, map_neg, map_neg] at minus
  constructor <;> linarith only [plus, minus]

/-- E j and H j stand for 2 sin(jy+z) and 2 cos(jy+z).
The velocities Y, Z and shear stand for the coordinate means and
the vertical velocity 2 sin y. -/
structure Modes (X : Type*) where
  E : ℤ → X
  H : ℤ → X
  Y : X
  Z : X
  shear : X

/-- These finite Fourier advection rules are inputs. Translation by
Y − i Z fixes H i and rotates the quadratures in every other row.
The shear test includes both outer sidebands, even for the first pair. -/
structure Probes (F : Flow X) (M : Modes X) : Prop where
  vertical : ∀ j, Probe F M.Z (M.E j) (-M.H j)
  horizontal : ∀ i j : ℤ, Probe F (M.Y - (i : ℝ) • M.Z)
    (M.H i + M.E j) (((i : ℝ) - (j : ℝ)) • M.H j)
  transfer : ∀ i : ℤ, Probe F M.shear (M.H i + M.H (i + 1))
    (M.H (i - 1) - M.H (i + 1) + (M.H i - M.H (i + 2)))

variable {M : Modes X}

/-- No vertical mean coupling, no cross-row cosine curvature, and
one common curvature on each neighboring pair. -/
structure Block (M : Modes X) (V : Storage X) : Prop where
  mixed : ∀ j, V.Q M.Z (M.H j) = 0
  cross : ∀ i j, i ≠ j → V.Q (M.H i) (M.H j) = 0
  diagonal : ∀ i, V.Q (M.H i) (M.H i) = V.Q (M.H (i + 1)) (M.H (i + 1))

theorem AllStates.block (h : AllStates F V W defect) (p : Probes F M) : Block M V := by
  have vertical (j : ℤ) : V.Q M.Z (M.H j) = 0 ∧ V.Q (M.E j) (M.H j) = 0 := by
    simpa only [map_neg, neg_eq_zero] using split_probe h (p.vertical j)
  have cross (i j : ℤ) (ne : i ≠ j) : V.Q (M.H i) (M.H j) = 0 := by
    have hz := (split_probe h (p.horizontal i j)).2
    rw [map_smul, smul_eq_mul, map_add, LinearMap.add_apply, (vertical j).2, add_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (by exact_mod_cast ne))
  refine ⟨fun j => (vertical j).1, cross, ?_⟩
  intro i
  have hz := (split_probe h (p.transfer i)).2
  simp only [map_add, LinearMap.add_apply, map_sub] at hz
  rw [cross i (i - 1) (by omega), cross i (i + 1) (by omega), cross i (i + 2) (by omega),
    cross (i + 1) (i - 1) (by omega), cross (i + 1) i (by omega),
    cross (i + 1) (i + 2) (by omega)] at hz
  linarith only [hz]

end
end Navier.Shear.Nonlinear.Column.Ensemble

/-- info: 'Navier.Shear.Nonlinear.Column.Ensemble.cubic_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Ensemble.cubic_zero

/-- info: 'Navier.Shear.Nonlinear.Column.Ensemble.AllStates.cancel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Ensemble.AllStates.cancel

/-- info: 'Navier.Shear.Nonlinear.Column.Ensemble.AllStates.block' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Ensemble.AllStates.block
