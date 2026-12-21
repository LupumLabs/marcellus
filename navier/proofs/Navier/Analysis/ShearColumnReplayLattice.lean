import Navier.Analysis.ShearColumnReplayRow
import Navier.Analysis.ShearColumnGalerkin

/-!
# Full signed velocity residual for two perpendicular stream pairs

The velocity at k is i (k₂,−k₁) times its real stream row. Summing both
convection orders creates two exterior pairs. At zero the velocity
residual vanishes, and there is no inverse Laplacian cost.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Replay

open Pair Galerkin
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

def mass (k : Index) : ℝ := (k.1 : ℝ)^2 + (k.2 : ℝ)^2

def velocity (u : Index → ℝ) (even : ∀ k, u (-k) = u k) : Velocity where
  y k := Complex.I * k.2 * u k
  z k := -Complex.I * k.1 * u k
  real_y k := by simp [even]
  real_z k := by simp [even]
  divergence k := by ring

theorem velocity_mass (u : Index → ℝ) (even : ∀ k, u (-k) = u k) (k : Index) :
    ‖(velocity u even).y k‖^2 + ‖(velocity u even).z k‖^2 = mass k * u k ^ 2 := by
  simp [velocity, mass, mul_pow, sq_abs]
  ring

def delta (p k : Index) : ℝ := if k = p then 1 else 0

/-- Ordered stream-vorticity convolution. There is no output cut. -/
def curl (u : Index → ℝ) (k : Index) : ℝ :=
  ∑' p, u p * ∑' q, u q * (((p.2:ℝ)*q.1 - p.1*q.2) * mass q * delta (p+q) k)

/-- The stream residual in velocity coordinates multiplied by the
physical cell length. The mean is zero for the trial used below. -/
def residual (u : ℝ → Index → ℝ) (h t : ℝ) (k : Index) :=
  h * (deriv (fun s => u s k) t + mass k * u t k - curl (u t) k / mass k)

namespace TwoPair

def A : Index := (13, 0)
def B : Index := (0, 12)
def C : Index := (13, 12)
def D : Index := (13, -12)

def pair (p : Index) (k : Index) := delta p k + delta (-p) k

def input (a b : ℝ) (k : Index) := a * pair A k + b * pair B k
def outer (c : ℝ) (k : Index) := c * (pair C k - pair D k)

theorem pair_even (p k : Index) : pair p (-k) = pair p k := by
  simp [pair, delta, neg_eq_iff_eq_neg, add_comm]

theorem input_even (a b : ℝ) (k : Index) : input a b (-k) = input a b k := by
  simp [input, pair_even]

private theorem sum_input (a b : ℝ) (f : Index → ℝ) :
    (∑' p, input a b p * f p) =
      a * f A + a * f (-A) + (b * f B + b * f (-B)) := by
  have off (p : Index) (hp : p ∉ ({A, -A, B, -B} : Finset Index)) :
      input a b p * f p = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [input, pair, delta, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
  rw [tsum_eq_sum off]
  norm_num [input, pair, delta, A, B, Prod.neg_mk, Finset.sum_insert, add_assoc]

theorem product (a b : ℝ) (k : Index) :
    curl (input a b) k = outer (3900*a*b) k := by
  unfold curl
  simp only [sum_input]
  norm_num [outer, pair, A, B, C, D, mass, Prod.mk_add_mk, Prod.neg_mk]
  ring

private theorem pair_mass (p k : Index) :
    mass k * pair p k = mass p * pair p k ∧
      pair p k / mass k = pair p k / mass p := by
  have neg : mass (-p) = mass p := by simp [mass]
  by_cases h : k = p
  · subst k
    exact ⟨rfl, rfl⟩
  by_cases g : k = -p
  · rw [g, neg]
    exact ⟨rfl, rfl⟩
  simp [pair, delta, h, g]

theorem heat (a b : ℝ) (k : Index) :
    mass k * input a b k = input (169*a) (144*b) k := by
  have ha := (pair_mass A k).1
  have hb := (pair_mass B k).1
  rw [show mass A = 169 by norm_num [mass, A]] at ha
  rw [show mass B = 144 by norm_num [mass, B]] at hb
  unfold input
  linear_combination a * ha + b * hb

theorem projection (c : ℝ) (k : Index) :
    outer c k / mass k = outer (c / 313) k := by
  have hc := (pair_mass C k).2
  have hd := (pair_mass D k).2
  rw [show mass C = 313 by norm_num [mass, C]] at hc
  rw [show mass D = 313 by norm_num [mass, D]] at hd
  unfold outer
  linear_combination c * hc - c * hd

def waves : Finset Index := {A, -A, B, -B, C, -C, D, -D}

theorem support (a b c : ℝ) (k : Index) (hk : k ∉ waves) :
    input a b k + outer c k = 0 := by
  simp only [waves, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  obtain ⟨ha,ha',hb,hb',hc,hc',hd,hd'⟩ := hk
  simp [input, outer, pair, delta, ha, ha', hb, hb', hc, hc', hd, hd']

theorem energy (a b c : ℝ) :
    HasSum (fun k => mass k * (input a b k + outer c k)^2 / 2)
      (169*a^2 + 144*b^2 + 2*313*c^2) := by
  have off (k : Index) (hk : k ∉ waves) :
      mass k * (input a b k + outer c k)^2 / 2 = 0 := by simp [support a b c k hk]
  have finite : HasSum (fun k => mass k * (input a b k + outer c k)^2 / 2)
      (∑ k ∈ waves, mass k * (input a b k + outer c k)^2 / 2) :=
    hasSum_sum_of_ne_finset_zero off
  convert finite using 1
  norm_num [waves, mass, input, outer, pair, delta, A, B, C, D, Prod.neg_mk, Finset.sum_insert]
  ring

end TwoPair
end
end Navier.Shear.Nonlinear.Column.LaunchTail.Replay

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.velocity_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.velocity_mass

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.product' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.product

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.projection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.projection

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.energy
