import Navier.CyclicTail.PeakPropagation
import Navier.CyclicTail.PeakSeed

/-!
# Reconstructing the Gram derivatives from four polynomial pairs

For M = G* G, differentiate by applying X ↦ -(B* X + X B).
This puts powers of B on the seed before propagation and powers of B*
on the computed vectors afterwards. No differentiated polynomial or
derivative bound on a truncation error is needed.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation

open ContinuousLinearMap Navier.Analysis MeasuredOrbit ReducedCurvature
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

private def step (X : Op) : Op := -(adjoint B * X + X * B)

private theorem gram_diff (t : ℝ) : HasDerivAt flowGram (step (flowGram t)) t := by
  have d := weightedFlow_deriv_right t
  refine (d.star.mul d).congr_deriv ?_
  simp only [step, flowGram, B, star_mul, star_eq_adjoint, map_neg, neg_mul,
    mul_neg, mul_assoc, neg_add, neg_neg]

private theorem gram_diff₂ (t : ℝ) :
    HasDerivAt (deriv flowGram) (step (deriv flowGram t)) t := by
  have d := gram_diff t
  have eq : deriv flowGram = fun s => step (flowGram s) := funext fun s => (gram_diff s).deriv
  rw [eq]
  exact ((d.const_mul (adjoint B)).add (d.mul_const B)).neg

def combine (y w : Lattice) : Lattice := -(adjoint B y + w)

theorem first_action (x : Lattice) :
    deriv flowGram center x = combine (flowGram center x) (flowGram center (B x)) := by
  rw [(gram_diff center).deriv]
  rfl

theorem second_action (x : Lattice) :
    deriv (deriv flowGram) center x =
      combine (deriv flowGram center x) (deriv flowGram center (B x)) := by
  rw [(gram_diff₂ center).deriv]
  rfl

private theorem stability {a b c d : Lattice} {r s : ℝ}
    (h : ‖a - b‖ ≤ r) (k : ‖c - d‖ ≤ s) :
    ‖combine a c - combine b d‖ ≤ 1657 / 60 * r + s := by
  rw [combine, combine, neg_sub_neg, norm_sub_rev, add_sub_add_comm, ← map_sub]
  have cap : ‖adjoint B‖ ≤ 1657 / 60 := by
    rw [adjoint.norm_map, B, norm_neg]
    exact weightedGenerator_norm
  exact (norm_add_le _ _).trans (add_le_add (((adjoint B).le_of_opNorm_le cap _).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))) k)

/-- Inputs are u, Bu, B²u and the correction z, in that order. -/
structure Point where
  base : GramPass
  once : GramPass
  twice : GramPass
  correction : GramPass

namespace Point

variable (p : Point) {u z : Lattice}

def first := combine p.base.value p.once.value
def second := combine p.first (combine p.once.value p.twice.value)

def estimate (u : Lattice) := ⟪u, p.base.value⟫_ℝ
def rhs (u : Lattice) := p.first - ⟪u, p.first⟫_ℝ • u

/-- These inequalities involve polynomial data and static lattice operations
only. All quoted errors include interior residuals and outgoing modes. -/
structure Checks (u z : Lattice) : Prop where
  base : p.base.error u ≤ 9 / 10 ^ 14
  once : p.once.error (B u) ≤ 1 / 10 ^ 12
  twice : p.twice.error (B (B u)) ≤ 1 / 10 ^ 11
  correction : p.correction.error z ≤ 3 / 10 ^ 13
  value : p.estimate u ∈ Set.Icc 1.03220291454789 1.03220291454791
  residual : ‖p.base.value - p.estimate u • u‖ ≤ 1 / 10 ^ 8
  slope : |⟪u, p.first⟫_ℝ| ≤ 0.000005
  first : ‖p.first‖ ≤ 0.35299
  second : ‖p.second‖ ≤ 2.1749
  fixed : ⟪u, p.second⟫_ℝ ∈ Set.Icc (-1.87499) (-1.87491)
  size : ‖z‖ ≤ 1.432
  energy : trialEnergy (p.rhs u) z (p.estimate u • z - p.correction.value) ≤ 0.359
  solve : ‖p.rhs u - (p.estimate u • z - p.correction.value)‖ ≤ 1 / 10 ^ 8

private theorem pairing {x y : Lattice} {e : ℝ} (unit : ‖u‖ = 1)
    (h : ‖x - y‖ ≤ e) : |⟪u, x⟫_ℝ - ⟪u, y⟫_ℝ| ≤ e := by
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm u _).trans (by rwa [unit, one_mul])

theorem derivative_errors (h : p.Checks u z) :
    ‖deriv flowGram center u - p.first‖ ≤ 4 / 10 ^ 12 ∧
    ‖deriv (deriv flowGram) center u - p.second‖ ≤ 2 / 10 ^ 10 := by
  have base := (p.base.bound u).trans h.base
  have once := (p.once.bound (B u)).trans h.once
  have twice := (p.twice.bound (B (B u))).trans h.twice
  have e₁ : ‖deriv flowGram center u - p.first‖ ≤ 4 / 10 ^ 12 := by
    rw [first_action]
    exact (stability base once).trans (by norm_num)
  have e₂ : ‖deriv (deriv flowGram) center u - p.second‖ ≤ 2 / 10 ^ 10 := by
    rw [second_action, first_action (B u)]
    exact (stability e₁ (stability once twice)).trans (by norm_num)
  exact ⟨e₁, e₂⟩

theorem actions (unit : ‖u‖ = 1) (h : p.Checks u z) : CenterActions flowGram u z := by
  have base := (p.base.bound u).trans h.base
  obtain ⟨e₁, e₂⟩ := p.derivative_errors h
  have a : |ray flowGram u center - p.estimate u| ≤ 9 / 10 ^ 14 := pairing unit base
  have slope := pairing unit e₁
  have q : ‖forcing (deriv flowGram center) u - p.rhs u‖ ≤ 8 / 10 ^ 12 := by
    rw [forcing, rhs, sub_sub_sub_comm, ← sub_smul]
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, unit, mul_one]
    linarith only [slope, e₁]
  have transfer := trial_bounds_of_approx q a ((p.correction.bound z).trans h.correction)
  refine ⟨unit, ?_, ?_, ?_, ?_, ?_, ?_, h.size, ?_, ?_⟩
  · constructor <;> linarith only [abs_le.mp a, h.value.1, h.value.2]
  · refine (norm_le_norm_sub_add _ (p.base.value - p.estimate u • u)).trans ?_
    rw [sub_sub_sub_comm, ← sub_smul]
    refine (add_le_add (norm_sub_le _ _) h.residual).trans ?_
    rw [norm_smul, Real.norm_eq_abs, unit, mul_one]
    linarith only [base, a]
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp slope, abs_le.mp h.slope]
  · exact (norm_le_norm_sub_add _ p.first).trans ((add_le_add e₁ h.first).trans (by norm_num))
  · exact (norm_le_norm_sub_add _ p.second).trans ((add_le_add e₂ h.second).trans (by norm_num))
  · constructor <;> linarith only [abs_le.mp (pairing unit e₂), h.fixed.1, h.fixed.2]
  · linarith only [(abs_le.mp transfer.1).2, h.energy, h.size,
      pow_le_pow_left₀ (norm_nonneg _) h.size 2]
  · linarith only [transfer.2, h.size, h.solve]

end Point

/-- Only the trial is normalized. The correction and every polynomial
coefficient remain on their original scale. -/
theorem measurements_of_seed {ι : Type*} [Fintype ι] (frame : PeakSeed.Frame ι)
    (x y : ι → ℝ) (p : Point) (mass : 0 < frame.mass x)
    (checks : p.Checks (frame.unitSeed x) (frame.synth y)) (count : CenterCount) :
    Measurements candidateGram (frame.unitSeed x) (frame.synth y) :=
  measurements_of_deleted (frame.deleted_unitSeed x) (frame.deleted_synth y)
    (p.actions (frame.norm_unitSeed x mass) checks) count

end
end Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.first_action' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.first_action

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.second_action' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.second_action

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Point.actions' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Point.actions

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.measurements_of_seed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.measurements_of_seed

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Point.derivative_errors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Point.derivative_errors
