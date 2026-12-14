import Navier.CyclicTail.RelaxationCommutator
import Navier.CyclicTail.RelaxationObstruction
import Navier.Analysis.MetricInverse

/-!
# weighted midpoint steps on changing cubes

Apply midpoint to the shifted generator and integrate the scalar rate exactly.
The projection may change at every step. A projected solve only needs the
retained rows. A signed residual test also admits inexact solves.
Here t denotes half the relaxation step, as in `MidpointHistory`.
-/

namespace Navier.CyclicTail.Lattice.Relaxation

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

/-- Orthogonal projection for the common energy, including the full space. -/
structure MetricProjection (M P : Op) : Prop where
  idem : ∀ x, P (P x) = P x
  pair : ∀ x y, ⟪M x, P y⟫_ℝ = ⟪M (P x), y⟫_ℝ

theorem MetricProjection.full (M : Op) : MetricProjection M 1 :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem MetricProjection.cube {R N : ℕ} (h : R ≤ N) (c : ℝ) :
    MetricProjection (commutatorMetric R c) (inside N) := by
  constructor
  · intro x
    simp [inside, exterior_idem]
  · intro x y
    simp only [inside, sub_apply, id_apply, map_sub, inner_sub_right, inner_sub_left,
      ← exterior_inner, commutatorMetric_exterior h,
      commutatorMetric_outside h c _ (exterior_idem N x)]

variable {M P : Op} {m b ρ a t : ℝ}

/-- Residual in the rows actually solved. -/
def stageResidual (P : Op) (ρ a t : ℝ) (x z : Lattice) : Lattice :=
  z + t • P (atAmplitude a z - ρ • z) - P x

/-- Project before the midpoint update, so a discarded mode is not reflected. -/
def advance (P : Op) (ρ t : ℝ) (x z : Lattice) : Lattice :=
  Real.exp (-(2 * ρ * t)) • ((2 : ℝ) • z - P x)

/-- The shell-three witness gives an expanding ordinary midpoint step
for every positive half-step, even if the solve is exact. -/
theorem ShellThree.midpoint_growth (ht : 0 < t) :
    ∃ x z : Lattice, stageResidual 1 0 20 t x z = 0 ∧
      ‖advance 1 0 t x z‖ ^ 2 = ‖x‖ ^ 2 + 31009547496 * t ∧ ‖x‖ < ‖advance 1 0 t x z‖ := by
  let x := witness + t • atAmplitude 20 witness
  refine ⟨x, witness, by simp [stageResidual, x], ?_⟩
  have out : advance 1 0 t x witness = witness - t • atAmplitude 20 witness := by
    simp only [advance, mul_zero, zero_mul, neg_zero, Real.exp_zero, one_smul]
    change (2 : ℝ) • witness - (witness + t • atAmplitude 20 witness) = _
    module
  rw [out]
  have eq : ‖witness - t • atAmplitude 20 witness‖ ^ 2 = ‖x‖ ^ 2 + 31009547496 * t := by
    unfold x
    rw [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right,
      real_inner_comm, energy]
    ring
  exact ⟨eq, lt_of_not_ge fun h => by
    linarith only [eq, ht, pow_le_pow_left₀ (norm_nonneg _) h 2]⟩

/-- A bounded solver exists for every step size. The equivalence also proves
uniqueness. The final estimate controls the actual stage error from a
retained residual without a second solve. -/
theorem CommonMetric.midpoint_solver (h : CommonMetric M m b ρ) (hp : MetricProjection M P)
    (ha : |a| ≤ 20) (ht : 0 ≤ t) :
    ∃ R : Op, (∀ x, P (R x) = R x) ∧
      (∀ x z, stageResidual P ρ a t x z = 0 ↔ z = R x) ∧
      ∀ x z, P z = z →
        Navier.Analysis.metricCosine m b * ‖z - R x‖ ≤ ‖stageResidual P ρ a t x z‖ := by
  let B := atAmplitude a - ρ • ContinuousLinearMap.id ℝ Lattice
  let D : Op := 1 + t • P.comp (B.comp P)
  have floor (x : Lattice) : 1 * ⟪M x, x⟫_ℝ ≤ ⟪M x, D x⟫_ℝ := by
    change _ ≤ ⟪M x, x + t • P (atAmplitude a (P x) - ρ • P x)⟫_ℝ
    rw [one_mul, inner_add_right, real_inner_smul_right, hp.pair]
    exact le_add_of_nonneg_right (mul_nonneg ht (h.dissipation a ha _))
  obtain ⟨H, eqH, _⟩ := Navier.Analysis.metric_inverse h.positive h.ordered
    (by norm_num : (0 : ℝ) < 1) h.symm h.scale floor
  let S := H.symm.toContinuousLinearMap
  have left (x : Lattice) : S (D x) = x := by rw [← eqH]; exact H.symm_apply_apply x
  have right (x : Lattice) : D (S x) = x := by rw [← eqH]; exact H.apply_symm_apply x
  have fixed (x y z : Lattice) (e : z + t • P y = P x) : P z = z := by
    have e' := congrArg P e
    rw [map_add, map_smul, hp.idem, hp.idem] at e'
    exact add_right_cancel (e'.trans e.symm)
  have retained (x : Lattice) : P (S (P x)) = S (P x) :=
    fixed x (B (P (S (P x)))) _ (right (P x))
  refine ⟨S.comp P, retained, fun x z => ?_, ?_⟩
  case refine_2 =>
    intro x z hz
    have low := Navier.Analysis.metric_minimum h.positive h.ordered
      (by norm_num : (0 : ℝ) < 1) h.symm h.scale floor (z - S (P x))
    rw [one_mul, map_sub, right, show D z = z + t • P (B z) by
      change z + t • P (B (P z)) = _
      rw [hz]] at low
    exact low
  change z + t • P (B z) - P x = 0 ↔ z = S (P x)
  rw [sub_eq_zero]
  constructor
  · intro e
    have eq : D z = P x := by
      change z + t • P (B (P z)) = P x
      rw [fixed x _ z e, e]
    rw [← eq, left]
  · rintro rfl
    have eq := right (P x)
    change S (P x) + t • P (B (P (S (P x)))) = P x at eq
    rwa [retained] at eq

/-- Signed loss before applying the scalar exponential. The first term records
discarded modes, the second the Lyapunov slack, and the third the residual work. -/
def stepLoss (M P : Op) (ρ a t : ℝ) (x z : Lattice) : ℝ :=
  ⟪M (x - P x), x - P x⟫_ℝ + 4 * t * slack M ρ a z -
    4 * ⟪M z, stageResidual P ρ a t x z⟫_ℝ

theorem MetricProjection.balance (hp : MetricProjection M P) (hs : IsSelfAdjoint M)
    (ρ a t : ℝ) (x z : Lattice) (hz : P z = z) :
    Real.exp (4 * ρ * t) * ⟪M (advance P ρ t x z), advance P ρ t x z⟫_ℝ +
      stepLoss M P ρ a t x z = ⟪M x, x⟫_ℝ := by
  have cancel (v : Lattice) :
      Real.exp (4 * ρ * t) * ⟪M (Real.exp (-(2 * ρ * t)) • v),
        Real.exp (-(2 * ρ * t)) • v⟫_ℝ = ⟪M v, v⟫_ℝ := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_assoc,
      ← Real.exp_add, ← Real.exp_add, show 4 * ρ * t + -(2 * ρ * t) + -(2 * ρ * t) = 0 by ring,
      Real.exp_zero, one_mul]
  rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff] at hs
  have symm : ⟪M (P x), z⟫_ℝ = ⟪M z, P x⟫_ℝ := by rw [hs, real_inner_comm]
  rw [advance, cancel]
  simp only [stepLoss, stageResidual, slack, map_sub, map_smul, inner_sub_left, inner_sub_right,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, symm, hp.pair, hp.idem, hz]
  ring

theorem CommonMetric.stepLoss_nonneg (h : CommonMetric M m b ρ)
    (ha : |a| ≤ 20) (ht : 0 ≤ t) (x z : Lattice)
    (work : ⟪M z, stageResidual P ρ a t x z⟫_ℝ ≤ 0) :
    0 ≤ stepLoss M P ρ a t x z := by
  have drop := (mul_nonneg h.positive.le (sq_nonneg _)).trans (h.scale (x - P x)).1
  exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 4) work).trans
    (add_nonneg drop (mul_nonneg (by positivity) (h.dissipation a ha z))))

section Switched

variable {n : ℕ} {proj : ℕ → Op} {amp τ : ℕ → ℝ} {u z : ℕ → Lattice}

/-- A record of retentions and updates, with no accuracy hypothesis on
the stages. In particular the cubes need not be nested in time. -/
structure MidpointRun (M : Op) (ρ : ℝ) (proj : ℕ → Op) (τ : ℕ → ℝ)
    (u z : ℕ → Lattice) (n : ℕ) : Prop where
  projection : ∀ j < n, MetricProjection M (proj j)
  retained : ∀ j < n, proj j (z j) = z j
  update : ∀ j < n, u (j + 1) = advance (proj j) ρ (τ j) (u j) (z j)

/-- The accumulated loss is exact, so it may be budgeted globally. -/
theorem MidpointRun.balance (run : MidpointRun M ρ proj τ u z n) (hs : IsSelfAdjoint M)
    (amp : ℕ → ℝ) :
    Real.exp (4 * ρ * ∑ j ∈ Finset.range n, τ j) * ⟪M (u n), u n⟫_ℝ +
      ∑ j ∈ Finset.range n, Real.exp (4 * ρ * ∑ i ∈ Finset.range j, τ i) *
        stepLoss M (proj j) ρ (amp j) (τ j) (u j) (z j) = ⟪M (u 0), u 0⟫_ℝ := by
  let F (j : ℕ) := Real.exp (4 * ρ * ∑ i ∈ Finset.range j, τ i) * ⟪M (u j), u j⟫_ℝ
  have eq (j : ℕ) (hj : j ∈ Finset.range n) :
      Real.exp (4 * ρ * ∑ i ∈ Finset.range j, τ i) *
        stepLoss M (proj j) ρ (amp j) (τ j) (u j) (z j) = F j - F (j + 1) := by
    have lt := Finset.mem_range.mp hj
    have h := (run.projection j lt).balance hs ρ (amp j) (τ j) (u j) (z j) (run.retained j lt)
    unfold F
    rw [Finset.sum_range_succ, mul_add, Real.exp_add, run.update j lt, mul_assoc (Real.exp _),
      ← mul_sub, ← h, add_sub_cancel_left]
  rw [Finset.sum_congr rfl eq, Finset.sum_range_sub']
  change F n + (F 0 - F n) = _
  rw [add_sub_cancel]
  simp [F]

/-- One norm conversion for the whole run. Positive work in some solves is
allowed if the total signed loss is nonnegative. -/
theorem CommonMetric.midpoint_budget (h : CommonMetric M m b ρ)
    (run : MidpointRun M ρ proj τ u z n)
    (budget : 0 ≤ ∑ j ∈ Finset.range n, Real.exp (4 * ρ * ∑ i ∈ Finset.range j, τ i) *
      stepLoss M (proj j) ρ (amp j) (τ j) (u j) (z j)) :
    ‖u n‖ ≤ Real.sqrt (b / m) * Real.exp (-(2 * ρ * ∑ j ∈ Finset.range n, τ j)) * ‖u 0‖ := by
  have hm := h.positive
  have hb := h.upper
  let T := ∑ j ∈ Finset.range n, τ j
  have e := (le_add_of_nonneg_right budget).trans_eq (run.balance h.selfAdjoint amp)
  have k := (mul_le_mul_of_nonneg_left (h.scale (u n)).1
    (Real.exp_pos (4 * ρ * T)).le).trans (e.trans (h.scale (u 0)).2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hb hm.le), ← Real.exp_nat_mul,
    Nat.cast_ofNat, mul_neg, show 2 * (2 * ρ * ∑ j ∈ Finset.range n, τ j) = 4 * ρ * T by
      unfold T; ring, Real.exp_neg]
  apply le_of_mul_le_mul_left _ (show 0 < m * Real.exp (4 * ρ * T) by positivity)
  exact le_trans (by linarith only [k] :
    m * Real.exp (4 * ρ * T) * ‖u n‖ ^ 2 ≤ b * ‖u 0‖ ^ 2) (le_of_eq (by field_simp))

/-- A local acceptance test. Residual components orthogonal to the weighted
stage have zero cost regardless of their size. -/
theorem CommonMetric.switched_midpoint (h : CommonMetric M m b ρ)
    (run : MidpointRun M ρ proj τ u z n)
    (ha : ∀ j < n, |amp j| ≤ 20) (ht : ∀ j < n, 0 ≤ τ j)
    (work : ∀ j < n, ⟪M (z j), stageResidual (proj j) ρ (amp j) (τ j) (u j) (z j)⟫_ℝ ≤ 0) :
    ‖u n‖ ≤ Real.sqrt (b / m) * Real.exp (-(2 * ρ * ∑ j ∈ Finset.range n, τ j)) * ‖u 0‖ := by
  refine h.midpoint_budget (amp := amp) run (Finset.sum_nonneg fun j hj => ?_)
  have lt := Finset.mem_range.mp hj
  exact mul_nonneg (Real.exp_pos _).le (h.stepLoss_nonneg (ha j lt) (ht j lt) _ _ (work j lt))

end Switched

/-- From a single common commutator metric we can solve the projected
recurrence on any sequence of cubes covering the correction. The overshoot
factor is paid once, even with coarsening, refinement and sign changes. -/
theorem CommonMetric.cube_midpoint {R : ℕ} {c : ℝ}
    (h : CommonMetric (commutatorMetric R c) m b ρ)
    (N : ℕ → ℕ) (amp τ : ℕ → ℝ) (x : Lattice)
    (cover : ∀ j, R ≤ N j) (ha : ∀ j, |amp j| ≤ 20) (ht : ∀ j, 0 ≤ τ j) :
    ∃ u z : ℕ → Lattice, u 0 = x ∧
      (∀ j, stageResidual (inside (N j)) ρ (amp j) (τ j) (u j) (z j) = 0) ∧
      (∀ j, u (j + 1) = advance (inside (N j)) ρ (τ j) (u j) (z j)) ∧
      ∀ n, ‖u n‖ ≤ Real.sqrt (b / m) * Real.exp (-(2 * ρ * ∑ j ∈ Finset.range n, τ j)) * ‖x‖ := by
  have hp (j : ℕ) := MetricProjection.cube (cover j) c
  choose S retained solve error using fun j => h.midpoint_solver (hp j) (ha j) (ht j)
  let u : ℕ → Lattice := Nat.rec x fun j y => advance (inside (N j)) ρ (τ j) y (S j y)
  let z (j : ℕ) := S j (u j)
  have exactStage (j : ℕ) : stageResidual (inside (N j)) ρ (amp j) (τ j) (u j) (z j) = 0 :=
    (solve j _ _).mpr rfl
  refine ⟨u, z, rfl, exactStage, fun _ => rfl, fun n => ?_⟩
  have run : MidpointRun (commutatorMetric R c) ρ (fun j => inside (N j)) τ u z n :=
    ⟨fun j _ => hp j, fun j _ => retained j _, fun _ _ => rfl⟩
  exact h.switched_midpoint run (fun j _ => ha j) (fun j _ => ht j) fun j _ => by
    rw [exactStage, inner_zero_right]

end
end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.MetricProjection.full' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.MetricProjection.full

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.MetricProjection.cube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.MetricProjection.cube

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.ShellThree.midpoint_growth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.ShellThree.midpoint_growth

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.midpoint_solver' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.midpoint_solver

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.MetricProjection.balance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.MetricProjection.balance

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.stepLoss_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.stepLoss_nonneg

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.MidpointRun.balance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.MidpointRun.balance

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.midpoint_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.midpoint_budget

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.switched_midpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.switched_midpoint

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.cube_midpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.cube_midpoint
