import Navier.CyclicTail.DriftSupport
import Navier.CyclicTail.RelaxationFive

/-!
# self-commutator metrics

The drift is K in H_a = I + (a/6) K. Compress K before taking either product.
The correction coefficient c is γ/2 in the report, in particular 1/6 for its
primary witness. The scale and crossing inequalities below are finite premises.
-/

namespace Navier.CyclicTail.Lattice.Relaxation

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

/-- Both endpoints of each step must lie within radius R. The drift itself
already excludes the deleted inner cube at both ends. -/
def compressedDrift (R : ℕ) : Op :=
  (inside R).comp (drift.comp (inside R))

/-- Identity plus c times the self-commutator of the compressed drift. -/
def commutatorMetric (R : ℕ) (c : ℝ) : Op :=
  let K := compressedDrift R
  ContinuousLinearMap.id ℝ Lattice + c • ((adjoint K).comp K - K.comp (adjoint K))

theorem adjoint_compressedDrift (R : ℕ) (x : Lattice) :
    adjoint (compressedDrift R) x = inside R (adjoint drift (inside R x)) := by
  have symm (u v : Lattice) : ⟪inside R u, v⟫_ℝ = ⟪u, inside R v⟫_ℝ := by
    simp only [inside, sub_apply, id_apply, inner_sub_left, inner_sub_right, exterior_inner]
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left, compressedDrift, comp_apply, comp_apply, symm, adjoint_inner_left,
    symm]

theorem commutatorMetric_pair (R : ℕ) (c : ℝ) (x y : Lattice) :
    ⟪commutatorMetric R c x, y⟫_ℝ = ⟪x, y⟫_ℝ +
      c * (⟪compressedDrift R x, compressedDrift R y⟫_ℝ -
        ⟪adjoint (compressedDrift R) x, adjoint (compressedDrift R) y⟫_ℝ) := by
  simp only [commutatorMetric, add_apply, id_apply, smul_apply, sub_apply, comp_apply,
    inner_add_left, real_inner_smul_left, inner_sub_left, adjoint_inner_left, adjoint_inner_right]

theorem commutatorMetric_selfAdjoint (R : ℕ) (c : ℝ) :
    IsSelfAdjoint (commutatorMetric R c) := by
  rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff]
  intro x y
  rw [real_inner_comm _ x, commutatorMetric_pair, commutatorMetric_pair, real_inner_comm y,
    real_inner_comm (compressedDrift R y), real_inner_comm (adjoint (compressedDrift R) y)]

theorem exterior_nested {R N : ℕ} (h : R ≤ N) (x : Lattice) :
    exterior R (exterior N x) = exterior N x := by
  refine lp.ext (funext fun k => ?_)
  simp only [exterior_apply]
  split
  · rfl
  · rename_i hk
    rw [if_neg (fun ⟨i, hi⟩ => hk ⟨i, h.trans_lt hi⟩)]

theorem commutatorMetric_outside {R N : ℕ} (h : R ≤ N) (c : ℝ)
    (q : Lattice) (hq : exterior N q = q) : commutatorMetric R c q = q := by
  have hq' := exterior_nested h q
  rw [hq] at hq'
  have z : inside R q = 0 := by simp [inside, hq']
  have f : compressedDrift R q = 0 := by simp [compressedDrift, z]
  simp [commutatorMetric, f, adjoint_compressedDrift, z]

theorem compressedDrift_checker (R : ℕ) (x : Lattice) :
    compressedDrift R (checker x) = -checker (compressedDrift R x) := by
  have flip (y : Lattice) : inside R (checker y) = checker (inside R y) := by
    refine lp.ext (funext fun k => ?_)
    simp only [inside, sub_apply, id_apply, lp.coeFn_sub, Pi.sub_apply, exterior_apply,
      checker_apply]
    split <;> simp
  simp only [compressedDrift, comp_apply, flip, anticommute, map_neg]

theorem adjoint_compressedDrift_checker (R : ℕ) (x : Lattice) :
    adjoint (compressedDrift R) (checker x) = -checker (adjoint (compressedDrift R) x) := by
  apply ext_inner_right ℝ
  intro y
  obtain ⟨z, rfl⟩ : ∃ z, y = checker z := ⟨checker y, (checker_checker y).symm⟩
  rw [adjoint_inner_left, compressedDrift_checker, inner_neg_right, checker.inner_map_map,
    inner_neg_left, checker.inner_map_map, adjoint_inner_left]

theorem commutatorMetric_checker (R : ℕ) (c : ℝ) (x : Lattice) :
    commutatorMetric R c (checker x) = checker (commutatorMetric R c x) := by
  simp only [commutatorMetric, add_apply, id_apply, smul_apply, sub_apply, comp_apply,
    compressedDrift_checker, adjoint_compressedDrift_checker, map_neg, neg_neg,
    map_add, map_smul, map_sub]

private theorem exterior_commute (R N : ℕ) (x : Lattice) :
    exterior R (exterior N x) = exterior N (exterior R x) := by
  refine lp.ext (funext fun k => ?_)
  simp only [exterior_apply]
  split_ifs <;> rfl

theorem exterior_eq_zero_of_le {R N : ℕ} (h : R ≤ N) {p : Lattice}
    (hp : exterior R p = 0) : exterior N p = 0 := by
  rw [← exterior_nested h, exterior_commute, hp, map_zero]

private theorem inside_exterior (R N : ℕ) (x : Lattice) :
    inside R (exterior N x) = exterior N (inside R x) := by
  rw [inside, sub_apply, id_apply, sub_apply, id_apply, map_sub, exterior_commute]

private theorem neighbor_outside {N : ℕ} {k : Wave} (hk : ∃ i, N + 1 < (k i).natAbs)
    (j : Fin 3) (s : Bool) : ∃ i, N < (neighbor k j s i).natAbs := by
  obtain ⟨i, hi⟩ := hk
  refine ⟨i, ?_⟩
  cases s <;> simp only [neighbor, sign] <;> split_ifs <;> omega

private theorem drift_zero {x : Lattice} {k : Wave}
    (h : ∀ j s, x (neighbor k j s) = 0) : drift x k = 0 := by
  simp [drift_action, h, block, project]

/-- Forward and adjoint transport of a cube-supported input reach at most
the next shell. The adjoint statement follows by testing exterior inputs. -/
theorem amplitude_support {N : ℕ} (a : ℝ) {p : Lattice} (hp : exterior N p = 0) :
    exterior (N + 1) (atAmplitude a p) = 0 ∧
    exterior (N + 1) (adjoint (atAmplitude a) p) = 0 := by
  have f : exterior (N + 1) (drift p) = 0 := by
    refine lp.ext (funext fun k => ?_)
    rw [exterior_apply]
    split
    · rename_i hk
      apply drift_zero
      intro j s
      have e := congrArg (fun x : Lattice => x (neighbor k j s)) hp
      dsimp only at e
      rw [exterior_apply, if_pos (neighbor_outside hk j s)] at e
      exact e
    · rfl
  have g (q : Lattice) :
      exterior N (drift (exterior (N + 1) q)) = drift (exterior (N + 1) q) := by
    refine lp.ext (funext fun k => ?_)
    rw [exterior_apply]
    split
    · rfl
    · rename_i hk
      symm
      apply drift_zero
      intro j s
      rw [exterior_apply, if_neg]
      intro h
      exact hk (by simpa only [neighbor_reverse] using neighbor_outside h j (!s))
  have d : exterior (N + 1) (adjoint drift p) = 0 := by
    apply ext_inner_right ℝ
    intro q
    rw [exterior_inner, adjoint_inner_left, inner_zero_left, real_inner_comm]
    exact supported_inner (g q) hp
  simp only [atAmplitude, map_add, map_smul, adjoint_id, id_apply, add_apply, smul_apply,
    exterior_eq_zero_of_le (Nat.le_succ N) hp, f, d, smul_zero, add_zero, and_self]

theorem commutatorMetric_exterior {R N : ℕ} (h : R ≤ N) (c : ℝ) (p : Lattice) :
    exterior N (commutatorMetric R c p) = exterior N p := by
  have hs := commutatorMetric_selfAdjoint R c
  rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff] at hs
  apply ext_inner_right ℝ
  intro q
  rw [exterior_inner, hs, commutatorMetric_outside h c _ (exterior_idem N q), exterior_inner]

/-- The directed crossing at cube five lives entirely on shell six. -/
theorem commutatorMetric_crossing_shell {R : ℕ} (hR : R ≤ 5) (c a : ℝ)
    {p : Lattice} (hp : exterior 5 p = 0) :
    let y := exterior 5 (adjoint (atAmplitude a) (commutatorMetric R c p) + atAmplitude a p)
    exterior 5 y = y ∧ exterior 6 y = 0 := by
  have h : exterior 5 (commutatorMetric R c p) = 0 := by
    rw [commutatorMetric_exterior hR, hp]
  refine ⟨exterior_idem 5 _, ?_⟩
  rw [exterior_commute 6 5, exterior_nested (by decide : 5 ≤ 6), map_add,
    (amplitude_support a h).2, (amplitude_support a hp).1, add_zero]

/-- If the correction stops before shell five, its contribution cannot reach
shell six. Thus the unweighted crossing suffices even for the weighted test. -/
theorem commutatorMetric_crossing_eq {R : ℕ} (hR : R ≤ 4) (c a : ℝ) (p : Lattice) :
    exterior 5 (adjoint (atAmplitude a) (commutatorMetric R c p) + atAmplitude a p) =
    exterior 5 (adjoint (atAmplitude a) p + atAmplitude a p) := by
  have h : exterior 4 (commutatorMetric R c p - p) = 0 := by
    rw [map_sub, commutatorMetric_exterior hR, sub_self]
  have z := (amplitude_support a h).2
  rw [map_sub, map_sub, sub_eq_zero] at z
  rw [map_add, map_add, z]

private theorem compressed_active (R : ℕ) (x : Lattice) :
    compressedDrift R (exterior 2 x) = compressedDrift R x ∧
    adjoint (compressedDrift R) (exterior 2 x) = adjoint (compressedDrift R) x := by
  constructor
  · rw [compressedDrift, comp_apply, comp_apply, inside_exterior, drift_exterior_two]
    rfl
  · rw [adjoint_compressedDrift, adjoint_compressedDrift, inside_exterior,
      adjoint_drift_exterior_two]

theorem commutatorMetric_inner (R : ℕ) (c : ℝ) (q : Lattice) (hq : exterior 2 q = 0) :
    commutatorMetric R c q = q := by
  obtain ⟨f, g⟩ := compressed_active R q
  rw [hq, map_zero] at f g
  simp [commutatorMetric, ← f, ← g]

/-- Only the active sites through the correction radius enter the scale tests. -/
theorem commutatorMetric_scale {R : ℕ} {c m b : ℝ} (hm : m ≤ 1) (hb : 1 ≤ b)
    (scale : ∀ p, exterior R p = 0 → exterior 2 p = p →
      m * ‖p‖ ^ 2 ≤ ⟪commutatorMetric R c p, p⟫_ℝ ∧
      ⟪commutatorMetric R c p, p⟫_ℝ ≤ b * ‖p‖ ^ 2) (x : Lattice) :
    m * ‖x‖ ^ 2 ≤ ⟪commutatorMetric R c x, x⟫_ℝ ∧
    ⟪commutatorMetric R c x, x⟫_ℝ ≤ b * ‖x‖ ^ 2 := by
  let p := inside R (exterior 2 x)
  have hp : exterior R p = 0 := by simp [p, inside, exterior_idem]
  have ht : exterior 2 p = p := by
    unfold p
    rw [← inside_exterior, exterior_idem]
  have norm : ‖p‖ ≤ ‖x‖ := by
    apply lp.norm_mono (by norm_num)
    intro k
    simp only [p, inside, sub_apply, id_apply, lp.coeFn_sub, Pi.sub_apply, exterior_apply]
    split_ifs <;> simp
  have keep : inside R p = inside R (exterior 2 x) := by
    change inside R p = p
    simp [inside, hp]
  have f : compressedDrift R p = compressedDrift R x := by
    refine Eq.trans ?_ (compressed_active R x).1
    simp only [compressedDrift, comp_apply, keep]
  have g : adjoint (compressedDrift R) p = adjoint (compressedDrift R) x := by
    refine Eq.trans ?_ (compressed_active R x).2
    rw [adjoint_compressedDrift, adjoint_compressedDrift, keep]
  have e := scale p hp ht
  simp only [commutatorMetric_pair, f, g, real_inner_self_eq_norm_sq] at e ⊢
  have d := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) norm 2)
  constructor <;> linarith only [e, mul_le_mul_of_nonneg_right hm d,
    mul_le_mul_of_nonneg_right hb d]

private theorem amplitude_inner (a : ℝ) {q : Lattice} (hq : exterior 2 q = 0) :
    atAmplitude a q = q ∧ adjoint (atAmplitude a) q = q := by
  have f := drift_exterior_two q
  have g := adjoint_drift_exterior_two q
  rw [hq, map_zero] at f g
  simp [atAmplitude, ← f, ← g]

/-- The deleted cube contributes an independent identity block to the shifted
energy and contributes nothing to either direction of the crossing. -/
theorem metric_split {M : Op} (hs : IsSelfAdjoint M)
    (inner : ∀ q, exterior 2 q = 0 → M q = q) (ρ : ℝ) {p q : Lattice}
    (hp : exterior 2 p = p) (hq : exterior 2 q = 0) :
    slack M ρ 20 (p + q) =
      slack M ρ 20 p + (1 - ρ) * ‖q‖ ^ 2 ∧
    exterior 5 (adjoint (atAmplitude 20) (M (p + q)) +
      atAmplitude 20 (p + q)) =
    exterior 5 (adjoint (atAmplitude 20) (M p) + atAmplitude 20 p) := by
  obtain ⟨f, g⟩ := amplitude_inner 20 hq
  have h := inner q hq
  constructor
  · rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff] at hs
    have pq := supported_inner hp hq
    have qp : ⟪q, p⟫_ℝ = 0 := by rw [real_inner_comm, pq]
    have mq : ⟪M p, q⟫_ℝ = 0 := by rw [hs, h, pq]
    have qp' : ⟪q, atAmplitude 20 p⟫_ℝ = 0 := by rw [← adjoint_inner_left, g, qp]
    simp only [slack, map_add, h, f, smul_add, inner_add_left, inner_sub_right,
      inner_add_right, real_inner_smul_right, mq, qp', qp, real_inner_self_eq_norm_sq]
    ring
  · have z := exterior_eq_zero_of_le (by decide : 2 ≤ 5) hq
    simp only [map_add, h, f, g, z, add_zero]

theorem commutatorMetric_split (R : ℕ) (c ρ : ℝ) {p q : Lattice}
    (hp : exterior 2 p = p) (hq : exterior 2 q = 0) :
    slack (commutatorMetric R c) ρ 20 (p + q) =
      slack (commutatorMetric R c) ρ 20 p + (1 - ρ) * ‖q‖ ^ 2 ∧
    exterior 5 (adjoint (atAmplitude 20) (commutatorMetric R c (p + q)) +
      atAmplitude 20 (p + q)) =
    exterior 5 (adjoint (atAmplitude 20) (commutatorMetric R c p) + atAmplitude 20 p) :=
  metric_split (commutatorMetric_selfAdjoint R c) (commutatorMetric_inner R c) ρ hp hq

/-- Both finite tests may omit the deleted cube when the metric fixes it. -/
theorem five_active_metric {M : Op} {m b ρ : ℝ}
    (hs : IsSelfAdjoint M) (outside : ∀ q, exterior 5 q = q → M q = q)
    (inner : ∀ q, exterior 2 q = 0 → M q = q)
    (comm : ∀ p, M (checker p) = checker (M p))
    (gap : ρ < 43 / 75)
    (hm : 0 < m) (hm' : m ≤ 1) (hb : 1 ≤ b)
    (scale : ∀ p, exterior 5 p = 0 → exterior 2 p = p →
      m * ‖p‖ ^ 2 ≤ ⟪M p, p⟫_ℝ ∧
      ⟪M p, p⟫_ℝ ≤ b * ‖p‖ ^ 2)
    (core : ∀ p, exterior 5 p = 0 → exterior 2 p = p →
      ‖exterior 5 (adjoint (atAmplitude 20) (M p) + atAmplitude 20 p)‖ ^ 2 /
        (4 * (43 / 75 - ρ)) ≤ slack M ρ 20 p) :
    CommonMetric M m b ρ := by
  refine five_even_metric gap hm hm' hb hs outside comm ?_ ?_
  all_goals
    intro x hx
    let p := exterior 2 x
    let q := inside 2 x
    have hp : exterior 2 p = p := exterior_idem 2 x
    have hp' : exterior 5 p = 0 := by rw [exterior_commute 5 2 x, hx, map_zero]
    have hq : exterior 2 q = 0 := by simp [q, inside, exterior_idem]
    rw [show x = p + q by simp [p, q, inside]]
  · have pq := supported_inner hp hq
    have qp : ⟪q, p⟫_ℝ = 0 := by rw [real_inner_comm, pq]
    rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff] at hs
    rw [norm_add_sq_real, pq, map_add, inner q hq,
      inner_add_left, inner_add_right, inner_add_right, hs p q, inner q hq, pq, qp,
      real_inner_self_eq_norm_sq]
    constructor <;> linarith only [scale p hp' hp, mul_le_mul_of_nonneg_right hm' (sq_nonneg ‖q‖),
      mul_le_mul_of_nonneg_right hb (sq_nonneg ‖q‖)]
  obtain ⟨energy, crossing⟩ := metric_split hs inner ρ hp hq
  rw [energy, crossing]
  exact (core p hp' hp).trans (le_add_of_nonneg_right
    (mul_nonneg (by linarith only [gap]) (sq_nonneg _)))

/-- For the family it suffices to test scale on its correction space and
the directed Schur bound on the active cube five. Both tests use the same c. -/
theorem five_commutator_metric {R : ℕ} {c m b ρ : ℝ}
    (hR : R ≤ 5) (gap : ρ < 43 / 75)
    (hm : 0 < m) (hm' : m ≤ 1) (hb : 1 ≤ b)
    (scale : ∀ p, exterior R p = 0 → exterior 2 p = p →
      m * ‖p‖ ^ 2 ≤ ⟪commutatorMetric R c p, p⟫_ℝ ∧
      ⟪commutatorMetric R c p, p⟫_ℝ ≤ b * ‖p‖ ^ 2)
    (core : ∀ p, exterior 5 p = 0 → exterior 2 p = p →
      ‖exterior 5 (adjoint (atAmplitude 20) (commutatorMetric R c p) + atAmplitude 20 p)‖ ^ 2 /
        (4 * (43 / 75 - ρ)) ≤ slack (commutatorMetric R c) ρ 20 p) :
    CommonMetric (commutatorMetric R c) m b ρ := by
  exact five_active_metric (commutatorMetric_selfAdjoint R c) (commutatorMetric_outside hR c)
    (commutatorMetric_inner R c) (commutatorMetric_checker R c) gap hm hm' hb
    (fun p _ _ => commutatorMetric_scale hm' hb scale p) core

theorem five_commutator_decay {R : ℕ} {c m b ρ T a : ℝ}
    (hR : R ≤ 5) (hr : 0 < ρ) (gap : ρ < 43 / 75)
    (hm : 0 < m) (hm' : m ≤ 1) (hb : 1 ≤ b)
    (scale : ∀ p, exterior R p = 0 → exterior 2 p = p →
      m * ‖p‖ ^ 2 ≤ ⟪commutatorMetric R c p, p⟫_ℝ ∧
      ⟪commutatorMetric R c p, p⟫_ℝ ≤ b * ‖p‖ ^ 2)
    (core : ∀ p, exterior 5 p = 0 → exterior 2 p = p →
      ‖exterior 5 (adjoint (atAmplitude 20) (commutatorMetric R c p) + atAmplitude 20 p)‖ ^ 2 /
        (4 * (43 / 75 - ρ)) ≤ slack (commutatorMetric R c) ρ 20 p)
    (hT : 0 ≤ T) (ha : |a| ≤ 20) :
    ‖NormedSpace.exp (T • (-atAmplitude a))‖ ≤
      Real.sqrt (b / m) * Real.exp (-(ρ * T)) := by
  exact (five_commutator_metric hR gap hm hm' hb scale core).decay hr hT ha

end
end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.five_commutator_metric' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.five_commutator_metric

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.adjoint_compressedDrift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.adjoint_compressedDrift

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_pair

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_selfAdjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_selfAdjoint

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_outside' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_outside

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_checker' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_checker

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.amplitude_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.amplitude_support

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_exterior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_exterior

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_crossing_shell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_crossing_shell

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_crossing_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_crossing_eq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_inner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_inner

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_scale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_scale

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.commutatorMetric_split

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.five_commutator_decay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.five_commutator_decay
