import Navier.CyclicTail.FiveInvariant
import Navier.CyclicTail.RelaxationCommutator

/-!
# signed sectors for finite metric corrections

Each scale bound and the Schur complement is a real symmetric form.
All three use the same signed columns, including their orbit masses.
-/

namespace Navier.CyclicTail.Lattice.Relaxation

open scoped InnerProductSpace
open ContinuousLinearMap Five

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

inductive MetricTest
  | lower
  | upper
  | schur
  deriving DecidableEq

/-- Structural obligations for a candidate, independent of positivity. -/
structure SectorCandidate (M : Op) : Prop where
  selfAdjoint : IsSelfAdjoint M
  outside : ∀ q, exterior 5 q = q → M q = q
  deleted : ∀ q, exterior 2 q = 0 → M q = q
  even : ∀ p, M (checker p) = checker (M p)
  transport : ∀ r e {x y}, carried r e x y → carried r e (M x) (M y)

variable (R : ℕ) (c : ℝ) (M : Op) (m b ρ : ℝ)

/-- The directed crossings are combined before taking their Gram matrix. -/
def candidateCrossing : Op :=
  (exterior 5).comp ((adjoint (atAmplitude 20)).comp M + atAmplitude 20)

def shiftedGenerator : Op :=
  atAmplitude 20 - ρ • ContinuousLinearMap.id ℝ Lattice

/-- Symmetrize the generator pairing because the drift is not self-adjoint. -/
def candidateForm (t : MetricTest) (u v : Lattice) : ℝ :=
  match t with
  | .lower => ⟪M u, v⟫_ℝ - m * ⟪u, v⟫_ℝ
  | .upper => b * ⟪u, v⟫_ℝ - ⟪M u, v⟫_ℝ
  | .schur =>
    (⟪M u, shiftedGenerator ρ v⟫_ℝ + ⟪M v, shiftedGenerator ρ u⟫_ℝ) / 2 -
      ⟪candidateCrossing M u, candidateCrossing M v⟫_ℝ / (4 * (43 / 75 - ρ))

theorem candidateForm_symm (hs : IsSelfAdjoint M) (t : MetricTest) (u v : Lattice) :
    candidateForm M m b ρ t u v = candidateForm M m b ρ t v u := by
  rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff] at hs
  cases t <;> dsimp only [candidateForm]
  · rw [hs u v, real_inner_comm u, real_inner_comm u]
  · rw [hs u v, real_inner_comm u, real_inner_comm u]
  · rw [add_comm, real_inner_comm (candidateCrossing M u)]

def metricCrossing : Op := candidateCrossing (commutatorMetric R c)

def metricForm := candidateForm (commutatorMetric R c) m b ρ

theorem metricForm_symm (t : MetricTest) (u v : Lattice) :
    metricForm R c m b ρ t u v = metricForm R c m b ρ t v u :=
  candidateForm_symm _ m b ρ (commutatorMetric_selfAdjoint R c) t u v

section Symmetry

variable (r : Fin 3) (e : Sector) {x y : Lattice}

private theorem carried_compressed (h : carried r e x y) :
    carried r e (compressedDrift R x) (compressedDrift R y) :=
  carried_inside r e R (carried_forward r e (carried_inside r e R h))

private theorem carried_adj_compressed (h : carried r e x y) :
    carried r e (adjoint (compressedDrift R) x) (adjoint (compressedDrift R) y) := by
  rw [adjoint_compressedDrift, adjoint_compressedDrift]
  exact carried_inside r e R (carried_backward r e (carried_inside r e R h))

private theorem carried_metric (h : carried r e x y) :
    carried r e (commutatorMetric R c x) (commutatorMetric R c y) :=
  carried_add r e h (carried_smul r e c (carried_sub r e
    (carried_adj_compressed R r e (carried_compressed R r e h))
    (carried_compressed R r e (carried_adj_compressed R r e h))))

private theorem carried_crossing
    (transport : ∀ r e {x y}, carried r e x y → carried r e (M x) (M y))
    (h : carried r e x y) :
    carried r e (candidateCrossing M x) (candidateCrossing M y) :=
  carried_out r e (carried_add r e (carried_adj_amp r e (transport r e h))
    (carried_amp r e h))

private theorem carried_shifted (h : carried r e x y) :
    carried r e (shiftedGenerator ρ x) (shiftedGenerator ρ y) :=
  carried_sub r e (carried_amp r e h) (carried_smul r e ρ h)

end Symmetry

private def signedMetric
    (transport : ∀ r e {x y}, carried r e x y → carried r e (M x) (M y))
    (t : MetricTest) : SignedForm where
  form := candidateForm M m b ρ t
  scale := by
    intro a d u v
    cases t <;> simp only [candidateForm, map_smul, real_inner_smul_left, real_inner_smul_right] <;>
      ring
  sum_left := by
    intro ι S f v
    cases t <;> simp only [candidateForm, map_sum, sum_inner, inner_sum, Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  sum_right := by
    intro ι S f v
    cases t <;> simp only [candidateForm, map_sum, sum_inner, inner_sum, Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  invariant := by
    intro r e x y v w h g
    have hx := transport r e h
    have hv := transport r e g
    cases t <;> dsimp only [candidateForm]
    · rw [carried_inner r e hx g, carried_inner r e h g]
    · rw [carried_inner r e hx g, carried_inner r e h g]
    · rw [carried_inner r e hx (carried_shifted ρ r e g),
        carried_inner r e hv (carried_shifted ρ r e h),
        carried_inner r e (carried_crossing M r e transport h) (carried_crossing M r e transport g)]

/-- Entries are defined on the physical columns, before any rounding. -/
def candidateEntry (t : MetricTest) (σ : Sector) (u v : ↥(keys σ)) : ℝ :=
  candidateForm M m b ρ t (column σ u.val) (column σ v.val)

theorem candidateEntry_symm (hs : IsSelfAdjoint M) (t : MetricTest)
    (σ : Sector) (u v : ↥(keys σ)) :
    candidateEntry M m b ρ t σ u v = candidateEntry M m b ρ t σ v u :=
  candidateForm_symm M m b ρ hs t _ _

theorem commutator_candidate {R : ℕ} (hR : R ≤ 5) (c : ℝ) :
    SectorCandidate (commutatorMetric R c) where
  selfAdjoint := commutatorMetric_selfAdjoint R c
  outside := commutatorMetric_outside hR c
  deleted := commutatorMetric_inner R c
  even := commutatorMetric_checker R c
  transport := fun r e _ _ h => carried_metric R c r e h

private def signedCommutator (t : MetricTest) : SignedForm :=
  signedMetric (commutatorMetric R c) m b ρ (fun r e _ _ h => carried_metric R c r e h) t

/-- A matrix on exactly the valid keys. The full relative-reflection sum
accounts for paths crossing a coordinate plane. -/
def sectorEntry (t : MetricTest) (σ : Sector) (u v : ↥(keys σ)) : ℝ :=
  (signedCommutator R c m b ρ t).entry σ u.val v.val

theorem sectorEntry_relative (t : MetricTest) (σ : Sector) (u v : ↥(keys σ)) :
    sectorEntry R c m b ρ t σ u v = (mult u.val.1 : ℝ) * mult v.val.1 / 8 *
      ∑ f : Sector, amp σ f v.val *
        metricForm R c m b ρ t (impulse u.val) (impulse (reflect f v.val)) := rfl

theorem sectorEntry_eq (t : MetricTest) (σ : Sector) (u v : ↥(keys σ)) :
    sectorEntry R c m b ρ t σ u v =
      metricForm R c m b ρ t (column σ u.val) (column σ v.val) := by
  exact (((signedCommutator R c m b ρ t).column_form σ σ u.val v.val).trans (if_pos rfl)).symm

theorem sectorEntry_symm (t : MetricTest) (σ : Sector) (u v : ↥(keys σ)) :
    sectorEntry R c m b ρ t σ u v = sectorEntry R c m b ρ t σ v u := by
  rw [sectorEntry_eq, sectorEntry_eq, metricForm_symm]

/-- Any transported candidate can use the same twelve matrix tests. -/
theorem SectorCandidate.common {M : Op} {m b ρ : ℝ} (candidate : SectorCandidate M)
    (gap : ρ < 43 / 75) (hm : 0 < m) (hm' : m ≤ 1) (hb : 1 ≤ b)
    (checks : ∀ t σ, representative σ → ∀ x : ↥(keys σ) → ℝ,
      0 ≤ ∑ i, ∑ j, candidateEntry M m b ρ t σ i j * x i * x j) :
    CommonMetric M m b ρ := by
  have bound (t : MetricTest) (p : Lattice) (hp : exterior 5 p = 0) (ht : exterior 2 p = p) :
      0 ≤ candidateForm M m b ρ t p p := by
    let B := signedMetric M m b ρ candidate.transport t
    have h := retained_mem p hp
    rw [ht] at h
    apply B.covered_nonneg _ h
    intro σ hs
    apply B.positive_of_keys σ
    intro x
    have same (u v : ↥(keys σ)) : B.entry σ u.val v.val = candidateEntry M m b ρ t σ u v :=
      ((B.column_form σ σ u.val v.val).trans (if_pos rfl)).symm
    simp_rw [same]
    exact checks t σ hs x
  refine five_active_metric candidate.selfAdjoint candidate.outside candidate.deleted
    candidate.even gap hm hm' hb ?_ ?_
  · intro p hp ht
    simpa only [candidateForm, real_inner_self_eq_norm_sq, sub_nonneg] using
      And.intro (bound .lower p hp ht) (bound .upper p hp ht)
  · intro p hp ht
    have h := bound .schur p hp ht
    simp only [candidateForm, add_self_div_two, real_inner_self_eq_norm_sq, sub_nonneg] at h
    exact h

/-- The twelve finite quadratic tests certify a common energy at
every amplitude between -20 and 20, with the original exterior constant. -/
theorem five_sector_metric {R : ℕ} {c m b ρ : ℝ}
    (hR : R ≤ 5) (gap : ρ < 43 / 75)
    (hm : 0 < m) (hm' : m ≤ 1) (hb : 1 ≤ b)
    (checks : ∀ t σ, representative σ → ∀ x : ↥(keys σ) → ℝ,
      0 ≤ ∑ i, ∑ j, sectorEntry R c m b ρ t σ i j * x i * x j) :
    CommonMetric (commutatorMetric R c) m b ρ := by
  refine (commutator_candidate hR c).common gap hm hm' hb ?_
  intro t σ hs x
  have h := checks t σ hs x
  simp_rw [sectorEntry_eq] at h
  exact h

theorem five_sector_decay {R : ℕ} {c m b ρ T a : ℝ}
    (hR : R ≤ 5) (hr : 0 < ρ) (gap : ρ < 43 / 75)
    (hm : 0 < m) (hm' : m ≤ 1) (hb : 1 ≤ b)
    (checks : ∀ t σ, representative σ → ∀ x : ↥(keys σ) → ℝ,
      0 ≤ ∑ i, ∑ j, sectorEntry R c m b ρ t σ i j * x i * x j)
    (hT : 0 ≤ T) (ha : |a| ≤ 20) :
    ‖NormedSpace.exp (T • (-atAmplitude a))‖ ≤
      Real.sqrt (b / m) * Real.exp (-(ρ * T)) := by
  exact (five_sector_metric hR gap hm hm' hb checks).decay hr hT ha

end
end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.five_sector_metric' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.five_sector_metric

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.sectorEntry_symm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.sectorEntry_symm

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.five_sector_decay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.five_sector_decay

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.SectorCandidate.common' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.SectorCandidate.common
