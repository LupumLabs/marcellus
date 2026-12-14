import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Order.Lattice

/-!
# Finite envelopes of orbit norms

A family consisting of the first powers of two commuting operators gives a
common nonincreasing norm if each terminal power and the mixed product are
contractions.
-/

namespace Navier.Analysis

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Family

variable {ι : Type*} [Fintype ι] [Nonempty ι] (F : ι → E →L[ℝ] E)

def envelope (x : E) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => ‖F i x‖)

theorem envelope_le (x : E) {a : ℝ} (h : ∀ i, ‖F i x‖ ≤ a) : envelope F x ≤ a :=
  Finset.sup'_le _ _ fun i _ => h i

theorem le_envelope (i : ι) (x : E) : ‖F i x‖ ≤ envelope F x :=
  Finset.le_sup' (fun j => ‖F j x‖) (Finset.mem_univ i)

theorem envelope_attained (x : E) : ∃ i, envelope F x = ‖F i x‖ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖F i x‖)
  exact ⟨i, hi⟩

theorem envelope_continuous : Continuous (envelope F) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => (F i).continuous.norm

theorem envelope_add (x y : E) : envelope F (x + y) ≤ envelope F x + envelope F y := by
  apply envelope_le
  intro i
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (le_envelope F i x) (le_envelope F i y))

theorem envelope_smul (c : ℝ) (x : E) : envelope F (c • x) = |c| * envelope F x := by
  apply le_antisymm
  · apply envelope_le
    intro i
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_envelope F i x) (abs_nonneg _)
  · obtain ⟨i, eq⟩ := envelope_attained F x
    rw [eq, ← Real.norm_eq_abs c, ← norm_smul, ← map_smul]
    exact le_envelope F i _

end Family

variable (U : Bool → E →L[ℝ] E)

/-- Retain the identity and both pure powers of each degree below the horizon. -/
def powerFamily (n : ℕ) (i : Bool × Fin n) : E →L[ℝ] E := U i.1 ^ i.2.val

theorem powerFamily_lower (n : ℕ) [NeZero n] (x : E) : ‖x‖ ≤ envelope (powerFamily U n) x := by
  simpa only [powerFamily, Fin.val_zero, pow_zero, one_apply_eq_self] using
    le_envelope (powerFamily U n) (false, 0) x

/-- Advance a pure power by one step, or use commutation to put the mixed
contraction outside the remaining power. -/
theorem envelope_step {n : ℕ} [NeZero n] (terminal : ∀ b, ‖U b ^ n‖ ≤ 1)
    (comm : ∀ b, Commute (U (!b)) (U b)) (mixed : ∀ b, ‖U (!b) * U b‖ ≤ 1)
    (b : Bool) (x : E) :
    envelope (powerFamily U n) (U b x) ≤ envelope (powerFamily U n) x := by
  have pure (k : ℕ) (hk : k ≤ n) : ‖(U b ^ k) x‖ ≤ envelope (powerFamily U n) x := by
    rcases hk.lt_or_eq with lt | rfl
    · exact le_envelope (powerFamily U n) (b, ⟨k, lt⟩) x
    · exact ((U b ^ k).le_of_opNorm_le (terminal b) x).trans
        (by simpa only [one_mul] using powerFamily_lower U k x)
  apply envelope_le
  rintro ⟨a, k, hk⟩
  change ‖(U a ^ k * U b) x‖ ≤ _
  by_cases same : a = b
  · rw [same, ← pow_succ]
    exact pure (k + 1) hk
  have opp : a = !b := by cases a <;> cases b <;> first | rfl | exact (same rfl).elim
  cases k with
  | zero =>
    simpa only [pow_zero, one_mul, pow_one] using pure 1 hk
  | succ k =>
    rw [opp, pow_succ', mul_assoc, ((comm b).pow_left k).eq, ← mul_assoc]
    refine ((U (!b) * U b).le_of_opNorm_le (mixed b) ((U (!b) ^ k) x)).trans ?_
    rw [one_mul]
    exact le_envelope (powerFamily U n) (!b, ⟨k, Nat.lt_of_succ_lt hk⟩) x

end
end Navier.Analysis

/-- info: 'Navier.Analysis.envelope_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.envelope_le

/-- info: 'Navier.Analysis.le_envelope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.le_envelope

/-- info: 'Navier.Analysis.envelope_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.envelope_attained

/-- info: 'Navier.Analysis.envelope_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.envelope_continuous

/-- info: 'Navier.Analysis.envelope_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.envelope_add

/-- info: 'Navier.Analysis.envelope_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.envelope_smul

/-- info: 'Navier.Analysis.powerFamily_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.powerFamily_lower

/-- info: 'Navier.Analysis.envelope_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.envelope_step
