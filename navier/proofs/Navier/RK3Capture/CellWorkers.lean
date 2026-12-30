import Navier.RK3Capture.ScalarLedger

/-! Completed scalar slabs pass through `StepSums::observe_scalar` on
their worker. A successful `Session::finish` merges the worker sums.
Model any assignment of claimed slabs, including idle workers. -/

namespace Navier.RK3Capture

open Finset NavierRK3Capture rk3 Navier.ExactSumCapture
open Aeneas Aeneas.Std Result
open Navier.SourceProofs.Word (exponent)

set_option autoImplicit false
set_option exponentiation.threshold 16384

variable {C : Type}

/-- The captured stage order visits the reporting branch exactly once. -/
theorem reporting_stage :
    Stage.ORDER.val.map Stage.completes_step = [ok false, ok false, ok true] ∧
      Stage.completes_step .Third = ok true := by
  rw [schedule.1]
  exact ⟨rfl, rfl⟩

/-- Each claim appends a whole slab to one worker's local sequence.
Read the claims in order of assignment, independent of completion. -/
inductive Dispatch : List (List C) → List (List C) → Prop where
  | idle (n : ℕ) : Dispatch [] (List.replicate n [])
  | claim {slabs left right : List (List C)} {seen : List C} (cells : List C)
      (prior : Dispatch slabs (left ++ seen :: right)) :
      Dispatch (slabs ++ [cells]) (left ++ (seen ++ cells) :: right)

/-- The final worker order is a permutation of the original cells,
even if one worker processes several nonconsecutive slabs. -/
theorem Dispatch.covers {slabs workers : List (List C)} (d : Dispatch slabs workers) :
    slabs.flatten.Perm workers.flatten := by
  induction d with
  | idle n => simp
  | @claim slabs left right seen cells prior ih =>
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc] at ih ⊢
    apply (ih.append_right cells).trans
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

variable [Fintype C]

/-- Given the solver's disjoint slab cover, arbitrary successful dispatches
use exactly the same window and all 136 words as the serial path. The
volume factor acts on the exact sum before conversion to binary64. -/
theorem Dispatch.integral {slabs workers : List (List C)} (d : Dispatch slabs workers)
    (x : C → U64) (finite : ∀ i, exponent (x i) < 2047)
    (all : slabs.flatten.Perm (univ : Finset C).toList)
    (size : slabs.flatten.length < 2^64) (volume : ℝ) :
    ∃ w a, (serial (slabs.flatten.map x)).run = ok (w, a) ∧
      (batched (workers.map (List.map x))).run = ok (w, a) ∧ Valid a w ∧
      ((stored a w : ℝ) / 2^4352) * volume = volume * ∑ i, realValue (x i) := by
  classical
  have hf : FiniteInputs (slabs.flatten.map x) := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    exact finite i
  have count : (slabs.flatten.map x).length < 2^192 := by
    rw [List.length_map]
    exact lt_trans size (by decide)
  have perm := d.covers.map x
  rw [List.map_flatten (L := workers)] at perm
  obtain ⟨w, a, run, pooled, valid, exactSum⟩ :=
    partition_invariant _ _ hf count perm
  refine ⟨w, a, run, pooled, valid, ?_⟩
  rw [exactSum, List.map_map, (all.map (realValue ∘ x)).sum_eq,
    ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset, mul_comm]
  rfl

/-- info: 'Navier.RK3Capture.reporting_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reporting_stage

/-- info: 'Navier.RK3Capture.Dispatch.covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Dispatch.covers

/-- info: 'Navier.RK3Capture.Dispatch.integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Dispatch.integral

end Navier.RK3Capture
