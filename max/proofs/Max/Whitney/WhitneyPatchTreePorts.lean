import Max.Whitney.WhitneyPatchTreeReplay
import Max.Whitney.WhitneyPatchTreeSoundness
import Max.Whitney.WhitneyTreeKernelEval
import Max.Whitney.WhitneyTreeKernelSoundness

/-! The captured parent and support scans admit the branching tree. The recorded port and seam
columns enumerate its physical boundary edges, and each port force is the sum of the child
seam reactions minus the parent seam reaction. -/

namespace Max.WhitneyPatchTreePorts

open Aeneas Aeneas.Std
open MaxWhitneyTreeSource.patch_curl.tree.kernel (first_late_parent tops_at_most_one)
open WhitneyTreeKernelEval (lateRun topsRun)
open WhitneyChainKernelSoundness (bitAt)
open WhitneyTreeKernelSoundness (parentAt scans_iff_admitted)
open WhitneyPatchTreeTopology (Admitted)
open WhitneyPatchTreeData (parent parentWords traceEdge seamEdge seamReaction reducedField)
open WhitneyPatchTreeReplay (Port SeamColumn traceIndex traceForce reducedTrace childSeams)
open WhitneyPatchTreeMesh (active TargetEdge)
open WhitneyPatchChainSoundness (Local Fields)
open WhitneyPatchTreeSoundness

set_option autoImplicit false

private instance (s : Fin 3) (e : TargetEdge) : Decidable (e ∈ seam active parent s) :=
  inferInstanceAs (Decidable (e ∈ active (parent s) ∧ e ∈ active s.succ))

private instance (p : Fin 4) (e : TargetEdge) : Decidable (e ∈ boundary active parent p) :=
  inferInstanceAs (Decidable (e ∈ active p ∧
    ∃ j : Fin 3, (p = parent j ∨ p = j.succ) ∧ e ∈ seam active parent j))

private def supportWord (e : TargetEdge) : Slice Bool :=
  ⟨List.ofFn fun i => decide (e ∈ active i), by
    have count : 4 ≤ UScalar.cMax .Usize := by decide
    simpa [UScalar.rMax, Usize.rMax, Usize.max, Usize.numBits] using
      count.trans (UScalar.cMax_le_rMax .Usize)⟩

private def agrees (expected : Bool) : Result Bool → Bool
  | .ok found => found == expected
  | _ => false

private theorem agrees_iff (expected : Bool) (result : Result Bool) :
    agrees expected result = true ↔ result = .ok expected := by
  cases result <;> simp [agrees]

private def admitsParents : Result (Option Usize) → Bool
  | .ok none => true
  | _ => false

private theorem admitsParents_iff (result : Result (Option Usize)) :
    admitsParents result = true ↔ result = .ok none := by
  rcases result with (_ | _ | _) | _ <;> simp [admitsParents]

/-- The captured parent scan admits `[0, 1, 1]`. -/
theorem parents_replay : first_late_parent parentWords = .ok none :=
  (lateRun parentWords).property.symm.trans
    ((admitsParents_iff _).mp (by decide +kernel))

theorem support_replays : ∀ e, tops_at_most_one parentWords (supportWord e) = .ok true := by
  have all : ∀ e, agrees true (topsRun parentWords (supportWord e)).val = true := by decide +kernel
  intro e
  exact (topsRun parentWords (supportWord e)).property.symm.trans ((agrees_iff _ _).mp (all e))

/-- Under parents `[0, 0, 1]`, siblings 1 and 2 share spoke 2, which their parent lacks. -/
theorem sibling_support_rejected :
    tops_at_most_one ⟨[0#usize, 0#usize, 1#usize], by scalar_tac⟩ (supportWord 2) = .ok false := by
  let run := topsRun ⟨[0#usize, 0#usize, 1#usize], by scalar_tac⟩ (supportWord 2)
  exact run.property.symm.trans ((agrees_iff _ _).mp (by decide +kernel))

/-- The chain's path parents `[0, 1, 2]` separate spoke 1 on patches 0 and 3. -/
theorem path_support_rejected :
    tops_at_most_one ⟨[0#usize, 1#usize, 2#usize], by scalar_tac⟩ (supportWord 1) = .ok false := by
  let run := topsRun ⟨[0#usize, 1#usize, 2#usize], by scalar_tac⟩ (supportWord 1)
  exact run.property.symm.trans ((agrees_iff _ _).mp (by decide +kernel))

/-- Both captured admission scans certify the rooted parents and the geometry-derived supports. -/
theorem admitted : Admitted active parent :=
  (scans_iff_admitted active parent parentWords (by decide +kernel)
    (by decide +kernel : ∀ j : Fin 3, parentAt parentWords j = parent j) (by norm_num) supportWord
    (fun _ => by simp [supportWord, Slice.length])
    (fun e i => by
      change ((List.ofFn fun p : Fin 4 => decide (e ∈ active p))[i.val]?.getD false = true) ↔ _
      rw [List.getElem?_ofFn, dif_pos i.isLt]
      simp)).mp ⟨parents_replay, support_replays⟩

theorem cover : ∀ e : TargetEdge, ∃ p, e ∈ active p := by decide +kernel

private theorem ports_active : ∀ p i, traceEdge p i ∈ boundary active parent p := by decide +kernel
private theorem seams_active : ∀ s i, seamEdge s i ∈ seam active parent s := by decide +kernel

def portId (p : Fin 4) (i : Port p) : boundary active parent p := ⟨traceEdge p i, ports_active p i⟩
def seamId (s : Fin 3) (i : SeamColumn s) : seam active parent s := ⟨seamEdge s i, seams_active s i⟩

/-- Hub spoke 2 lies on both child seams and carries two distinct nonzero reactions. -/
theorem sibling_reactions :
    (seamId 1 (1 : Fin 2)).val = 2 ∧ (seamId 2 (1 : Fin 2)).val = 2 ∧
      seamReaction 1 (1 : Fin 2) ≠ 0 ∧ seamReaction 2 (1 : Fin 2) ≠ 0 ∧
      seamReaction 1 (1 : Fin 2) ≠ seamReaction 2 (1 : Fin 2) := by
  decide +kernel

theorem port_surj (p : Fin 4) : Function.Surjective (portId p) := by
  have exhaust : ∀ p e, e ∈ boundary active parent p → ∃ i, traceEdge p i = e := by decide +kernel
  exact fun e => (exhaust p e.val e.property).imp fun _ h => Subtype.ext h

theorem seam_surj (s : Fin 3) : Function.Surjective (seamId s) := by
  have exhaust : ∀ s e, e ∈ seam active parent s → ∃ i, seamEdge s i = e := by decide +kernel
  exact fun e => (exhaust s e.val e.property).imp fun _ h => Subtype.ext h

theorem trace_index (p : Fin 4) (i : Port p) : traceIndex p (traceEdge p i) = some i :=
  (by decide +kernel : ∀ p i, traceIndex p (traceEdge p i) = some i) p i

private theorem lookup (s : Fin 3) (i : SeamColumn s) :
    (traceIndex (parent s) (seamEdge s i)).isSome ∧ (traceIndex s.succ (seamEdge s i)).isSome :=
  (by decide +kernel : ∀ s i, (traceIndex (parent s) (seamEdge s i)).isSome ∧
    (traceIndex s.succ (seamEdge s i)).isSome) s i

def parentIndex (s : Fin 3) (i : SeamColumn s) : Port (parent s) :=
  (traceIndex (parent s) (seamEdge s i)).get (lookup s i).1

def childIndex (s : Fin 3) (i : SeamColumn s) : Port s.succ :=
  (traceIndex s.succ (seamEdge s i)).get (lookup s i).2

theorem parent_edge (s : Fin 3) (i : SeamColumn s) :
    traceEdge (parent s) (parentIndex s i) = seamEdge s i :=
  (by decide +kernel : ∀ s i, traceEdge (parent s) (parentIndex s i) = seamEdge s i) s i

theorem child_edge (s : Fin 3) (i : SeamColumn s) : traceEdge s.succ (childIndex s i) = seamEdge s i :=
  (by decide +kernel : ∀ s i, traceEdge s.succ (childIndex s i) = seamEdge s i) s i

theorem parent_seam_value {F : Type*} [Field F] (s : Fin 3) (i : SeamColumn s)
    (v : Local active F (parent s)) :
    parentSeam active parent s v (seamId s i) =
      trace active parent (parent s) v (portId _ (parentIndex s i)) :=
  congrArg v (Subtype.ext (parent_edge s i).symm)

theorem child_seam_value {F : Type*} [Field F] (s : Fin 3) (i : SeamColumn s)
    (v : Local active F s.succ) :
    childSeam active parent s v (seamId s i) = trace active parent s.succ v (portId _ (childIndex s i)) :=
  congrArg v (Subtype.ext (child_edge s i).symm)

open Matrix in
theorem reduced_seam_trace (s : Fin 3) (i : SeamColumn s) :
    (reducedTrace (parent s) *ᵥ reducedField (parent s)) (parentIndex s i) =
      (reducedTrace s.succ *ᵥ reducedField s.succ) (childIndex s i) := by
  have hp := trace_index (parent s) (parentIndex s i)
  have hc := trace_index s.succ (childIndex s i)
  rw [parent_edge] at hp
  rw [child_edge] at hc
  simpa only [hp, hc, Option.elim_some] using WhitneyPatchTreeReplay.reduced_trace_replays s i

open Matrix in
/-- A field reproducing the replayed port values agrees on all physical seam edges. -/
theorem matched_of_port_values {x : Fields active ℝ}
    (values : ∀ p i,
      trace active parent p (x p) (portId p i) = ((reducedTrace p *ᵥ reducedField p) i : ℝ)) :
    Matched active parent x := by
  intro s
  funext e
  obtain ⟨i, rfl⟩ := seam_surj s e
  rw [parent_seam_value, child_seam_value, values, values, reduced_seam_trace]

noncomputable section

/-- Actual seam forces, applied in the globally oriented edge order. -/
def reactions : Reactions (F := ℝ) active parent :=
  fun s => ∑ i, (seamReaction s i : ℝ) • LinearMap.proj (seamId s i)

private def indicator (p : Fin 4) (e : TargetEdge) : boundary active parent p → ℝ :=
  fun k => if k.val = e then 1 else 0

private def coefficient (s : Fin 3) (e : TargetEdge) : ℚ :=
  ∑ i, seamReaction s i * (if seamEdge s i = e then 1 else 0)

/-- Seam `s` adds its coefficient at its parent and subtracts it at patch `s + 1`. -/
private theorem coefficient_eq : ∀ p e,
    (∑ s : Fin 3, ((if p = parent s then coefficient s e else 0) -
      if p = s.succ then coefficient s e else 0)) =
      WhitneyPatchTreeReplay.outgoing p e - WhitneyPatchTreeReplay.incoming p e := by
  decide +kernel

private theorem port_indicator (p : Fin 4) (s : Fin 3) (side : p = parent s ∨ p = s.succ)
    (e : TargetEdge) :
    reactions s (port active parent p s side (indicator p e)) = (coefficient s e : ℝ) := by
  simp only [reactions, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    port, LinearMap.funLeft_apply, indicator, seamId, coefficient, Rat.cast_sum, Rat.cast_mul,
    apply_ite Rat.cast, Rat.cast_one, Rat.cast_zero]

private theorem seam_term (p : Fin 4) (s : Fin 3) (e : TargetEdge) :
    ((if h : p = parent s then (reactions s).comp (port active parent p s (Or.inl h)) else 0) -
      (if h : p = s.succ then (reactions s).comp (port active parent p s (Or.inr h)) else 0))
        (indicator p e) =
      (((if p = parent s then coefficient s e else 0) -
        if p = s.succ then coefficient s e else 0 : ℚ) : ℝ) := by
  rw [LinearMap.sub_apply, Rat.cast_sub]
  congr 1 <;> split_ifs <;> simp [port_indicator]

private theorem indicator_force (p : Fin 4) (i : Port p) :
    reaction active parent reactions p (indicator p (traceEdge p i)) = (traceForce p i : ℝ) := by
  rw [reaction, LinearMap.sum_apply]
  refine (Finset.sum_congr rfl fun s _ => seam_term p s (traceEdge p i)).trans ?_
  rw [← Rat.cast_sum, coefficient_eq]
  rfl

private theorem expand (p : Fin 4) (v : boundary active parent p → ℝ) :
    v = ∑ i : Port p, v (portId p i) • indicator p (traceEdge p i) := by
  funext e
  obtain ⟨k, rfl⟩ := port_surj p e
  have inj : Function.Injective (traceEdge p) := by
    intro i j eq
    exact Option.some.inj ((trace_index p i).symm.trans ((congrArg (traceIndex p) eq).trans (trace_index p j)))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, indicator, portId, inj.eq_iff, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The replay row on each retained port equals the signed action of the incident seam
multipliers on every real boundary variation, including at the hub. -/
theorem reaction_eq (p : Fin 4) (v : boundary active parent p → ℝ) :
    reaction active parent reactions p v = ∑ i, (traceForce p i : ℝ) * v (portId p i) := by
  calc
    _ = reaction active parent reactions p (∑ i, v (portId p i) • indicator p (traceEdge p i)) :=
      congrArg _ (expand p v)
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, indicator_force, mul_comm]

end
end Max.WhitneyPatchTreePorts

/-- info: 'Max.WhitneyPatchTreePorts.parents_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreePorts.parents_replay

/-- info: 'Max.WhitneyPatchTreePorts.sibling_support_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreePorts.sibling_support_rejected

/-- info: 'Max.WhitneyPatchTreePorts.path_support_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreePorts.path_support_rejected

/-- info: 'Max.WhitneyPatchTreePorts.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreePorts.admitted

/-- info: 'Max.WhitneyPatchTreePorts.sibling_reactions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreePorts.sibling_reactions

/-- info: 'Max.WhitneyPatchTreePorts.reduced_seam_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreePorts.reduced_seam_trace

/-- info: 'Max.WhitneyPatchTreePorts.reaction_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreePorts.reaction_eq

/-- info: 'Max.WhitneyPatchTreePorts.matched_of_port_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreePorts.matched_of_port_values
