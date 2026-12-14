import Max.Whitney.WhitneyPatchChainReplay
import Max.Whitney.WhitneyPatchChainSoundness

/-! The recorded port and seam columns enumerate the physical boundary edges of the
four-patch chain. Each reported port force is the difference of its incident reactions. -/

namespace Max.WhitneyPatchChainPorts

open Aeneas Aeneas.Std
open MaxEllipsoidCurlSource.patch_curl.chain.kernel (support_is_interval)
open WhitneyChainKernelEval (supportRun)
open WhitneyChainKernelSoundness (bitAt supports_iff_runningIntersection)
open WhitneyPatchChainData (traceEdge seamEdge seamReaction reducedField)
open WhitneyPatchChainReplay (Port SeamColumn traceIndex traceForce reducedTrace)
open WhitneyPatchChainMesh (active TargetEdge)
open WhitneyPatchChainSoundness

set_option autoImplicit false

private instance (s : Fin 3) (e : TargetEdge) : Decidable (e ∈ seam active s) :=
  inferInstanceAs (Decidable (e ∈ active s.castSucc ∧ e ∈ active s.succ))

private instance (p : Fin 4) (e : TargetEdge) : Decidable (e ∈ boundary active p) :=
  inferInstanceAs (Decidable (e ∈ active p ∧
    ∃ j : Fin 3, (p = j.castSucc ∨ p = j.succ) ∧ e ∈ seam active j))

private def supportWord (order : Fin 4 → Fin 4) (e : TargetEdge) : Slice Bool :=
  ⟨List.ofFn fun i => decide (e ∈ active (order i)), by
    have count : 4 ≤ UScalar.cMax .Usize := by decide
    simpa [UScalar.rMax, Usize.rMax, Usize.max, Usize.numBits] using
      count.trans (UScalar.cMax_le_rMax .Usize)⟩

private def agrees (expected : Bool) : Result Bool → Bool
  | .ok found => found == expected
  | _ => false

private theorem agrees_iff (expected : Bool) (result : Result Bool) :
    agrees expected result = true ↔ result = .ok expected := by
  cases result <;> simp [agrees]

theorem support_replays : ∀ e, support_is_interval (supportWord id e) = .ok true := by
  have all : ∀ e, agrees true (supportRun (supportWord id e)).val = true := by decide +kernel
  intro e
  exact (supportRun (supportWord id e)).property.symm.trans ((agrees_iff _ _).mp (all e))

/-- The same frame with the middle owners swapped has a gap on edge one. -/
theorem reordered_support_rejected :
    support_is_interval (supportWord ![0, 2, 1, 3] 1) = .ok false := by
  let run := supportRun (supportWord ![0, 2, 1, 3] 1)
  exact run.property.symm.trans ((agrees_iff _ _).mp (by decide +kernel))

/-- Captured admission certifies the geometry-derived support words. -/
theorem interval : RunningIntersection active :=
  (supports_iff_runningIntersection active (supportWord id)
    (fun _ => by simp [supportWord, Slice.length])
    (fun e i => by
      change ((List.ofFn fun p : Fin 4 => decide (e ∈ active p))[i.val]?.getD false = true) ↔ _
      rw [List.getElem?_ofFn, dif_pos i.isLt]
      simp)).mp support_replays

theorem cover : ∀ e : TargetEdge, ∃ p, e ∈ active p := by decide +kernel

private theorem ports_active : ∀ p i, traceEdge p i ∈ boundary active p := by decide +kernel
private theorem seams_active : ∀ s i, seamEdge s i ∈ seam active s := by decide +kernel

def portId (p : Fin 4) (i : Port p) : boundary active p := ⟨traceEdge p i, ports_active p i⟩
def seamId (s : Fin 3) (i : SeamColumn s) : seam active s := ⟨seamEdge s i, seams_active s i⟩

def spineColumn (s : Fin 3) : SeamColumn s := (0 : Fin 2)

/-- Global edge zero crosses every seam and carries three distinct nonzero reactions. -/
theorem spine_reactions :
    (∀ s : Fin 3, (seamId s (spineColumn s)).val = 0 ∧ seamReaction s (spineColumn s) ≠ 0) ∧
    (∀ s t : Fin 3, seamReaction s (spineColumn s) = seamReaction t (spineColumn t) → s = t) := by decide +kernel

theorem port_surj (p : Fin 4) : Function.Surjective (portId p) := by
  have exhaust : ∀ p e, e ∈ boundary active p → ∃ i, traceEdge p i = e := by decide +kernel
  exact fun e => (exhaust p e.val e.property).imp fun _ h => Subtype.ext h

theorem seam_surj (s : Fin 3) : Function.Surjective (seamId s) := by
  have exhaust : ∀ s e, e ∈ seam active s → ∃ i, seamEdge s i = e := by decide +kernel
  exact fun e => (exhaust s e.val e.property).imp fun _ h => Subtype.ext h

theorem trace_index (p : Fin 4) (i : Port p) : traceIndex p (traceEdge p i) = some i :=
  (by decide +kernel : ∀ p i, traceIndex p (traceEdge p i) = some i) p i

private theorem lookup (s : Fin 3) (i : SeamColumn s) :
    (traceIndex s.castSucc (seamEdge s i)).isSome ∧ (traceIndex s.succ (seamEdge s i)).isSome :=
  (by decide +kernel : ∀ s i, (traceIndex s.castSucc (seamEdge s i)).isSome ∧
    (traceIndex s.succ (seamEdge s i)).isSome) s i

def leftIndex (s : Fin 3) (i : SeamColumn s) : Port s.castSucc :=
  (traceIndex s.castSucc (seamEdge s i)).get (lookup s i).1

def rightIndex (s : Fin 3) (i : SeamColumn s) : Port s.succ :=
  (traceIndex s.succ (seamEdge s i)).get (lookup s i).2

theorem left_edge (s : Fin 3) (i : SeamColumn s) : traceEdge s.castSucc (leftIndex s i) = seamEdge s i :=
  (by decide +kernel : ∀ s i, traceEdge s.castSucc (leftIndex s i) = seamEdge s i) s i

theorem right_edge (s : Fin 3) (i : SeamColumn s) : traceEdge s.succ (rightIndex s i) = seamEdge s i :=
  (by decide +kernel : ∀ s i, traceEdge s.succ (rightIndex s i) = seamEdge s i) s i

theorem left_seam_value {F : Type*} [Field F] (s : Fin 3) (i : SeamColumn s) (v : Local active F s.castSucc) :
    leftSeam active s v (seamId s i) = trace active s.castSucc v (portId _ (leftIndex s i)) :=
  congrArg v (Subtype.ext (left_edge s i).symm)

theorem right_seam_value {F : Type*} [Field F] (s : Fin 3) (i : SeamColumn s) (v : Local active F s.succ) :
    rightSeam active s v (seamId s i) = trace active s.succ v (portId _ (rightIndex s i)) :=
  congrArg v (Subtype.ext (right_edge s i).symm)

open Matrix in
theorem reduced_seam_trace (s : Fin 3) (i : SeamColumn s) :
    (reducedTrace s.castSucc *ᵥ reducedField s.castSucc) (leftIndex s i) =
      (reducedTrace s.succ *ᵥ reducedField s.succ) (rightIndex s i) := by
  have hl := trace_index s.castSucc (leftIndex s i)
  have hr := trace_index s.succ (rightIndex s i)
  rw [left_edge] at hl
  rw [right_edge] at hr
  simpa only [hl, hr, Option.elim_some] using WhitneyPatchChainReplay.reduced_trace_replays s i

open Matrix in
/-- A field reproducing the replayed port values agrees on all physical seam edges. -/
theorem matched_of_port_values {x : Fields active ℝ}
    (values : ∀ p i, trace active p (x p) (portId p i) = ((reducedTrace p *ᵥ reducedField p) i : ℝ)) :
    Matched active x := by
  intro s
  funext e
  obtain ⟨i, rfl⟩ := seam_surj s e
  rw [left_seam_value, right_seam_value, values, values, reduced_seam_trace]

noncomputable section

/-- Actual seam forces, applied in the globally oriented edge order. -/
def reactions : Reactions (F := ℝ) active :=
  fun s => ∑ i, (seamReaction s i : ℝ) • LinearMap.proj (seamId s i)

private def indicator (p : Fin 4) (e : TargetEdge) : boundary active p → ℝ :=
  fun k => if k.val = e then 1 else 0

private def coefficient (s : Fin 3) (e : TargetEdge) : ℚ :=
  ∑ i, seamReaction s i * (if seamEdge s i = e then 1 else 0)

private theorem coefficient_eq : ∀ s e,
    coefficient s e = WhitneyPatchChainReplay.outgoing s.castSucc e ∧
    coefficient s e = WhitneyPatchChainReplay.incoming s.succ e := by decide +kernel

private theorem left_indicator (s : Fin 3) (e : TargetEdge) :
    reactions s (leftPort active s (indicator s.castSucc e)) = (coefficient s e : ℝ) := by
  simp only [reactions, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    leftPort, LinearMap.funLeft_apply, indicator, seamId, coefficient, Rat.cast_sum, Rat.cast_mul,
    apply_ite Rat.cast, Rat.cast_one, Rat.cast_zero]

private theorem right_indicator (s : Fin 3) (e : TargetEdge) :
    reactions s (rightPort active s (indicator s.succ e)) = (coefficient s e : ℝ) := by
  simp only [reactions, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    rightPort, LinearMap.funLeft_apply, indicator, seamId, coefficient, Rat.cast_sum, Rat.cast_mul,
    apply_ite Rat.cast, Rat.cast_one, Rat.cast_zero]

private theorem outgoing_indicator (p : Fin 4) (e : TargetEdge) :
    outgoing active reactions p (indicator p e) = (WhitneyPatchChainReplay.outgoing p e : ℝ) := by
  refine Fin.lastCases ?_ (fun s => ?_) p
  · simp only [outgoing, WhitneyPatchChainReplay.outgoing, Fin.snoc_last, LinearMap.zero_apply, Rat.cast_zero]
  · rw [outgoing, Fin.snoc_castSucc, LinearMap.comp_apply, left_indicator, (coefficient_eq s e).1]

private theorem incoming_indicator (p : Fin 4) (e : TargetEdge) :
    incoming active reactions p (indicator p e) = (WhitneyPatchChainReplay.incoming p e : ℝ) := by
  refine Fin.cases ?_ (fun s => ?_) p
  · simp [incoming, WhitneyPatchChainReplay.incoming]
  · rw [incoming, Fin.cons_succ, LinearMap.comp_apply, right_indicator, (coefficient_eq s e).2]

private theorem indicator_force (p : Fin 4) (i : Port p) :
    reaction active reactions p (indicator p (traceEdge p i)) = (traceForce p i : ℝ) := by
  rw [reaction, LinearMap.sub_apply, incoming_indicator, outgoing_indicator, traceForce, Rat.cast_sub]

private theorem expand (p : Fin 4) (v : boundary active p → ℝ) :
    v = ∑ i : Port p, v (portId p i) • indicator p (traceEdge p i) := by
  funext e
  obtain ⟨k, rfl⟩ := port_surj p e
  have inj : Function.Injective (traceEdge p) := by
    intro i j eq
    exact Option.some.inj ((trace_index p i).symm.trans ((congrArg (traceIndex p) eq).trans (trace_index p j)))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, indicator, portId, inj.eq_iff, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The replay row on each retained port equals the signed action of its adjacent seam
multipliers on every real boundary variation. -/
theorem reaction_eq (p : Fin 4) (v : boundary active p → ℝ) :
    reaction active reactions p v = ∑ i, (traceForce p i : ℝ) * v (portId p i) := by
  calc
    _ = reaction active reactions p (∑ i, v (portId p i) • indicator p (traceEdge p i)) :=
      congrArg _ (expand p v)
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, indicator_force, mul_comm]

end
end Max.WhitneyPatchChainPorts

/-- info: 'Max.WhitneyPatchChainPorts.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainPorts.interval

/-- info: 'Max.WhitneyPatchChainPorts.spine_reactions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainPorts.spine_reactions

/-- info: 'Max.WhitneyPatchChainPorts.reduced_seam_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainPorts.reduced_seam_trace

/-- info: 'Max.WhitneyPatchChainPorts.reaction_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainPorts.reaction_eq

/-- info: 'Max.WhitneyPatchChainPorts.matched_of_port_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainPorts.matched_of_port_values
