import Navier.ObservationCertificates.StationaryReplayModel
import Navier.StationaryReplayCapture.Folds

/-! Bind both captured row actions to a single sparse transition table. -/

open scoped BigOperators

namespace Navier.ObservationCertificates.StationaryReplay

open Aeneas Aeneas.Std Result NavierStationaryReplayCapture Navier.StationaryReplayCapture

noncomputable section

variable {n : ℕ}

/-- A captured slice with exactly one word per state. -/
structure Words (n : ℕ) where
  words : Slice I128
  length : words.val.length = n

def Words.read (x : Words n) (i : Fin n) : ℤ :=
  valueAt x.words.val i.val

/-- The correspondence supplied by the native law constructor. The outgoing
slices and incoming index lists must resolve to the full relevant filters of
the same edge table. -/
structure LawTape (n : ℕ) where
  edges : Slice replay.Edge
  masses : Words n
  address : Fin n → Usize
  address_val : ∀ i, (address i).val = i.val
  outgoing : Fin n → Slice replay.Edge
  incoming : Fin n → Slice Usize
  outgoing_eq : ∀ i, (outgoing i).val =
    edges.val.filter (fun e => decide (e.source.val = i.val))
  incoming_eq : ∀ i, (incoming i).val.filterMap (fun k => edges.val[k.val]?) =
    edges.val.filter (fun e => decide (e.target.val = i.val))
  edge_bounds : ∀ e ∈ edges.val, e.source.val < n ∧ e.target.val < n
  weight_nonneg : ∀ e ∈ edges.val, 0 ≤ e.weight.val
  transitionScale : ℤ
  massScale : ℤ
  transitionScale_pos : 0 < transitionScale
  massScale_pos : 0 < massScale
  mass_pos : ∀ i, 0 < masses.read i
  mass_total : ∑ i, masses.read i = massScale

namespace LawTape

/-- Matrix entries are the sums of actual edge words at their coordinates. -/
def law (t : LawTape n) : LawWords n where
  transition i j := (t.edges.val.map fun e =>
    if e.source.val = i.val ∧ e.target.val = j.val then e.weight.val else 0).sum
  mass := t.masses.read
  transitionScale := t.transitionScale
  massScale := t.massScale

def ForwardCall (t : LawTape n) (x : Words n) (i : Fin n) (expected : ℤ) : Prop :=
  ∃ out : I128, replay.fold_forward (t.outgoing i) (t.address i) x.words = ok (some out) ∧
    out.val = expected

def AdjointCall (t : LawTape n) (x : Words n) (i : Fin n) (expected : ℤ) : Prop :=
  ∃ out : I128,
    replay.fold_weighted_adjoint t.edges (t.incoming i) (t.address i) t.masses.words x.words =
      ok (some out) ∧ out.val = expected

def PairCall (t : LawTape n) (x y : Words n) (expected : ℤ) : Prop :=
  ∃ out : I128, replay.fold_pairing t.masses.words x.words y.words = ok (some out) ∧
    out.val = expected

private theorem sum_weighted_by_coordinate (edges : List replay.Edge)
    (keep : replay.Edge → Prop) [DecidablePred keep] (coordinate : replay.Edge → Nat)
    (bounded : ∀ e ∈ edges, coordinate e < n) (weight : replay.Edge → ℤ) (value : Nat → ℤ) :
    (∑ j : Fin n, (edges.map (fun e =>
      if keep e ∧ coordinate e = j.val then weight e else 0)).sum * value j.val) =
      ((edges.filter (fun e => decide (keep e))).map
        (fun e => weight e * value (coordinate e))).sum := by
  induction edges with
  | nil => simp
  | cons e edges ih =>
    have inside := bounded e (by simp)
    have tail_inside : ∀ x ∈ edges, coordinate x < n := by
      intro x hx
      exact bounded x (List.mem_cons_of_mem e hx)
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    rw [ih tail_inside]
    by_cases chosen : keep e
    · let j : Fin n := ⟨coordinate e, inside⟩
      have pick (i : Fin n) : coordinate e = i.val ↔ i = j := by
        constructor
        · intro h
          exact Fin.ext h.symm
        · rintro rfl
          rfl
      simp [chosen, pick, ite_mul, j]
    · simp [chosen]

theorem forward_exact (t : LawTape n) {x : Words n} {i : Fin n} {expected : ℤ}
    (h : t.ForwardCall x i expected) : t.law.forward x.read i = expected := by
  obtain ⟨out, called, reported⟩ := h
  have meaning := fold_forward_accepted called
  rw [← reported, meaning.value]
  simp only [LawWords.forward, law, Words.read, forwardSum, t.outgoing_eq i]
  exact sum_weighted_by_coordinate t.edges.val (fun e => e.source.val = i.val)
    (fun e => e.target.val) (fun e he => (t.edge_bounds e he).2)
    (fun e => e.weight.val) (valueAt x.words.val)

private theorem sum_resolved_indices (edges : List replay.Edge) (indices : List Usize)
    (masses values : List I128) :
    weightedAdjointSum edges indices masses values =
      ((indices.filterMap (fun k => edges[k.val]?)).map (fun e =>
        valueAt masses e.source.val * e.weight.val * valueAt values e.source.val)).sum := by
  induction indices with
  | nil => rfl
  | cons k indices ih =>
    simp only [weightedAdjointSum, List.map_cons, List.sum_cons] at ih ⊢
    cases found : edges[k.val]? <;> simp [weightedAdjointTerm, found, ih]

theorem adjoint_exact (t : LawTape n) {x : Words n} {i : Fin n} {expected : ℤ}
    (h : t.AdjointCall x i expected) : t.law.backward x.read i = expected := by
  obtain ⟨out, called, reported⟩ := h
  have meaning := fold_weighted_adjoint_accepted called
  rw [← reported, meaning.value, sum_resolved_indices, t.incoming_eq i]
  calc
    t.law.backward x.read i =
      ∑ j : Fin n, (t.edges.val.map (fun e =>
        if e.target.val = i.val ∧ e.source.val = j.val then e.weight.val else 0)).sum *
        (valueAt t.masses.words.val j.val * valueAt x.words.val j.val) := by
      unfold LawWords.backward
      apply Finset.sum_congr rfl
      intro j _
      simp only [law, Words.read, and_comm]
      ring
    _ = ((t.edges.val.filter (fun e => decide (e.target.val = i.val))).map (fun e =>
        e.weight.val * (valueAt t.masses.words.val e.source.val *
          valueAt x.words.val e.source.val))).sum :=
      sum_weighted_by_coordinate t.edges.val (fun e => e.target.val = i.val)
        (fun e => e.source.val) (fun e he => (t.edge_bounds e he).1) (fun e => e.weight.val)
        (fun k => valueAt t.masses.words.val k * valueAt x.words.val k)
    _ = _ := by simp only [mul_assoc, mul_left_comm]

theorem pair_exact (t : LawTape n) {x y : Words n} {expected : ℤ}
    (h : t.PairCall x y expected) : t.law.pair x.read y.read = expected := by
  obtain ⟨out, called, reported⟩ := h
  have meaning := fold_pairing_accepted called
  rw [← reported, meaning.value]
  let term := pairingTerm t.masses.words.val x.words.val y.words.val
  calc
    t.law.pair x.read y.read = ∑ i : Fin n, term i.val := rfl
    _ = ∑ i ∈ Finset.range n, term i := Fin.sum_univ_eq_sum_range term n
    _ = _ := by
      simp only [pairingSum, t.masses.length]
      rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]

/-- The captured checks on the constant vector certify row normalization and
stationarity at the declared scales. -/
structure Admission (t : LawTape n) where
  ones : Words n
  ones_read : ∀ i, ones.read i = 1
  row : ∀ i, t.ForwardCall ones i t.transitionScale
  stationarity : ∀ i, t.AdjointCall ones i (t.masses.read i * t.transitionScale)

theorem admit (t : LawTape n) (h : t.Admission) : t.law.Valid := by
  have ones_eq : h.ones.read = fun _ => 1 := funext h.ones_read
  refine ⟨t.transitionScale_pos, t.massScale_pos, ?_, t.mass_pos, t.mass_total, ?_, ?_⟩
  · intro i j
    apply List.sum_nonneg
    intro weight hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
    split
    · exact t.weight_nonneg e he
    · exact le_rfl
  · intro i
    change t.law.forward (fun _ => 1) i = t.transitionScale
    simpa only [ones_eq] using t.forward_exact (h.row i)
  · intro i
    change t.law.backward (fun _ => 1) i = t.masses.read i * t.transitionScale
    simpa only [ones_eq] using t.adjoint_exact (h.stationarity i)

end LawTape

end
end Navier.ObservationCertificates.StationaryReplay
