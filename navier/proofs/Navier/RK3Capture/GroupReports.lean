import Navier.RK3Capture.GroupBuoyancy

/-! Index-level correspondence for the grouped paths in
Equations::account and add_buoyancy_work_in. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Finset Navier.ExactSumCapture.Worker

namespace Weighted

variable {A C : Type}

structure Chunk (A C : Type) where
  stage : Stage
  axis : A
  cells : List C
  count : 2 * cells.length + 2 < 2^64

def Chunk.indices (chunk : Chunk A C) : List (Stage × A × C) :=
  chunk.cells.map fun i => (chunk.stage, chunk.axis, i)

/-- Rust can skip a whole axis when its coefficient vanishes. -/
def required [Fintype A] [Fintype C] (keep : A → C → Bool) : List (Stage × A × C) :=
  let faces := univ.filter (fun p : A × C => keep p.1 p.2)
  Stage.ORDER.val.flatMap fun s => faces.toList.map fun p => (s, p)

def atFace (u f : Stage → A → C → ℝ) (p : Stage × A × C) :=
  realValue (weight p.1) * f p.1 p.2.1 p.2.2 * u p.1 p.2.1 p.2.2

theorem flatten_sum (u f : Stage → A → C → ℝ) (op : Chunk A C → Increment)
    (localEq : ∀ chunk, (op chunk).value = (chunk.indices.map (atFace u f)).sum)
    (xs : List (Chunk A C)) :
    ((xs.map op).map Increment.value).sum =
      ((xs.flatMap Chunk.indices).map (atFace u f)).sum := by
  induction xs with
  | nil => simp
  | cons chunk xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, localEq, ih,
      List.flatMap_cons, List.map_append, List.sum_append]

variable [Fintype A] [Fintype C]

theorem required_sum (u f : Stage → A → C → ℝ) (keep : A → C → Bool)
    (skip : ∀ s a i, keep a i = false → u s a i * f s a i = 0) :
    ((required keep).map (atFace u f)).sum = numerator (fun s => work (u s) (f s)) := by
  classical
  let faces := univ.filter (fun p : A × C => keep p.1 p.2)
  have each (s : Stage) :
      ((faces.toList.map (fun p => (s, p))).map (atFace u f)).sum =
        realValue (weight s) * work (u s) (f s) := by
    rw [List.map_map, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset,
      sum_filter, Fintype.sum_prod_type, work, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [pairing, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    cases h : keep a i with
    | true => simp only [if_true, Function.comp_apply, atFace]; ac_rfl
    | false => simp [skip s a i h]
  change ((Stage.ORDER.val.flatMap fun s => faces.toList.map fun p => (s, p)).map _).sum = _
  simp only [schedule.1, List.flatMap_cons, List.flatMap_nil, List.map_append, List.sum_append,
    List.map_nil, List.sum_nil, add_zero, each, weight, one_value, four_value, one_mul,
    numerator, add_assoc]

structure Covers (keep : A → C → Bool) (op : Chunk A C → Increment) (run : Result Acc) : Prop where
  slabs : ∃ xs : List (Chunk A C), xs.length < 2^64 ∧ Execution (xs.map op) run ∧
    (xs.flatMap Chunk.indices).Perm (required keep)

theorem Covers.correct (u f : Stage → A → C → ℝ) {keep : A → C → Bool}
    {op : Chunk A C → Increment} {p : Result Acc} (h : Covers keep op p)
    (skip : ∀ s a i, keep a i = false → u s a i * f s a i = 0)
    (localEq : ∀ chunk, (op chunk).value = (chunk.indices.map (atFace u f)).sum) :
    Represents p (numerator (fun s => work (u s) (f s))) := by
  obtain ⟨xs, count, run, visits⟩ := h.slabs
  have cert := run.represents (by rwa [List.length_map])
  rw [flatten_sum u f op localEq, (visits.map (atFace u f)).sum_eq, required_sum u f keep skip] at cert
  exact cert

variable {p q : Result Acc} {dt volume : U64}

theorem paired {rates : Stage → ℝ} (ht : exponent dt < 2047) (hv : exponent volume < 2047)
    (left : Represents p (numerator rates)) (right : Represents q (numerator rates)) :
    Reports p q dt volume rates := by
  obtain ⟨r, l, u, good, eq⟩ := left.agree right
  exact reports (Report.same_scaled l u good eq dt volume _ ht hv (by decide))

variable (u : Stage → A → C → Sample)

def speeds (s : Stage) (a : A) (i : C) : ℝ := (u s a i).value

def force (d : A → Sample) (chunk : Chunk A C) : Increment :=
  uniform chunk.stage (d chunk.axis) (chunk.cells.map (u chunk.stage chunk.axis))
    (by rw [List.length_map]; have := chunk.count; omega)

def enabled (d : A → Sample) (a : A) (_ : C) : Bool := decide ((d a).value ≠ 0)

/-- The drive here is the stored drive, zeroed on walled axes. -/
theorem force_reports (d : A → Sample) (ht : exponent dt < 2047) (hv : exponent volume < 2047)
    (left : Covers (enabled d) (force u d) p) (right : Covers (enabled d) (force u d) q) :
    Reports p q dt volume (fun s => work (speeds u s) (fun a _ => (d a).value)) := by
  have cert : ∀ r, Covers (enabled d) (force u d) r →
      Represents r (numerator fun s => work (speeds u s) (fun a _ => (d a).value)) := by
    intro r h
    apply h.correct (speeds u) (fun _ a _ => (d a).value)
    · intro s a i skip
      simp [enabled] at skip
      rw [skip, mul_zero]
    · intro chunk
      rw [force, uniform_work, Chunk.indices, List.map_map, List.map_map]
      rfl
  exact paired ht hv (cert _ left) (cert _ right)

variable {m : Mesh A C} (w : Walls m) (b : A → Sample)
variable (c : Stage → C → Sample) (z : Stage → A → Option Sample)

def sample (m : Mesh A C) (chunk : Chunk A C) : Slab where
  rows := chunk.cells.map fun i =>
    ⟨c chunk.stage (m.prev chunk.axis i), c chunk.stage i, u chunk.stage chunk.axis i⟩
  count := by rw [List.length_map]; exact chunk.count

def thermal (m : Mesh A C) (chunk : Chunk A C) : Increment :=
  (sample u c m chunk).buoyancy (z chunk.stage chunk.axis) (b chunk.axis) chunk.stage

def moving (a : A) (i : C) : Bool := enabled b a i && !w.cut a i

/-- The adapter passes no reference for periodic axes or a zero neutral. -/
theorem buoyancy_reports (ht : exponent dt < 2047) (hv : exponent volume < 2047)
    (closed : ∀ s, w.Closed (speeds u s))
    (left : Covers (moving w b) (thermal u b c z m) p)
    (right : Covers (moving w b) (thermal u b c z m) q) :
    Reports p q dt volume (fun s => work (speeds u s)
      (m.buoyancy (fun a => (b a).value) (fun i => (c s i).value)
        (fun a => Row.base (z s a)))) := by
  let f := fun s => m.buoyancy (fun a => (b a).value) (fun i => (c s i).value)
    (fun a => Row.base (z s a))
  have cert : ∀ r, Covers (moving w b) (thermal u b c z m) r →
      Represents r (numerator fun s => work (speeds u s) (f s)) := by
    intro r h
    apply h.correct (speeds u) f
    · intro s a i skip
      cases cut : w.cut a i with
      | true => rw [closed s a i cut, zero_mul]
      | false =>
        simp [moving, enabled, cut] at skip
        simp [f, Mesh.buoyancy, Navier.StaggeredCapture.lift, skip]
    · intro chunk
      rw [thermal, Slab.power, Chunk.indices, List.map_map]
      simp only [sample, List.map_map]
      rfl
  exact paired ht hv (cert _ left) (cert _ right)

end Weighted

/-- info: 'Navier.RK3Capture.Weighted.Covers.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.Covers.correct

/-- info: 'Navier.RK3Capture.Weighted.force_reports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.force_reports

/-- info: 'Navier.RK3Capture.Weighted.buoyancy_reports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.buoyancy_reports

end
end Navier.RK3Capture
