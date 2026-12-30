import Max.Generated.FieldBoundarySource
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-! Incidence of the planes normal to one grid axis. -/

namespace Max.Field.Boundary

open Aeneas Aeneas.Std Result WP
open MaxFieldFrameSource.field.domain
open MaxFieldBoundarySource.field.grid.boundary

set_option autoImplicit false

/-- Only tangential electric edges and normal magnetic faces lie on these planes. -/
def Active (e : Ends) (onPlanes : Bool) (n i : Nat) : Prop :=
  match onPlanes, e with
  | true, .Conducting => 0 < i ∧ i < n
  | true, .Open => i ≤ n
  | _, _ => i < n

theorem span_exact (e : Ends) (onPlanes : Bool) (n : Usize)
    (pos : 0 < n.val) (room : n.val < Usize.max) :
    ∃ r, span e n onPlanes = ok r ∧ r.start.val ≤ r.end.val ∧ r.end.val ≤ n.val + 1 ∧
      ∀ i, r.start.val ≤ i ∧ i < r.end.val ↔ Active e onPlanes n.val i := by
  have fits : n.val + (1#usize : Usize).val ≤ Usize.max := room
  obtain ⟨last, run, eq⟩ := spec_imp_exists (Usize.add_spec fits)
  change last.val = n.val + 1 at eq
  cases onPlanes <;> cases e <;> simp [span, Active, run, eq]
  exact ⟨pos, fun _ _ => Iff.rfl⟩

def top (e : Ends) (n j : Nat) : Nat :=
  match e with
  | .Periodic => if j + 1 = n then 0 else j + 1
  | _ => j + 1

theorem upper_exact (e : Ends) (n j : Usize) (hj : j.val < n.val) :
    ∃ i, upper e n j = ok i ∧ i.val = top e n.val j.val := by
  have fits : j.val + (1#usize : Usize).val ≤ Usize.max := by
    have := n.hmax
    scalar_tac
  obtain ⟨i, run, eq⟩ := spec_imp_exists (Usize.add_spec fits)
  change i.val = j.val + 1 at eq
  by_cases same : i = n
  · have h : j.val + 1 = n.val := eq.symm.trans (congrArg UScalar.val same)
    cases e <;> simp [upper, top, run, same, h]
  · have h : j.val + 1 ≠ n.val := fun heq => same ((UScalar.eq_equiv i n).mpr (eq.trans heq))
    cases e <;> simp [upper, top, run, same, eq, h]

def below (e : Ends) (n i : Nat) : Option Nat :=
  match i, e with
  | 0, .Periodic => some (n - 1)
  | 0, _ => none
  | i + 1, _ => some i

def above (n i : Nat) : Option Nat := if i < n then some i else none

theorem beside_exact (e : Ends) (n i : Usize) (pos : 0 < n.val) :
    ∃ l r, beside e n i = ok (Array.make 2#usize [l,r]) ∧
      l.map UScalar.val = below e n.val i.val ∧ r.map UScalar.val = above n.val i.val := by
  have last : (1#usize : Usize).val ≤ n.val := pos
  obtain ⟨m, sub, mv, _⟩ := spec_imp_exists (Usize.sub_spec last)
  change m.val = n.val - 1 at mv
  cases v : i.val with
  | zero =>
    have hi : i < n := by change i.val < n.val; omega
    cases e
    · refine ⟨some m, some i, ?_, ?_, ?_⟩ <;> simp [beside, below, above, v, hi, sub, mv, pos]
    · refine ⟨none, some i, ?_, rfl, ?_⟩ <;> simp [beside, above, v, hi, pos]
    · refine ⟨none, some i, ?_, rfl, ?_⟩ <;> simp [beside, above, v, hi, pos]
  | succ k =>
    have can : (1#usize : Usize).val ≤ i.val := by change 1 ≤ i.val; omega
    obtain ⟨j, pred, jv, _⟩ := spec_imp_exists (Usize.sub_spec can)
    have hj : j.val = k := by simpa [v] using jv
    by_cases h : i < n
    · have hk : k+1 < n.val := v ▸ (show i.val < n.val from h)
      refine ⟨some j, some i, ?_, ?_, ?_⟩ <;> simp [beside, below, above, v, h, pred, hj, hk]
    · have hk : ¬ k+1 < n.val := v ▸ (show ¬i.val < n.val from h)
      refine ⟨some j, none, ?_, ?_, ?_⟩ <;> simp [beside, below, above, v, h, pred, hj, hk]

/-- Incidence is the transpose of the map sending each cell to its upper plane.
A one-cell periodic axis uses both sides of the same cell. -/
theorem incident (e : Ends) {n i : Nat} (pos : 0 < n) (active : Active e true n i)
    (j : Nat) :
    (below e n i = some j ↔ j < n ∧ top e n j = i) ∧
    (above n i = some j ↔ j < n ∧ j = i) := by
  cases i <;> cases e <;> simp [below, above, top, Active] at * <;>
    (try split_ifs) <;> first | omega | (simp_all; omega)

theorem opening_iff (e : Ends) (n i : Usize) (pos : 0 < n.val)
    (active : Active e true n.val i.val) :
    opening e n i = ok true ↔ below e n.val i.val = none ∨ above n.val i.val = none := by
  cases e <;> cases v : i.val <;>
    simp [opening, below, above, UScalar.eq_equiv, v, Active] at * <;> omega

/-- A missing cell contributes nothing to the curl. -/
def sample (h : Nat → ℝ) (cell : Option Nat) := (cell.map h).getD 0

private theorem collect (e : Ends) {n : Nat} (E H : Nat → ℝ)
    (zero : ∀ i, ¬Active e true n i → E i = 0)
    (plane : Nat → Nat) (cell : Nat → Option Nat)
    (bound : ∀ j < n, plane j ≤ n)
    (inc : ∀ i, Active e true n i → ∀ j, cell i = some j ↔ j < n ∧ plane j = i) :
    ∑ j ∈ Finset.range n, E (plane j) * H j =
      ∑ i ∈ Finset.range (n+1), E i * sample H (cell i) := by
  calc
    _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range (n+1),
        if plane j = i then E i * H j else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have le := bound j (Finset.mem_range.mp hj)
      simp [le]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases ha : Active e true n i
      · have hi := inc i ha
        cases hc : cell i with
        | none =>
          simp only [hc, reduceCtorEq, false_iff] at hi
          refine (Finset.sum_eq_zero fun j hj => if_neg fun he =>
            hi j ⟨Finset.mem_range.mp hj, he⟩).trans ?_
          simp [sample]
        | some k =>
          obtain ⟨hk, eq⟩ := (hi k).mp hc
          rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
          · simp [eq, sample]
          · intro j hj ne
            exact if_neg fun he => ne (Option.some.inj
              (((hi j).mpr ⟨Finset.mem_range.mp hj, he⟩).symm.trans hc))
      · simp [zero i ha]

/-- Forward differences and negative backward differences are adjoints on the
stored planes. A conducting wall contributes zero, an open endpoint is retained. -/
theorem summation_by_parts (e : Ends) {n : Nat} (pos : 0 < n) (E H : Nat → ℝ)
    (zero : ∀ i, ¬Active e true n i → E i = 0) :
    ∑ j ∈ Finset.range n, (E (top e n j) - E j) * H j =
      ∑ i ∈ Finset.range (n+1), E i * (sample H (below e n i) - sample H (above n i)) := by
  have bound (j : Nat) (hj : j < n) : top e n j ≤ n := by
    cases e <;> simp [top] <;> (try split_ifs) <;> omega
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [collect e E H zero (top e n) (below e n) bound
    (fun _ ha j => (incident e pos ha j).1)]
  exact congrArg (_ - ·) (collect e E H zero id (above n) (fun _ hj => hj.le)
    (fun _ ha j => (incident e pos ha j).2))

/-- Summing the tangential electric differences along a closed axis gives zero. -/
theorem closed_axis (e : Ends) (closed : e ≠ .Open) {n : Nat} (pos : 0 < n)
    (E : Nat → ℝ) (zero : ∀ i, ¬Active e true n i → E i = 0) :
    ∑ j ∈ Finset.range n, (E (top e n j) - E j) = 0 := by
  have adj := summation_by_parts e pos E (fun _ => 1) zero
  simp only [mul_one] at adj
  rw [adj]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases ha : Active e true n i
  · cases e <;> cases i <;> simp [Active, sample, below, above] at * <;> simp_all
  · rw [zero i ha, zero_mul]

end Max.Field.Boundary
