import Navier.DragCapture.Ledger

/-! From held faces to the reported RK3 drag work, including the last rounding. -/

namespace Navier.DragCapture

open Aeneas Aeneas.Std Result WP
open Navier.ExactSumCapture
open Navier.ExactSumCapture.Worker (Ledger Work)
open Navier.SourceProofs.Word (exponent)
open Navier.RK3Capture Navier.RK3Capture.Weighted NavierRK3Capture.rk3
open Navier.ExactRoundCapture (Correct cost)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

abbrev Stages := Stage → List Visit

def rates (xs : Stages) (s : Stage) := ((xs s).map Visit.rate).sum

def items (xs : Stages) (path : Visit.Path) : List Work :=
  Stage.ORDER.val.flatMap fun s => (xs s).flatMap (·.items s path)

theorem total (xs : Stages) (path : Visit.Path) :
    ((items xs path).map Work.power).sum = numerator (rates xs) := by
  have stage (s : Stage) : (((xs s).flatMap (·.items s path)).map Work.power).sum =
      realValue (weight s) * rates xs s := by
    unfold rates
    induction xs s with
    | nil => simp
    | cons f fs ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, Visit.contribution, ih,
        List.map_cons, List.sum_cons, mul_add]
  simp only [items, schedule.1, List.flatMap_cons, List.flatMap_nil, List.map_append,
    List.sum_append, stage, List.map_nil, List.sum_nil, add_zero, weight, one_value,
    four_value, one_mul, numerator, add_assoc]

/-- Visit coverage is a permutation with multiplicities. Workers may use different
groupings, even when the two paths have different numbers of work terms. -/
structure Covers (xs : Stages) (p : Ledger) : Prop where
  count : p.items.length < 2^64
  visits : ∃ path, p.items.Perm (items xs path)

theorem Covers.power {xs : Stages} {p : Ledger} (h : Covers xs p) :
    p.power = numerator (rates xs) := by
  obtain ⟨path, perm⟩ := h.visits
  exact (perm.map Work.power).sum_eq.trans (total xs path)

theorem drag_work (xs : Stages) (p q : Ledger) (left : Covers xs p) (right : Covers xs q)
    (dt volume : U64) (ht : exponent dt < 2047) (hv : exponent volume < 2047) :
    Reports p.run q.run dt volume (rates xs) := by
  obtain ⟨acc, lhs, rhs, good, eq⟩ :=
    p.agree q left.count right.count (left.power.trans right.power.symm)
  exact reports (Report.same_scaled lhs rhs good (eq.trans left.power) dt volume 6#u32
    ht hv (by decide))

private theorem sum_nonpos {A : Type} (xs : List A) (f : A → ℝ)
    (each : ∀ x ∈ xs, f x ≤ 0) : (xs.map f).sum ≤ 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    exact add_nonpos (each x (by simp)) (ih fun y hy => each y (List.mem_cons_of_mem _ hy))

def AtRest (xs : Stages) : Prop := ∀ s, ∀ x ∈ xs s, ∀ h ∈ x.holds, h.v.value = 0

theorem AtRest.nonpositive {xs : Stages} (rest : AtRest xs)
    {dt volume : U64} (ht : 0 ≤ realValue dt) (hv : 0 ≤ realValue volume) :
    realValue volume * integrate (realValue dt) (rates xs) ≤ 0 := by
  have bound (s : Stage) : rates xs s ≤ 0 :=
    sum_nonpos (xs s) Visit.rate fun x hx =>
      sum_nonpos x.holds (Hold.power x.u) fun h hh => h.passive x.u (rest s x hx h hh)
  exact mul_nonpos_of_nonneg_of_nonpos hv
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht
      (add_nonpos (add_nonpos (bound .First) (bound .Second))
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (bound .Third)))) (by norm_num))

theorem rounded_nonpositive {x : ℝ} {neg : Bool} {word : U64} (sign : x ≤ 0)
    (correct : Correct x neg word) (finite : exponent word < 2047) : realValue word ≤ 0 := by
  have h := (le_abs_self _).trans ((correct.cost_bound finite).trans (min_le_left _ _))
  rw [abs_of_nonpos sign] at h
  linarith

/-- No energy gain from a stationary body, including tiny negative work rounded to zero. -/
theorem passive_report {xs : Stages} (rest : AtRest xs) {p q : Ledger}
    {dt volume : U64} (ht : 0 ≤ realValue dt) (hv : 0 ≤ realValue volume)
    (report : Reports p.run q.run dt volume (rates xs)) :
    ∃ word, (exponent word < 2047 → realValue word ≤ 0) ∧
      ∀ scratch, converted p.run dt volume scratch = ok word ∧
        converted q.run dt volume scratch = ok word := by
  obtain ⟨word, correct, calls⟩ := report
  exact ⟨word, rounded_nonpositive (rest.nonpositive ht hv) correct, calls⟩

end
/-- info: 'Navier.DragCapture.drag_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms drag_work

/-- info: 'Navier.DragCapture.passive_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms passive_report

end Navier.DragCapture
