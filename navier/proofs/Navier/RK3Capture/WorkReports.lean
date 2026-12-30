import Navier.RK3Capture.WeightWords
import Navier.StaggeredCapture.Spatial

/-! Serial and pooled work through the last division by six. Resolve the exact force and the rounded applied acceleration separately. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactSumCapture.Report (same_scaled)

namespace Weighted

variable {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C}
variable (w : Walls m) (u f : Stage → A → C → ℝ)

/-- List the required visits using the captured order. The schedule
may interleave them or move them between workers. -/
def visits : List ℝ :=
  Stage.ORDER.val.flatMap fun s => Spatial.rows w (realValue (weight s)) (u s) (f s)

theorem work_sum (closed : ∀ s, w.Closed (u s)) :
    (visits w u f).sum = numerator (fun s => work (u s) (f s)) := by
  simp only [visits, schedule.1, List.flatMap_cons, List.flatMap_nil, List.sum_append,
    List.sum_nil, add_zero, Spatial.rows_sum w _ _ _ (closed _), weight, one_value,
    four_value, one_mul, numerator, add_assoc]

variable (closed : ∀ s, w.Closed (u s)) (dt volume : U64)
variable (ht : exponent dt < 2047) (hv : exponent volume < 2047)
include closed ht hv

/-- Individual force, buoyancy or drag work. No per-worker hypotheses are
needed beyond the face inputs, total visit count and traversal. -/
theorem individual (p q : Worker.Ledger) (count : p.items.length < 2^64)
    (left : (p.items.map Worker.Work.power).Perm (visits w u f))
    (right : (q.items.map Worker.Work.power).Perm (visits w u f)) :
    Reports p.run q.run dt volume (fun s => work (u s) (f s)) := by
  have hq : q.items.length < 2^64 := by
    have len := (left.trans right.symm).length_eq
    simp only [List.length_map] at len
    omega
  have power : p.power = q.power := (left.trans right.symm).sum_eq
  obtain ⟨acc, lhs, rhs, good, exactEq⟩ := p.agree q count hq power
  rw [Worker.Ledger.power, left.sum_eq, work_sum w u f closed] at exactEq
  exact reports (same_scaled lhs rhs good exactEq dt volume _ ht hv (by decide))

/-- Applied acceleration uses an exact triple product with the rounded
face word. The sign and distance are relative to those actual samples. -/
theorem driven (p q : Plan) (xs ys : List ℝ)
    (hp : Spatial.Applied p xs) (hq : Spatial.Applied q ys)
    (count : xs.length < 2^64) (left : xs.Perm (visits w u f)) (right : ys.Perm (visits w u f)) :
    Reports p.run q.run dt volume (fun s => work (u s) (f s)) := by
  obtain ⟨a, sa, la, va⟩ := hp.terms
  obtain ⟨b, sb, lb, vb⟩ := hq.terms
  have large : xs.length < 2^192 := count.trans (by decide)
  have roomA := p.capacity a sa (by rwa [la])
  have roomB := q.capacity b sb (by rwa [lb, ← (left.trans right.symm).length_eq])
  have same := p.same_real q a b roomA roomB
    (va.trans ((left.trans right.symm).sum_eq.trans vb.symm))
  obtain ⟨win, data, lhs, good, storedEq⟩ := p.exact_sum a roomA
  have actual : Worker.amount (win, data) / 2^4352 = numerator (fun s => work (u s) (f s)) := by
    change (stored data win : ℝ) / 2^4352 = _
    rw [storedEq, p.denotes a, va, left.sum_eq, work_sum w u f closed]
  exact reports (same_scaled lhs (same.symm.trans lhs) good actual dt volume _ ht hv (by decide))

end Weighted

/-- info: 'Navier.RK3Capture.Weighted.work_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.work_sum

/-- info: 'Navier.RK3Capture.Weighted.individual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.individual

/-- info: 'Navier.RK3Capture.Weighted.driven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.driven

end
end Navier.RK3Capture
