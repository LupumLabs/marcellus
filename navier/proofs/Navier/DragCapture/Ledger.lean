import Navier.DragCapture.Diagnostics
import Navier.RK3Capture.GroupSamples
import Navier.ExactRoundCapture.Binary

/-! The two paths to EnergyLedger.drag_work share the captured pair of products.
One scales a sum at each moving face, the other scales each held face separately. -/

namespace Navier.DragCapture

open Aeneas Aeneas.Std Result WP NavierDragCapture kernel
open Navier.ExactSumCapture
open Navier.ExactSumCapture.Worker (Work Ledger Entry negated)
open Navier.SourceProofs.Word (exponent)
open Navier.RK3Capture Navier.RK3Capture.Weighted NavierRK3Capture.rk3
open Navier.ExactRoundCapture (Correct cost)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section
open scoped Classical

structure Hold where
  k : Sample
  v : Sample
  positive : 0 < k.value

def Hold.words (h : Hold) := (h.k.bits, h.v.bits)

def Hold.power (u : Sample) (h : Hold) := h.k.value * (h.v.value - u.value) * u.value

theorem Hold.passive (u : Sample) (h : Hold) (rest : h.v.value = 0) : h.power u ≤ 0 := by
  rw [power, rest, zero_sub, mul_neg, neg_mul, mul_assoc, ← sq]
  exact neg_nonpos.mpr (mul_nonneg h.positive.le (sq_nonneg _))

/-- The diagnostic and the stage ledger use opposite signs for body reaction and fluid push. -/
theorem Block.held_power (b : Block) (f : Face) (mem : f ∈ b.held.val) :
    ∃ u : Sample, ∃ h : Hold, u.bits = speed b.field f ∧ h.words = (f.rate, f.velocity) ∧
      h.power u = b.fluid f := by
  obtain ⟨k, v, u, pos⟩ := b.valid f mem
  refine ⟨⟨_, u⟩, ⟨⟨_, k⟩, ⟨_, v⟩, pos⟩, rfl, rfl, ?_⟩
  simp only [Hold.power, Sample.value, fluid, reaction]
  ring

def insert : core.ops.function.FnMut (List Entry) (U64 × U64) Unit :=
  ⟨⟨fun _ _ => ok ()⟩, fun xs (a, b) => ok ((), xs ++ [.pair a b .Full])⟩

def collect (u : Sample) : List Hold → List Entry → Result (List Entry)
  | [], seed => ok seed
  | h :: hs, seed => do
    let next ← difference_products cp neg insert h.k.bits h.v.bits u.bits seed
    collect u hs next

theorem collected (u : Sample) (hs : List Hold) :
    ∃ entries, (∀ seed, collect u hs seed = ok (seed ++ entries)) ∧
      Worker.Face.drag u.bits (hs.map Hold.words) = .entries entries := by
  induction hs with
  | nil => exact ⟨[], by simp [collect], rfl⟩
  | cons h hs ih =>
    obtain ⟨es, run, eq⟩ := ih
    refine ⟨.pair h.k.bits h.v.bits .Full :: .pair h.k.bits (negated u.bits) .Full :: es,
      ?_, ?_⟩
    · intro seed
      simp [collect, difference_products, insert, neg, run, List.append_assoc]
    · simp only [Worker.Face.drag, List.map_cons, List.flatMap_cons,
        Worker.Face.entries.injEq, Hold.words] at eq ⊢
      rw [eq]
      rfl

structure Visit where
  u : Sample
  holds : List Hold
  fits : holds.length < 2^63

namespace Visit

variable (x : Visit) (s : Stage)

def rate := (x.holds.map (Hold.power x.u)).sum

def merged : Work :=
  let ready := Worker.Face.drag_ready x.u.finite (x.holds.map Hold.words) (by
    intro p hp
    obtain ⟨h, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨h.k.finite, h.v.finite⟩)
  ⟨_, weight s, x.u.bits, by
    rw [ready.2, List.length_map]
    have := x.fits
    omega, ready.1, (weight_spec s).1, x.u.finite⟩

theorem merged_power : (x.merged s).power = realValue (weight s) * x.rate := by
  simp only [merged, Work.power, Worker.Face.drag_eq, rate, List.map_map, Hold.words,
    Function.comp_def, Navier.StaggeredCapture.difference]
  induction x.holds with
  | nil => simp
  | cons h hs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [mul_add, add_mul, ih, mul_add, mul_assoc]
    rfl

def individual (h : Hold) : List Work :=
  if x.u.value = 0 ∨ h.v.value = x.u.value then [] else
    [merged ⟨x.u, [h], by change 1 < 2^63; decide⟩ s]

theorem individual_power (h : Hold) :
    ((x.individual s h).map Work.power).sum = realValue (weight s) * h.power x.u := by
  unfold individual
  split
  · rename_i zero
    rcases zero with a | a <;> simp [Hold.power, a]
  · simp [merged_power, rate]

inductive Path | spatial | sparse

def items (path : Path) : List Work :=
  match path with
  | .spatial => [x.merged s]
  | .sparse => x.holds.flatMap (x.individual s)

theorem contribution (path : Path) :
    ((x.items s path).map Work.power).sum = realValue (weight s) * x.rate := by
  cases path with
  | spatial => simp [items, merged_power]
  | sparse =>
    simp only [items, rate]
    induction x.holds with
    | nil => simp
    | cons h hs ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, individual_power, ih,
        List.map_cons, List.sum_cons, mul_add]

end Visit
end
end Navier.DragCapture
