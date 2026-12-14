import Max.Remeshing.RemeshingProjectionStorageComplete
import Max.Remeshing.RemeshingProjectionNestedControls

/-! # Controls for the completeness of storage certificates

All controls live in the plane `Plane`, with `axisLine` the projection onto the first axis and
`tiltLine` the projection onto the line through `(3, 4)`. `tiltLetter` sends `true` to `axisLine`
and `false` to `tiltLine`.

`tilt_supply_fails`: for the read `(8, -5)` and `c = 89`, the supply bound fails for the word
`[axisLine, tiltLine]` at the input `(-47, 20)`, by `tilt_violates` and `read_sq_le_of_supply`.
So no certificate for `tiltLetter`, this read and `c = 89` accepts `[true, false]` from its start
node with `(-47, 20)` reachable there (`tilt_no_certificate`), and no state storage of
`exists_state_storage_iff` exists for `X₀ = {(-47, 20)}` (`tilt_no_state_storage`).

`zero_bound`: with the same read and `c = 89`, the supply bound holds at `0` for every word, since
every supply vanishes at `0` (`zero_supply`). `zero_certificate` gives a certificate that accepts
every word from its start node, whose only reachable state is `0`. By `no_univ_certificate`, no
certificate accepting `[true, false]` has every state reachable at its start node.

`dead_value_step_fails`: `deadEdge` has one edge, from the accepting node `true` to `false`, and
no word is accepted from `false`. With the letter `axisLine`, the read `(0, 1)` and `c = 0`, the
supply bound holds on `{(0, 1)}`, but `value` on these edges breaks the step inequality of this
edge at `(0, 1)` for `lam = 1`. `rootEdge` has no edge into `some false`.
`dead_start_value_exceeds`: with no edges, no accepting node and `c = -1`, no word is accepted and
`value` at the start node and `(0, 1)` exceeds `c * 1 ^ 2`, so a certificate with this storage
and `(0, 1)` reachable at its start node would break `start_le`. `rootStorage` uses
`c * lam ^ 2` there.

`loopEdge` has a loop at `true` labelled `true` and an edge labelled `false` from `true` to the
accepting node `false`. With the read `(4, -3)` and `c = 0`, the supply bound holds at `(3, 4)` for
every word accepted from `true` (`reentrant_bound`). By `reentrant_no_certificate`, no certificate
on the nodes `Bool` accepts exactly these words and has `(3, 4)` reachable at its start node. In
the proof, the accepted words force a loop labelled `true` at its start node, which carries
`(3, 4)` to `(3, 0)`, where the word `[false]` breaks the supply bound for `lam = 1`.
`reentrant_certificate` gives such a certificate on `Option Bool`.

`read_bound_needs_nonneg`: for `c = -1`, one accepting node without edges, the letter `axisLine`
and the read `(0, 1)`, the read bound holds for every accepted word at every state, but no
certificate on `Option Unit` accepts exactly these words and has every state reachable at its
start node. So the hypothesis `0 ≤ c` of `read_bound_iff` cannot be dropped.
-/

namespace Max.RemeshingProjectionStorageCompleteControls

open RemeshingProjectionCycle RemeshingProjectionConeOrderControls RemeshingProjectionNested
open RemeshingProjectionNestedControls RemeshingProjectionStorageComplete
open scoped InnerProductSpace

set_option autoImplicit false

/-- `true` is `axisLine` and `false` is `tiltLine`. -/
noncomputable def tiltLetter : Bool → Projection Plane
  | true => axisLine
  | false => tiltLine

private theorem supply_cons (g : Plane) (lam : ℝ) (p : Projection Plane)
    (w : List (Projection Plane)) (x : Plane) :
    supply g lam (p :: w) x = ‖x - p x‖ ^ 2 - 2 * lam * ⟪g, x - p x⟫_ℝ + supply g lam w (p x) :=
  rfl

private theorem supply_single (g : Plane) (lam : ℝ) (p : Projection Plane) (x : Plane) :
    supply g lam [p] x = ‖x - p x‖ ^ 2 - 2 * lam * ⟪g, x - p x⟫_ℝ := by
  simp [supply]

section Tilt

/-- For the read `(8, -5)` and `c = 89`, the supply bound fails for `[axisLine, tiltLine]` at
`(-47, 20)`. -/
theorem tilt_supply_fails :
    ¬ ∀ lam : ℝ, -(89 * lam ^ 2) ≤ supply (vec 8 (-5)) lam [axisLine, tiltLine] (vec (-47) 20) := by
  intro h
  have r := read_sq_le_of_supply _ _ _ _ h
  have v := tilt_violates
  have e : ‖vec 8 (-5)‖ ^ 2 = 89 := by
    rw [vec_norm_sq]
    norm_num
  rw [e] at v
  linarith

/-- No certificate for `tiltLetter`, the read `(8, -5)` and `c = 89` accepts `[true, false]` from
its start node with `(-47, 20)` reachable there. -/
theorem tilt_no_certificate {N : Type*} (C : StorageCertificate N Bool tiltLetter (vec 8 (-5)) 89)
    (acc : Accepts C.edge C.accept C.start [true, false]) (hx : C.reach C.start (vec (-47) 20)) :
    False :=
  tilt_supply_fails fun lam => supply_lower C hx acc lam

/-- No state storage of `exists_state_storage_iff` exists for `tiltLetter`, the read `(8, -5)`,
`c = 89` and `X₀ = {(-47, 20)}`. -/
theorem tilt_no_state_storage :
    ¬ ∃ S : Plane → ℝ → ℝ,
      (∀ l x lam, Orbit tiltLetter {vec (-47) 20} x → S (tiltLetter l x) lam - S x lam ≤
        ‖x - tiltLetter l x‖ ^ 2 - 2 * lam * ⟪vec 8 (-5), x - tiltLetter l x⟫_ℝ) ∧
      (∀ x lam, x ∈ ({vec (-47) 20} : Set Plane) → S x lam ≤ 89 * lam ^ 2) ∧
      ∀ x lam, Orbit tiltLetter {vec (-47) 20} x → 0 ≤ S x lam := by
  rw [exists_state_storage_iff]
  exact fun h => tilt_supply_fails (h [true, false] _ (Set.mem_singleton _))

end Tilt

section Univ

/-- Every word has supply `0` at `0`. -/
theorem zero_supply (g : Plane) (lam : ℝ) (w : List (Projection Plane)) : supply g lam w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    have hp : p 0 = 0 := map_zero p.toLinearMap
    simp [supply_cons, hp, ih]

/-- For the read `(8, -5)` and `c = 89`, the supply bound holds on `{0}` for every word over
`tiltLetter`. -/
theorem zero_bound : ∀ w : List Bool, ∀ x ∈ ({0} : Set Plane), ∀ lam : ℝ,
    -(89 * lam ^ 2) ≤ supply (vec 8 (-5)) lam (w.map tiltLetter) x := by
  rintro w x rfl lam
  rw [zero_supply]
  nlinarith [sq_nonneg lam]

private theorem accepts_all (w : List Bool) :
    Accepts (fun (_ : Unit) (_ : Bool) (_ : Unit) => True) (fun _ => True) () w := by
  induction w with
  | nil => trivial
  | cons l w ih => exact ⟨(), trivial, ih⟩

/-- Some certificate for `tiltLetter`, the read `(8, -5)` and `c = 89` accepts every word from its
start node, whose reachable states are exactly `0`. -/
theorem zero_certificate :
    ∃ C : StorageCertificate (Option Unit) Bool tiltLetter (vec 8 (-5)) 89,
      (∀ w, Accepts C.edge C.accept C.start w) ∧ ∀ x, C.reach C.start x ↔ x = 0 := by
  obtain ⟨C, h1, h2, -⟩ := exists_storageCertificate
    (fun (_ : Unit) (_ : Bool) (_ : Unit) => True) () (fun _ => True) {0}
    fun w _ => zero_bound w
  exact ⟨C, fun w => (h1 w).mpr (accepts_all w), h2⟩

/-- No certificate for `tiltLetter`, the read `(8, -5)` and `c = 89` that accepts `[true, false]`
from its start node has every state reachable there. -/
theorem no_univ_certificate {N : Type*}
    (C : StorageCertificate N Bool tiltLetter (vec 8 (-5)) 89)
    (acc : Accepts C.edge C.accept C.start [true, false]) : ¬ ∀ x, C.reach C.start x :=
  fun h => tilt_no_certificate C acc (h _)

end Univ

section Dead

/-- One edge, from `true` to `false`. -/
def deadEdge (n : Bool) (_ : Unit) (n' : Bool) : Prop := n = true ∧ n' = false

/-- `true` accepts and `false` does not. -/
def deadAccept (n : Bool) : Prop := n = true

/-- No word is accepted from `false`. -/
theorem dead_accepts_false (w : List Unit) : ¬ Accepts deadEdge deadAccept false w := by
  cases w with
  | nil => exact Bool.false_ne_true
  | cons l w =>
    rintro ⟨n', ⟨h, -⟩, -⟩
    exact Bool.false_ne_true h

/-- Only the empty word is accepted from `true`. -/
theorem dead_accepts_true (w : List Unit) : Accepts deadEdge deadAccept true w ↔ w = [] := by
  cases w with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons l w =>
    refine ⟨?_, fun h => nomatch h⟩
    rintro ⟨n', ⟨-, rfl⟩, h⟩
    exact absurd h (dead_accepts_false w)

/-- With the letter `axisLine`, the read `(0, 1)` and `c = 0`, the supply bound holds on
`{(0, 1)}` for every word accepted from `true`; `deadEdge` has an edge from `true` to `false`,
from which no word is accepted; and along it, at `x = (0, 1)` and for `lam = 1`,
`‖x - axisLine x‖ ^ 2 - 2 * lam * ⟪(0, 1), x - axisLine x⟫_ℝ` is below `value` at `false` and
`axisLine x` minus `value` at `true` and `x`, so `value` breaks the step inequality there. -/
theorem dead_value_step_fails :
    (∀ w, Accepts deadEdge deadAccept true w → ∀ x ∈ ({vec 0 1} : Set Plane), ∀ lam : ℝ,
      -(0 * lam ^ 2) ≤ supply (vec 0 1) lam (w.map fun _ => axisLine) x) ∧
    deadEdge true () false ∧ ¬ Live deadEdge deadAccept false ∧
    ‖vec 0 1 - axisLine (vec 0 1)‖ ^ 2 - 2 * 1 * ⟪vec 0 1, vec 0 1 - axisLine (vec 0 1)⟫_ℝ <
      value (fun _ : Unit => axisLine) (vec 0 1) deadEdge deadAccept false
          (axisLine (vec 0 1)) 1 -
        value (fun _ : Unit => axisLine) (vec 0 1) deadEdge deadAccept true (vec 0 1) 1 := by
  have dead : ¬ Live deadEdge deadAccept false := fun ⟨w, hw⟩ => dead_accepts_false w hw
  refine ⟨?_, ⟨rfl, rfl⟩, dead, ?_⟩
  · intro w hw x _ lam
    rw [(dead_accepts_true w).mp hw]
    simp [supply]
  · have e0 : value (fun _ : Unit => axisLine) (vec 0 1) deadEdge deadAccept false
        (axisLine (vec 0 1)) 1 = 0 := by
      have : IsEmpty {w : List Unit // Accepts deadEdge deadAccept false w} :=
        ⟨fun w => dead_accepts_false w.1 w.2⟩
      exact Real.iSup_of_isEmpty _
    have e1 : value (fun _ : Unit => axisLine) (vec 0 1) deadEdge deadAccept true (vec 0 1) 1 ≤ 0 :=
      value_le ⟨[], rfl⟩ fun w hw => by
        rw [(dead_accepts_true w).mp hw]
        simp [supply]
    rw [e0, axisLine_vec, vec_sub, vec_norm_sq, vec_inner]
    norm_num
    linarith

/-- With no edges, no accepting node and `c = -1`, no word is accepted, and `value` at the start
node is above `c * 1 ^ 2`. -/
theorem dead_start_value_exceeds :
    (∀ w : List Unit,
      ¬ Accepts (fun (_ : Unit) (_ : Unit) (_ : Unit) => False) (fun _ => False) () w) ∧
    -1 * (1 : ℝ) ^ 2 < value (fun _ : Unit => axisLine) (vec 0 1)
      (fun (_ : Unit) (_ : Unit) (_ : Unit) => False) (fun _ => False) () (vec 0 1) 1 := by
  have none : ∀ w : List Unit,
      ¬ Accepts (fun (_ : Unit) (_ : Unit) (_ : Unit) => False) (fun _ => False) () w := by
    intro w
    cases w with
    | nil => exact id
    | cons l w =>
      rintro ⟨_, h, -⟩
      exact h
  refine ⟨none, ?_⟩
  have : IsEmpty {w : List Unit //
      Accepts (fun (_ : Unit) (_ : Unit) (_ : Unit) => False) (fun _ => False) () w} :=
    ⟨fun w => none w.1 w.2⟩
  have e : value (fun _ : Unit => axisLine) (vec 0 1)
      (fun (_ : Unit) (_ : Unit) (_ : Unit) => False) (fun _ => False) () (vec 0 1) 1 = 0 :=
    Real.iSup_of_isEmpty _
  rw [e]
  norm_num

end Dead

section Reentrant

/-- A loop at `true` labelled `true` and an edge from `true` to `false` labelled `false`. -/
def loopEdge (n l n' : Bool) : Prop :=
  n = true ∧ ((l = true ∧ n' = true) ∨ (l = false ∧ n' = false))

/-- `false` accepts and `true` does not. -/
def loopAccept (n : Bool) : Prop := n = false

/-- Only the empty word is accepted from `false`. -/
theorem loop_accepts_false (w : List Bool) : Accepts loopEdge loopAccept false w ↔ w = [] := by
  cases w with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons l w =>
    refine ⟨?_, fun h => nomatch h⟩
    rintro ⟨n', ⟨h, -⟩, -⟩
    exact absurd h Bool.false_ne_true

private theorem loop_supply (g : Plane) (lam : ℝ) (w : List Bool)
    (acc : Accepts loopEdge loopAccept true w) (z : Plane) (hz : axisLine z = z) :
    supply g lam (w.map tiltLetter) z = supply g lam [tiltLine] z := by
  induction w with
  | nil => exact absurd (show true = false from acc) (by decide)
  | cons l w ih =>
    obtain ⟨n', ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, h⟩ := acc
    · rw [List.map_cons, supply_cons, show tiltLetter true = axisLine from rfl, hz, sub_self,
        norm_zero, inner_zero_right, ih h]
      ring
    · rw [(loop_accepts_false w).mp h]
      rfl

/-- With the read `(4, -3)` and `c = 0`, the supply bound holds on `{(3, 4)}` for every word
accepted from `true`. -/
theorem reentrant_bound : ∀ w, Accepts loopEdge loopAccept true w →
    ∀ x ∈ ({vec 3 4} : Set Plane), ∀ lam : ℝ,
      -(0 * lam ^ 2) ≤ supply (vec 4 (-3)) lam (w.map tiltLetter) x := by
  rintro w acc x rfl lam
  cases w with
  | nil => exact absurd (show true = false from acc) (by decide)
  | cons l w =>
    obtain ⟨n', ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, h⟩ := acc
    · have fix : axisLine (vec 3 0) = vec 3 0 := by rw [axisLine_vec]
      rw [List.map_cons, supply_cons, show tiltLetter true = axisLine from rfl, axisLine_vec,
        loop_supply _ lam w h _ fix, supply_single, tiltLine_vec, vec_sub, vec_sub, vec_norm_sq,
        vec_norm_sq, vec_inner, vec_inner]
      linarith
    · rw [(loop_accepts_false w).mp h, List.map_cons, List.map_nil,
        show tiltLetter false = tiltLine from rfl, supply_single, tiltLine_vec, vec_sub,
        vec_norm_sq, vec_inner]
      norm_num

private theorem bool_eq_of_ne {a b s : Bool} (ha : a ≠ s) (hb : b ≠ s) : a = b := by
  revert ha hb
  cases a <;> cases b <;> cases s <;> decide

/-- No certificate on the nodes `Bool` for `tiltLetter`, the read `(4, -3)` and `c = 0` accepts
from its start node exactly the words that `loopEdge` accepts from `true` and has `(3, 4)`
reachable at its start node. -/
theorem reentrant_no_certificate (C : StorageCertificate Bool Bool tiltLetter (vec 4 (-3)) 0)
    (acc : ∀ w, Accepts C.edge C.accept C.start w ↔ Accepts loopEdge loopAccept true w)
    (hx : C.reach C.start (vec 3 4)) : False := by
  have notStart : ¬ C.accept C.start := fun h =>
    absurd (show true = false from (acc []).mp h) (by decide)
  obtain ⟨n₁, e1, a1⟩ := (acc [false]).mpr ⟨false, ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, rfl⟩
  have n₁ne : n₁ ≠ C.start := fun h => notStart (by rw [← h]; exact a1)
  obtain ⟨m, e2, m', e3, a3⟩ := (acc [true, false]).mpr
    ⟨true, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, false, ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, rfl⟩
  have loop : m = C.start := by
    by_contra hm
    have hm₁ : m = n₁ := bool_eq_of_ne hm n₁ne
    have hm' : m' = n₁ := bool_eq_of_ne (fun h => notStart (by rw [← h]; exact a3)) n₁ne
    rw [hm₁, hm'] at e3
    obtain ⟨n', ⟨-, ⟨h, -⟩ | ⟨-, rfl⟩⟩, n'', ⟨h', -⟩, -⟩ :=
      (acc [false, false]).mp ⟨n₁, e1, n₁, e3, a1⟩
    · exact Bool.false_ne_true h
    · exact Bool.false_ne_true h'
  rw [loop] at e2
  have hy := C.reach_edge _ _ _ _ e2 hx
  rw [show tiltLetter true = axisLine from rfl, axisLine_vec] at hy
  have h := supply_lower C hy (w := [false]) ⟨n₁, e1, a1⟩ 1
  rw [List.map_cons, List.map_nil, show tiltLetter false = tiltLine from rfl, supply_single,
    tiltLine_vec, vec_sub, vec_norm_sq, vec_inner] at h
  norm_num at h

/-- Some certificate on `Option Bool` for `tiltLetter`, the read `(4, -3)` and `c = 0` accepts
from its start node exactly the words that `loopEdge` accepts from `true`, and its start node has
exactly the reachable state `(3, 4)`. -/
theorem reentrant_certificate :
    ∃ C : StorageCertificate (Option Bool) Bool tiltLetter (vec 4 (-3)) 0,
      (∀ w, Accepts C.edge C.accept C.start w ↔ Accepts loopEdge loopAccept true w) ∧
        ∀ x, C.reach C.start x ↔ x = vec 3 4 := by
  obtain ⟨C, h1, h2, -⟩ :=
    exists_storageCertificate loopEdge true loopAccept {vec 3 4} reentrant_bound
  exact ⟨C, h1, h2⟩

end Reentrant

section Sign

/-- For `c = -1`, the one-node graph without edges whose node accepts, the letter `axisLine` and
the read `(0, 1)`: the read bound holds at every state for every accepted word, but no certificate
on `Option Unit` accepts exactly these words and has every state reachable at its start node. -/
theorem read_bound_needs_nonneg :
    (∀ w, Accepts (fun (_ : Unit) (_ : Unit) (_ : Unit) => False) (fun _ => True) () w →
      ∀ x ∈ (Set.univ : Set Plane),
        ⟪vec 0 1, wordMap (w.map fun _ => axisLine) x - x⟫_ℝ ^ 2 ≤
          -1 * (2 * loss (w.map fun _ => axisLine) x)) ∧
    ¬ ∃ C : StorageCertificate (Option Unit) Unit (fun _ => axisLine) (vec 0 1) (-1),
      (∀ w, Accepts C.edge C.accept C.start w ↔
        Accepts (fun (_ : Unit) (_ : Unit) (_ : Unit) => False) (fun _ => True) () w) ∧
      ∀ x ∈ (Set.univ : Set Plane), C.reach C.start x := by
  constructor
  · intro w hw x _
    cases w with
    | nil => simp [loss]
    | cons l w =>
      obtain ⟨_, h, -⟩ := hw
      exact h.elim
  · rintro ⟨C, hacc, hreach⟩
    have h := supply_lower C (hreach (vec 0 1) trivial) ((hacc []).mpr trivial) 1
    norm_num [supply] at h

end Sign

end Max.RemeshingProjectionStorageCompleteControls

/-- info: 'Max.RemeshingProjectionStorageCompleteControls.tilt_no_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionStorageCompleteControls.tilt_no_certificate

/-- info: 'Max.RemeshingProjectionStorageCompleteControls.tilt_no_state_storage' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionStorageCompleteControls.tilt_no_state_storage

/-- info: 'Max.RemeshingProjectionStorageCompleteControls.zero_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionStorageCompleteControls.zero_certificate

/-- info: 'Max.RemeshingProjectionStorageCompleteControls.no_univ_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionStorageCompleteControls.no_univ_certificate

/-- info: 'Max.RemeshingProjectionStorageCompleteControls.dead_value_step_fails' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionStorageCompleteControls.dead_value_step_fails

/-- info: 'Max.RemeshingProjectionStorageCompleteControls.dead_start_value_exceeds' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionStorageCompleteControls.dead_start_value_exceeds

/-- info: 'Max.RemeshingProjectionStorageCompleteControls.reentrant_no_certificate' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionStorageCompleteControls.reentrant_no_certificate

/-- info: 'Max.RemeshingProjectionStorageCompleteControls.reentrant_certificate' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionStorageCompleteControls.reentrant_certificate

/-- info: 'Max.RemeshingProjectionStorageCompleteControls.read_bound_needs_nonneg' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionStorageCompleteControls.read_bound_needs_nonneg
