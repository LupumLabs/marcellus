import Max.Generated.FieldPortSource
import Max.Field.Backward
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! One passive winding. All scalar identities here are over the reals. -/

namespace Max.Field.Port

open Aeneas Aeneas.Std Result
open MaxFieldPortSource.field.step.port
open Energy

set_option autoImplicit false
noncomputable section

private def copyReal : core.marker.Copy ℝ := ⟨{ clone := ok }⟩
private def fromByte : core.convert.From ℝ U8 := ⟨fun n => ok n.val⟩
private def plus : MaxFieldPortSource.core.ops.arith.Add ℝ ℝ ℝ := ⟨fun a b => ok (a + b)⟩
private def minus : MaxFieldPortSource.core.ops.arith.Sub ℝ ℝ ℝ := ⟨fun a b => ok (a - b)⟩
private def times : MaxFieldPortSource.core.ops.arith.Mul ℝ ℝ ℝ := ⟨fun a b => ok (a * b)⟩
private def ratio : MaxFieldPortSource.core.ops.arith.Div ℝ ℝ ℝ := ⟨fun a b => ok (a / b)⟩

def pickup := response copyReal times ratio
def connect := solve copyReal plus times ratio
def settle := absorb copyReal fromByte plus minus
def stored := rl.magnetic copyReal fromByte ratio times
def series := rl.coupled copyReal plus minus times ratio
def combine := rl.combine fromByte plus

theorem stored_exact (l i : ℝ) : stored l i = ok (l / 2 * i ^ 2) := by
  simp [stored, rl.magnetic, fromByte, ratio, times, sq, mul_assoc]

theorem series_exact (emf feedback loss l old : ℝ) :
    let a := emf + 2 * l * old
    let d := loss + feedback + 2 * l
    let i := a / d
    series emf feedback loss l old = ok (a, d, i, 2 * i - old, loss * i ^ 2) := by
  simp [series, rl.coupled, solve, plus, minus, times, ratio, two_mul, sq, add_assoc, mul_assoc]

theorem combine_exact (before after heat old new lost : ℝ) :
    combine before after heat old new lost = ok (before + old, after + new, heat + lost, 0) := by
  simp [combine, rl.combine, fromByte, plus]

/-- A preview at zero current and the signed density per ampere, including
any opening share. A zero weight represents an edge outside the winding. -/
structure Tap where
  free : Step
  realized : free.Realized
  off : free.current = 0
  weight : ℝ

namespace Tap

/-- Every admissible undriven edge yields a preview by the extracted update. -/
theorem preview (x : Edge) (hx : x.Admissible) (off : x.current = 0) (weight : ℝ) :
    ∃ t : Tap, t.free.toEdge = x ∧ t.weight = weight := by
  obtain ⟨new, twice, run, _⟩ := x.update hx
  exact ⟨⟨⟨x, new, twice⟩, ⟨hx, run⟩, off, weight⟩, rfl, rfl⟩

theorem free_twice (t : Tap) : t.free.twice =
    (t.free.store * t.free.old + t.free.curl) / t.free.load := by
  obtain ⟨h, e⟩ := Step.equation t.realized
  rw [t.off, sub_zero] at e
  rw [eq_div_iff (t.free.load_pos t.realized.1).ne', h]
  rw [h] at e
  unfold Edge.load
  linarith

def driven (t : Tap) (i : ℝ) : Step :=
  { t.free with
    current := i * t.weight
    new := t.free.new - i * t.weight / t.free.load
    twice := t.free.twice - i * t.weight / t.free.load }

/-- The predicted change holds for the captured loaded edge update. -/
theorem driven_realized (t : Tap) (i : ℝ) : (t.driven i).Realized := by
  have h := t.realized.2
  rw [t.off, sub_zero] at h
  have hx : ∀ change, advance t.free.store t.free.load t.free.old change =
      ok ((t.free.store / t.free.load - ((1#u8 : U8).val : ℝ)) * t.free.old + change / t.free.load,
        t.free.store / t.free.load * t.free.old + change / t.free.load) := fun _ => rfl
  rw [hx] at h
  obtain ⟨hn, ht⟩ := Prod.mk.inj (ok.inj h)
  refine ⟨t.realized.1, ?_⟩
  change advance t.free.store t.free.load t.free.old (t.free.curl - i * t.weight) = _
  rw [hx]
  simp only [driven, ← hn, ← ht, ok.injEq, Prod.mk.injEq]
  constructor <;> ring

/-- `s` is the energy scale dt times cell volume over four. -/
def emf (t : Tap) (s : ℝ) := 2 * s * t.weight * t.free.twice

def feedback (t : Tap) (s : ℝ) := 2 * s * t.weight * (t.weight / t.free.load)

theorem feedback_nonneg (t : Tap) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ t.feedback s := by
  have hl := t.free.load_pos t.realized.1
  rw [feedback, show 2 * s * t.weight * (t.weight / t.free.load) =
    2 * s * t.weight ^ 2 / t.free.load by ring]
  positivity

theorem coefficients (t : Tap) (s : ℝ) :
    pickup (2*s) t.weight t.free.twice 1 t.free.load = ok (t.emf s, t.feedback s) := by
  simp [pickup, response, times, ratio, emf, feedback]

/-- With no conductance or sheets the insulator path folds the reciprocal
load into its drive. Both the update and the pickup are unchanged. -/
theorem insulator (t : Tap) (s i dt ε : ℝ) (hd : 0 < dt) (he : 0 < ε)
    (store : t.free.store = 2 * ε / dt) (loss : t.free.loss = 0) (sheet : t.free.sheet = 0) :
    Energy.insulator t.free.old (dt / ε * t.free.curl - dt / ε * (i * t.weight)) =
      ok ((t.driven i).new, (t.driven i).twice) ∧
    pickup (2*s) t.weight t.free.twice (dt / ε) 1 = ok (t.emf s, t.feedback s) := by
  have h := t.driven_realized i
  have u := (t.driven i).uniform_update h.1 loss sheet
  rw [h.2] at u
  constructor
  · rw [← u]
    congr 1
    change _ = 2 * (t.free.curl - i * t.weight) / t.free.store
    rw [store]
    field_simp
  · simp [pickup, response, times, ratio, emf, feedback, Edge.load, store, loss, sheet]
    field_simp
    simp

end Tap

variable {E : Type}

/-- Fold the extracted coefficients in the order of the stored winding.
Edges omitted from this order must have zero weight. -/
def accumulate (w : E → Tap) (s : ℝ) (acc : ℝ × ℝ) (k : E) : Result (ℝ × ℝ) := do
  let t := w k
  let c ← pickup (2*s) t.weight t.free.twice 1 t.free.load
  ok (acc.1 + c.1, acc.2 + c.2)

def plan (w : E → Tap) (order : List E) (s loss : ℝ) : Result (ℝ × ℝ × ℝ) := do
  let c ← order.foldlM (accumulate w s) (0, 0)
  connect c.1 c.2 loss

private theorem fold [DecidableEq E] (w : E → Tap) (s : ℝ) (order : List E)
    (hn : order.Nodup) (a b : ℝ) :
    order.foldlM (accumulate w s) (a, b) =
      ok (a + ∑ k ∈ order.toFinset, (w k).emf s, b + ∑ k ∈ order.toFinset, (w k).feedback s) := by
  induction order generalizing a b with
  | nil =>
    simp
    rfl
  | cons k ks ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp hn
    simp [accumulate, Tap.coefficients, ih rest, fresh, add_assoc]

variable [Fintype E]

def source (w : E → Tap) (s : ℝ) := ∑ k, (w k).emf s
def impedance (w : E → Tap) (s : ℝ) := ∑ k, (w k).feedback s

theorem denominator (w : E → Tap) {s loss : ℝ} (hs : 0 ≤ s) (hl : 0 < loss) :
    0 < loss + impedance w s :=
  add_pos_of_pos_of_nonneg hl (Finset.sum_nonneg fun k _ => (w k).feedback_nonneg hs)

theorem coefficients (w : E → Tap) (order : List E) (hn : order.Nodup)
    (support : ∀ k, (w k).weight ≠ 0 → k ∈ order) (s : ℝ) :
    order.foldlM (accumulate w s) (0, 0) = ok (source w s, impedance w s) := by
  classical
  have extend (f : Tap → ℝ) (zero : ∀ t, t.weight = 0 → f t = 0) :
      ∑ k ∈ order.toFinset, f (w k) = ∑ k, f (w k) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ absent => zero _ ?_
    by_contra nz
    exact absent (List.mem_toFinset.mpr (support k nz))
  have a := extend (·.emf s) (by intro t h; simp [Tap.emf, h])
  have b := extend (·.feedback s) (by intro t h; simp [Tap.feedback, h])
  simp only [fold w s order hn, a, b, zero_add, source, impedance]

theorem plan_exact (w : E → Tap) (order : List E) (hn : order.Nodup)
    (support : ∀ k, (w k).weight ≠ 0 → k ∈ order) (s loss : ℝ) :
    let d := loss + impedance w s
    let i := source w s / d
    plan w order s loss = ok (d, i, loss * i * i) := by
  simp only [plan, coefficients w order hn support, bind_tc_ok, connect, solve, plus, times, ratio]

/-- Terminal voltage integrated over one step. The driven field includes
the effect of the unknown current, including at openings. -/
def terminal (w : E → Tap) (s i : ℝ) :=
  ∑ k, 2 * s * (w k).weight * ((w k).driven i).twice

def work (w : E → Tap) (s i : ℝ) := ∑ k, ((w k).driven i).input s

theorem terminal_law (w : E → Tap) (s i : ℝ) :
    terminal w s i = source w s - i * impedance w s := by
  unfold terminal source impedance
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    simp only [Tap.driven, Tap.emf, Tap.feedback]
    ring

theorem reciprocal (w : E → Tap) (s i : ℝ) :
    (∀ k, supplied (2*s) (i * (w k).weight) ((w k).driven i).twice =
      ok (((w k).driven i).input s)) ∧ work w s i = -i * terminal w s i := by
  refine ⟨fun k => (Step.account ((w k).driven_realized i) s).2.2.2.2, ?_⟩
  unfold work terminal
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    simp only [Step.input, Tap.driven]
    ring

def current (w : E → Tap) (s loss : ℝ) := source w s / (loss + impedance w s)

theorem unique (w : E → Tap) {s loss : ℝ} (hs : 0 ≤ s) (hl : 0 < loss) (i : ℝ) :
    terminal w s i = loss * i ↔ i = current w s loss := by
  rw [terminal_law, current, eq_div_iff (denominator w hs hl).ne']
  constructor <;> intro h <;> linarith

/-- A direct reading of the two endpoints, before time scaling. -/
def voltage (w : E → Tap) (volume i : ℝ) :=
  (∑ k, ((w k).weight * (w k).free.old + (w k).weight * ((w k).driven i).new)) / 2 * volume

theorem integrated (w : E → Tap) (dt volume i : ℝ) :
    terminal w (dt * volume / 4) i = dt * voltage w volume i := by
  simp only [voltage, terminal, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(Step.equation ((w k).driven_realized i)).1]
  change _ * ((w k).free.old + ((w k).driven i).new) = _
  ring

theorem ohm (w : E → Tap) {dt volume r : ℝ} (hd : 0 < dt) (hv : 0 < volume) (hr : 0 < r)
    (i : ℝ) : voltage w volume i = r * i ↔ i = current w (dt * volume / 4) (dt * r) := by
  rw [← unique w (by positivity) (mul_pos hd hr), integrated, mul_assoc]
  exact (mul_right_inj' hd.ne').symm

/-- For a density obtained from the signed effective turns per transverse
area, the line integral and the volume-weighted pickup agree. -/
theorem geometric (w : E → Tap) (length area turns : E → ℝ) (volume i : ℝ)
    (positive : ∀ k, 0 < area k)
    (cell : ∀ k, volume = area k * length k)
    (density : ∀ k, (w k).weight = turns k / area k) :
    voltage w volume i =
      ∑ k, turns k * length k * ((w k).free.old + ((w k).driven i).new) / 2 := by
  simp only [voltage, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cell k, density]
  have ha := (positive k).ne'
  field_simp

/-- Reconstruct the transferred energy from the change in the proposed
field relative to the same update at zero winding current. -/
theorem withdrawal (w : E → Tap) (s i : ℝ) :
    2 * s * (∑ k, ((w k).free.new - ((w k).driven i).new) * (w k).free.load *
        ((w k).free.old + ((w k).driven i).new)) = -work w s i := by
  unfold work
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Step.input, (Step.equation ((w k).driven_realized i)).1]
  have hl := ((w k).free.load_pos (w k).realized.1).ne'
  simp only [Tap.driven]
  field_simp
  ring

def reverse (w : E → Tap) (k : E) : Tap := { w k with weight := -(w k).weight }

/-- Reversing the winding changes the sign of the reading. The deposited
density, driven field and terminal heat are invariant. -/
theorem reversal (w : E → Tap) (s loss : ℝ) :
    let i := current w s loss
    let j := current (reverse w) s loss
    j = -i ∧ (∀ k, (reverse w k).driven j = (w k).driven i) ∧ loss * j^2 = loss * i^2 := by
  have a : source (reverse w) s = -source w s := by
    simp [source, Tap.emf, reverse, Finset.sum_neg_distrib]
  have b : impedance (reverse w) s = impedance w s := by
    simp [impedance, Tap.feedback, reverse, neg_div]
  have sign : current (reverse w) s loss = -current w s loss := by
    rw [current, a, b, neg_div, current]
  exact ⟨sign, fun k => by simp [Tap.driven, reverse, sign], by rw [sign, neg_sq]⟩

theorem disconnected (w : E → Tap) (off : ∀ k, (w k).weight = 0) (s loss : ℝ) :
    plan w [] s loss = ok (loss, 0, 0) ∧
    ∀ k, (w k).driven 0 = (w k).free := by
  constructor
  · rw [plan_exact w [] (by simp) (by intro k h; exact (h (off k)).elim)]
    simp [source, impedance, Tap.emf, Tap.feedback, off]
  · intro k
    simp only [Tap.driven, zero_mul, zero_div, sub_zero]
    rw [← (w k).off]

theorem settle_exact (conductor input : ℝ) :
    settle conductor input = ok (conductor + (0 - input), 0, 0 - input) := by
  simp [settle, absorb, fromByte, plus, minus]

/-- The scalar solve has a strictly positive denominator even for an
empty winding. The received heat is exactly the opposite of the field
work. It appears once in total heat and contributes no external work. -/
theorem passive (w : E → Tap) (order : List E) (hn : order.Nodup)
    (support : ∀ k, (w k).weight ≠ 0 → k ∈ order)
    {dt volume r : ℝ} (hd : 0 < dt) (hv : 0 < volume) (hr : 0 < r) (conductor : ℝ) :
    let s := dt * volume / 4
    let d := dt * r + impedance w s
    let i := current w s (dt * r)
    let heat := dt * r * i^2
    plan w order s (dt * r) = ok (d, i, heat) ∧ 0 < d ∧
    (∀ j, terminal w s j = dt * r * j ↔ j = i) ∧ 0 ≤ heat ∧
    work w s i = -heat ∧ settle conductor (work w s i) = ok (conductor + heat, 0, heat) := by
  intro s d i heat
  have hs : 0 ≤ s := by unfold s; positivity
  have hl := mul_pos hd hr
  have law := unique w hs hl
  have hwork : work w s i = -heat := by
    rw [(reciprocal w s i).2, (law i).mpr rfl]
    unfold heat
    ring
  refine ⟨?_, denominator w hs hl, law, ?_, hwork, ?_⟩
  · rw [plan_exact w order hn support]
    change ok (d, i, dt * r * i * i) = _
    rw [mul_assoc (dt * r), ← sq]
  · exact mul_nonneg hl.le (sq_nonneg i)
  · simp [hwork, settle_exact]

variable {F L : Type} [Fintype F] [Fintype L]

def coupled (s : ℝ) (e : E → Step) (f : F → Face) : Result ℝ := do
  let paid ← settle (∑ k, (e k).heat s) (∑ k, (e k).input s)
  unexplained ((∑ k, (e k).before s) + ∑ j, (f j).before)
    ((∑ k, (e k).after s) + ∑ j, (f j).after)
    paid.1 (∑ k, (e k).outflow s) paid.2.1

theorem same_residual (s : ℝ) (e : E → Step) (f : F → Face) :
    coupled s e f = Energy.total s e f := by
  simp only [coupled, settle_exact, bind_tc_ok, Energy.total, ledger, ok.injEq]
  ring

open Stencil Backward

/-- The grid and terminal share one ledger under the same geometry and
incidence hypotheses as the two staggered field sweeps. -/
theorem poynting (w : E → Tap) (order : List E) (hn : order.Nodup)
    (support : ∀ k, (w k).weight ≠ 0 → k ∈ order)
    {dt volume r : ℝ} (hd : 0 < dt) (hv : 0 < volume) (hr : 0 < r)
    (lines : L → Line E F) (blocks : ∀ k, Layout (lines k))
    (f : F → Face) (reluctivity : F → ℝ)
    (fit : ∀ k, (lines k).Matches volume f reluctivity)
    (a c : L → F → ℝ) (b : L → E → ℝ) :
    let s := dt * volume / 4
    let i := current w s (dt * r)
    let e := fun k => (w k).driven i
    let heat := dt * r * i^2
    (∀ k, Induced (blocks k) dt (fun j => (e j).old) (a k)) →
    (∀ k, Induced (blocks k) dt (fun j => (e j).new) (c k)) →
    (∀ k, Driven (blocks k) (fun j => reluctivity j * (f j).middle) (b k)) →
    (∀ k, (e k).curl = ∑ l, b l k) →
    (∀ j, (f j).middle - (f j).previous = -∑ l, a l j) →
    (∀ j, (f j).next - (f j).middle = -∑ l, c l j) →
    plan w order s (dt * r) = ok (dt * r + impedance w s, i, heat) ∧
    voltage w volume i = r * i ∧
    settle (∑ k, (e k).heat s) (∑ k, (e k).input s) =
      ok ((∑ k, (e k).heat s) + heat, 0, heat) ∧
    coupled s e f = ok 0 := by
  intro s i e heat before after drive ampere old new
  obtain ⟨run, _, _, _, _, paid⟩ := passive w order hn support hd hv hr (∑ k, (e k).heat s)
  refine ⟨run, (ohm w hd hv hr i).mpr rfl, paid, ?_⟩
  rw [same_residual]
  exact Backward.poynting lines blocks dt volume e f reluctivity fit
    (fun k => (w k).driven_realized i) a c b before after drive ampere old new

end
end Max.Field.Port

/-- info: 'Max.Field.Port.Tap.insulator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Port.Tap.insulator

/-- info: 'Max.Field.Port.reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Port.reciprocal

/-- info: 'Max.Field.Port.ohm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Port.ohm

/-- info: 'Max.Field.Port.geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Port.geometric

/-- info: 'Max.Field.Port.withdrawal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Port.withdrawal

/-- info: 'Max.Field.Port.reversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Port.reversal

/-- info: 'Max.Field.Port.disconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Port.disconnected

/-- info: 'Max.Field.Port.passive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Port.passive

/-- info: 'Max.Field.Port.poynting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Port.poynting
