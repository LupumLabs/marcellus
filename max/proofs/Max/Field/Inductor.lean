import Max.Field.Port

/-! One additional lumped inductance, in series with the field winding. -/

namespace Max.Field.Inductor

open Aeneas Aeneas.Std Result
open Energy Port

set_option autoImplicit false
noncomputable section

variable {E : Type} [Fintype E]

/-- The actual sparse response fold followed by the extracted series solve.
`loss` is resistance times the time step, `l` is the extra inductance. -/
def solve (w : E → Tap) (order : List E) (s loss l old : ℝ) :
    Result (ℝ × ℝ × ℝ × ℝ × ℝ) := do
  let c ← order.foldlM (accumulate w s) (0, 0)
  series c.1 c.2 loss l old

def midpoint (w : E → Tap) (s loss l old : ℝ) :=
  (source w s + 2 * l * old) / (loss + impedance w s + 2 * l)

def endpoint (w : E → Tap) (s loss l old : ℝ) :=
  2 * midpoint w s loss l old - old

theorem run (w : E → Tap) (order : List E) (hn : order.Nodup)
    (support : ∀ k, (w k).weight ≠ 0 → k ∈ order) (s loss l old : ℝ) :
    let i := midpoint w s loss l old
    solve w order s loss l old = ok (source w s + 2*l*old, loss + impedance w s + 2*l,
      i, endpoint w s loss l old, loss * i^2) := by
  simp only [solve, coefficients w order hn support, bind_tc_ok, series_exact, midpoint, endpoint]

theorem positive (w : E → Tap) {s loss l : ℝ} (hs : 0 ≤ s) (hr : 0 < loss) (hl : 0 < l) :
    0 < loss + impedance w s + 2 * l :=
  add_pos (denominator w hs hr) (by positivity)

/-- The midpoint constraint and integrated voltage law have exactly one
solution, even for a disconnected coil or zero midpoint current. -/
theorem unique (w : E → Tap) {s loss l : ℝ} (hs : 0 ≤ s) (hr : 0 < loss) (hl : 0 < l)
    (old i new : ℝ) :
    (i = (old + new) / 2 ∧ terminal w s i = loss * i + l * (new - old)) ↔
    (i = midpoint w s loss l old ∧ new = endpoint w s loss l old) := by
  rw [terminal_law, endpoint]
  have h : i = midpoint w s loss l old ↔
      i * (loss + impedance w s + 2*l) = source w s + 2*l*old :=
    eq_div_iff (positive w hs hr hl).ne'
  constructor
  · rintro ⟨avg, law⟩
    have e : new = 2*i - old := by linarith
    rw [e] at law
    have hi := h.mpr (by linarith)
    exact ⟨hi, by rw [← hi, e]⟩
  · rintro ⟨hi, hn⟩
    rw [← hi] at hn
    rw [hn]
    have := h.mp hi
    constructor <;> linarith

theorem voltage_law (w : E → Tap) {dt volume r l : ℝ}
    (hd : 0 < dt) (hv : 0 < volume) (hr : 0 < r) (hl : 0 < l) (old : ℝ) :
    let s := dt * volume / 4
    let i := midpoint w s (dt*r) l old
    let new := endpoint w s (dt*r) l old
    voltage w volume i = r * i + l * (new - old) / dt := by
  intro s i new
  have hs : 0 ≤ s := by unfold s; positivity
  have law := ((unique w hs (mul_pos hd hr) hl old i new).mpr ⟨rfl, rfl⟩).2
  rw [show s = dt * volume / 4 from rfl, integrated] at law
  apply (mul_right_inj' hd.ne').mp
  rw [law, mul_add, mul_div_cancel₀ _ hd.ne', mul_assoc]

/-- Field work is signed. Only resistor heat and endpoint storage have
fixed sign. There is no division by the current, even at a reversal. -/
theorem exchange (w : E → Tap) {s loss l : ℝ} (hs : 0 ≤ s) (hr : 0 < loss) (hl : 0 < l)
    (old : ℝ) :
    let i := midpoint w s loss l old
    let new := endpoint w s loss l old
    (-work w s i = l / 2 * new^2 - l / 2 * old^2 + loss * i^2) ∧
      0 ≤ l / 2 * old^2 ∧ 0 ≤ l / 2 * new^2 ∧ 0 ≤ loss * i^2 := by
  intro i new
  have law := ((unique w hs hr hl old i new).mpr ⟨rfl, rfl⟩).2
  refine ⟨?_, by positivity, by positivity, by positivity⟩
  rw [(reciprocal w s i).2, law, show new = 2*i - old from rfl]
  ring

/-- A zero midpoint can reverse a live current. There is no deposition
or dissipation, and the two storage readings are identical. -/
theorem zero_midpoint (w : E → Tap) {s loss l : ℝ}
    (hs : 0 ≤ s) (hr : 0 < loss) (hl : 0 < l) (old : ℝ) :
    let i := midpoint w s loss l old
    let new := endpoint w s loss l old
    (i = 0 ↔ source w s = -(2*l*old)) ∧
      (i = 0 → new = -old ∧ stored l new = stored l old ∧ loss * i^2 = 0 ∧
        work w s i = 0 ∧ ∀ k, (w k).driven i = (w k).free) := by
  intro i new
  constructor
  · unfold i midpoint
    rw [div_eq_zero_iff, or_iff_left (positive w hs hr hl).ne', add_eq_zero_iff_eq_neg]
  · intro hi
    have last : new = -old := by
      change 2*i - old = _
      rw [hi, mul_zero, zero_sub]
    refine ⟨last, by simp [stored_exact, last], by simp [hi], ?_, ?_⟩
    · rw [(reciprocal w s i).2, hi, neg_zero, zero_mul]
    · intro k
      rw [hi]
      simp only [Tap.driven, zero_mul, zero_div, sub_zero]
      rw [← (w k).off]

/-- Reversing the winding and the initial current preserves every driven
edge, both stored energies and the resistor heat. -/
theorem reversal (w : E → Tap) (s loss l old : ℝ) :
    let i := midpoint w s loss l old
    let j := midpoint (reverse w) s loss l (-old)
    let x := endpoint w s loss l old
    let y := endpoint (reverse w) s loss l (-old)
    j = -i ∧ y = -x ∧ (∀ k, (reverse w k).driven j = (w k).driven i) ∧
      stored l (-old) = stored l old ∧ stored l y = stored l x ∧ loss * j^2 = loss * i^2 := by
  intro i j x y
  have a : source (reverse w) s = -source w s := by
    simp [source, Tap.emf, reverse, Finset.sum_neg_distrib]
  have b : impedance (reverse w) s = impedance w s := by
    simp [impedance, Tap.feedback, reverse, neg_div]
  have sign : j = -i := by
    unfold j i midpoint
    rw [a, b, mul_neg, ← neg_add, neg_div]
  have last : y = -x := by
    change 2 * j - -old = -(2 * i - old)
    rw [sign]
    ring
  refine ⟨sign, last, fun k => by simp [Tap.driven, reverse, sign], ?_⟩
  simp [stored_exact, last, sign]

/-- With zero turns the grid is undriven. Current can reverse on a long
step, but every nonzero initial current loses some energy. -/
theorem discharge (w : E → Tap) (off : ∀ k, (w k).weight = 0)
    {s loss l : ℝ} (hr : 0 < loss) (hl : 0 < l) (old : ℝ) :
    let i := midpoint w s loss l old
    let new := endpoint w s loss l old
    (∀ k, (w k).driven i = (w k).free) ∧
      new = (2*l - loss) / (2*l + loss) * old ∧
      (old ≠ 0 → l / 2 * new^2 < l / 2 * old^2) := by
  intro i new
  have src : source w s = 0 := by simp [source, Tap.emf, off]
  have z : impedance w s = 0 := by simp [impedance, Tap.feedback, off]
  have mid : i = 2*l*old / (2*l + loss) := by
    simp [i, midpoint, src, z, add_comm]
  have last : new = (2*l - loss) / (2*l + loss) * old := by
    change 2*i - old = _
    rw [mid]
    field_simp
    ring
  refine ⟨?_, last, ?_⟩
  · intro k
    simp only [Tap.driven, off, mul_zero, zero_div, sub_zero]
    rw [← (w k).off]
  · intro ho
    have hi : i ≠ 0 := by rw [mid]; positivity
    have balance : l / 2 * old^2 - l / 2 * new^2 = loss * i^2 := by
      rw [last, mid]
      field_simp
      ring
    exact sub_pos.mp (balance.symm ▸ mul_pos hr (sq_pos_of_ne_zero hi))

/-- A sequence of accepted solves can return at most the initial coil
energy to the field, net of work in the other direction. The inductance
stays fixed. The winding, medium and step size may vary. -/
theorem passivity (w : ℕ → E → Tap) (order : ℕ → List E) (s loss : ℕ → ℝ)
    {l : ℝ} (hl : 0 < l) (current i heat : ℕ → ℝ) (n : ℕ)
    (steps : ∀ j < n, 0 ≤ s j ∧ 0 < loss j ∧ (order j).Nodup ∧
      (∀ k, (w j k).weight ≠ 0 → k ∈ order j) ∧
      ∃ drive divisor, solve (w j) (order j) (s j) (loss j) l (current j) =
        ok (drive, divisor, i j, current (j+1), heat j)) :
    let net := ∑ j ∈ Finset.range n, work (w j) (s j) (i j)
    let dissipated := ∑ j ∈ Finset.range n, heat j
    net + dissipated + l/2 * current n ^ 2 = l/2 * current 0 ^ 2 ∧
      0 ≤ dissipated ∧ net ≤ l/2 * current 0 ^ 2 := by
  induction n with
  | zero =>
    simp
    positivity
  | succ n ih =>
    obtain ⟨balance, nonneg, _⟩ := ih fun j hj => steps j (Nat.lt_succ_of_lt hj)
    obtain ⟨hs, hr, hn, support, _, _, step⟩ := steps n (Nat.lt_succ_self n)
    rw [run (w n) (order n) hn support] at step
    simp only [Result.ok.injEq, Prod.mk.injEq] at step
    obtain ⟨_, _, mid, last, lost⟩ := step
    have law := exchange (w n) hs hr hl (current n)
    dsimp only at law
    rw [lost, mid, last] at law
    dsimp only
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    refine ⟨by linarith [law.1], add_nonneg nonneg law.2.2.2, ?_⟩
    linarith [law.1, law.2.2.1, law.2.2.2]

variable {F L : Type} [Fintype F] [Fintype L]

/-- Apply the captured combined ledger to the two captured storage
readings, keeping the field's own conductor heat and sheet outflow. -/
def report (s l old new lost : ℝ) (e : E → Step) (f : F → Face) :
    Result (ℝ × ℝ × ℝ × ℝ) := do
  let u ← stored l old
  let v ← stored l new
  combine ((∑ k, (e k).before s) + ∑ j, (f j).before)
    ((∑ k, (e k).after s) + ∑ j, (f j).after)
    (∑ k, (e k).heat s) u v lost

def residual (s l old new lost : ℝ) (e : E → Step) (f : F → Face) : Result ℝ := do
  let (before, after, heat, external) ← report s l old new lost e f
  unexplained before after heat (∑ k, (e k).outflow s) external

theorem same_residual (w : E → Tap) {s loss l : ℝ}
    (hs : 0 ≤ s) (hr : 0 < loss) (hl : 0 < l) (old : ℝ) (f : F → Face) :
    let i := midpoint w s loss l old
    let new := endpoint w s loss l old
    let e := fun k => (w k).driven i
    residual s l old new (loss * i^2) e f = Energy.total s e f := by
  intro i new e
  have law : -(∑ k, (e k).input s) = l / 2 * new^2 - l / 2 * old^2 + loss * i^2 :=
    (exchange w hs hr hl old).1
  simp [residual, report, stored_exact, combine_exact, Energy.total, ledger]
  linarith

open Stencil Backward

/-- On a matched staggered grid the extracted plan has a positive divisor,
the driven voltage supplies both circuit drops, and the combined energy
balance has zero residual with zero external work. -/
theorem poynting (w : E → Tap) (order : List E) (hn : order.Nodup)
    (support : ∀ k, (w k).weight ≠ 0 → k ∈ order)
    {dt volume r l : ℝ} (hd : 0 < dt) (hv : 0 < volume) (hr : 0 < r) (hl : 0 < l)
    (old : ℝ) (lines : L → Line E F) (blocks : ∀ k, Layout (lines k))
    (f : F → Face) (reluctivity : F → ℝ)
    (fit : ∀ k, (lines k).Matches volume f reluctivity)
    (a c : L → F → ℝ) (b : L → E → ℝ) :
    let s := dt * volume / 4
    let d := dt * r + impedance w s + 2 * l
    let i := midpoint w s (dt * r) l old
    let new := endpoint w s (dt * r) l old
    let e := fun k => (w k).driven i
    let heat := dt * r * i^2
    (∀ k, Induced (blocks k) dt (fun j => (e j).old) (a k)) →
    (∀ k, Induced (blocks k) dt (fun j => (e j).new) (c k)) →
    (∀ k, Driven (blocks k) (fun j => reluctivity j * (f j).middle) (b k)) →
    (∀ k, (e k).curl = ∑ u, b u k) →
    (∀ j, (f j).middle - (f j).previous = -∑ u, a u j) →
    (∀ j, (f j).next - (f j).middle = -∑ u, c u j) →
    solve w order s (dt * r) l old = ok (source w s + 2*l*old, d, i, new, heat) ∧
    0 < d ∧ voltage w volume i = r * i + l * (new - old) / dt ∧
    report s l old new heat e f =
      ok (((∑ k, (e k).before s) + ∑ j, (f j).before) + l / 2 * old^2,
        ((∑ k, (e k).after s) + ∑ j, (f j).after) + l / 2 * new^2,
        (∑ k, (e k).heat s) + heat, 0) ∧
    residual s l old new heat e f = ok 0 := by
  intro s d i new e heat before after drive ampere prev next
  have hs : 0 ≤ s := by unfold s; positivity
  have loss := mul_pos hd hr
  refine ⟨run w order hn support s _ l old, positive w hs loss hl,
    voltage_law w hd hv hr hl old, ?_, ?_⟩
  · simp only [report, stored_exact, bind_tc_ok, combine_exact]
  · rw [same_residual w hs loss hl old f]
    exact Backward.poynting lines blocks dt volume e f reluctivity fit
      (fun k => (w k).driven_realized i) a c b before after drive ampere prev next

end
end Max.Field.Inductor

/-- info: 'Max.Field.Inductor.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.run

/-- info: 'Max.Field.Inductor.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.unique

/-- info: 'Max.Field.Inductor.voltage_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.voltage_law

/-- info: 'Max.Field.Inductor.exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.exchange

/-- info: 'Max.Field.Inductor.zero_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.zero_midpoint

/-- info: 'Max.Field.Inductor.reversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.reversal

/-- info: 'Max.Field.Inductor.discharge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.discharge

/-- info: 'Max.Field.Inductor.same_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.same_residual

/-- info: 'Max.Field.Inductor.poynting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.poynting

/-- info: 'Max.Field.Inductor.passivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.passivity
