import Navier.StepEnvelopeCapture.Push

/-! Force, buoyancy and applied accelerations scale with the same
spacing. The first two accumulate together before comparison with
the combined push. Drag peaks then contribute in insertion order. -/

namespace Navier.StepEnvelopeCapture.Change

open Aeneas Aeneas.Std Result WP NavierStepEnvelopeCapture
open Navier.StepReciprocalCapture

set_option autoImplicit false
noncomputable section

abbrev Terms := envelope.Change Amount

theorem axis (h : Hints) (a : Axis) (f : Magnitude) {b p : Amount} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : Covers b (Real.sqrt x)) (hp : Covers p y) :
    envelope.change_axis (arithmetic h) f.stored b p (.finite a.spacing) ⦃ t =>
      Covers t.force (Real.sqrt (f.value / a.spacing.value)) ∧
      Covers t.buoyancy (Real.sqrt (x / a.spacing.value)) ∧
      Covers t.applied (Real.sqrt (y / a.spacing.value)) ⦄ := by
  obtain ⟨w, width, low⟩ := square_spec h .Down a.spacing
  have le : w.value ≤ Real.sqrt a.spacing.value :=
    Real.le_sqrt_of_sq_le (show w.value^2 ≤ a.spacing.value from low)
  obtain ⟨u, force, hu⟩ := spec_imp_exists (square_up h f.nonneg f.covers)
  obtain ⟨v, divide, hv⟩ := spec_imp_exists (div_spec w (Real.sqrt_nonneg _) hu le)
  obtain ⟨r, ratio, hr⟩ := spec_imp_exists (div_spec w (Real.sqrt_nonneg _) hb le)
  obtain ⟨q, applied, hq⟩ := spec_imp_exists (square_up h hy hp)
  obtain ⟨s, scale, hs⟩ := spec_imp_exists (div_spec w (Real.sqrt_nonneg _) hq le)
  simp only [envelope.change_axis, arithmetic, width, force, divide, ratio, applied, scale,
    bind_tc_ok, spec_ok, Real.sqrt_div f.nonneg, Real.sqrt_div hx, Real.sqrt_div hy]
  exact ⟨hv, hr, hs⟩

theorem extend (h : Hints) {a b : Amount} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : Covers a (Real.sqrt x)) (hb : Covers b (Real.sqrt y)) :
    aligned (norm h) a b ⦃ t => Covers t (Real.sqrt (x + y)) ⦄ := by
  have bound := hypot_spec h (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ha hb
  rw [Real.sq_sqrt hx, Real.sq_sqrt hy] at bound
  exact bound

variable {n : ℕ}

def sum (h : Hints) (t : Fin n → Amount) (s : Amount) : Result Amount :=
  (List.finRange n).foldlM (fun a i => aligned (norm h) a (t i)) s

theorem sum_spec (h : Hints) (t : Fin n → Amount) (v : Fin n → ℝ)
    (nonneg : ∀ i, 0 ≤ v i) (terms : ∀ i, Covers (t i) (Real.sqrt (v i)))
    {s : Amount} {x : ℝ} (hx : 0 ≤ x) (hs : Covers s (Real.sqrt x)) :
    sum h t s ⦃ r => Covers r (Real.sqrt (x + ∑ i, v i)) ⦄ := by
  have all := accumulate Real.sqrt (fun a i => aligned (norm h) a (t i)) v nonneg
    (fun i _ _ pos start => extend h pos (nonneg i) start (terms i)) (List.finRange n) hx hs
  rw [← List.sum_toFinset v (List.nodup_finRange n), List.toFinset_finRange] at all
  exact all


/-- Evaluate the fixed-size array in increasing index order. -/
def tabulate : {k : ℕ} → (Fin k → Result Terms) → Result (Fin k → Terms)
  | 0, _ => ok Fin.elim0
  | k+1, f => do
    let t ← f 0
    let ts ← tabulate (k := k) (fun i => f i.succ)
    ok (Fin.cons t ts)

theorem table_spec (f : Fin n → Result Terms) (p : Fin n → Terms → Prop)
    (spec : ∀ i, f i ⦃ t => p i t ⦄) :
    tabulate f ⦃ t => ∀ i, p i (t i) ⦄ := by
  induction n with
  | zero =>
    rw [tabulate, spec_ok]
    exact fun i => Fin.elim0 i
  | succ k ih =>
    obtain ⟨a, start, ha⟩ := spec_imp_exists (spec 0)
    obtain ⟨ts, rest, hs⟩ := spec_imp_exists
      (ih (fun i => f i.succ) (fun i => p i.succ) (fun i => spec i.succ))
    simp only [tabulate, start, rest, bind_tc_ok, spec_ok]
    intro i
    cases i using Fin.cases with
    | zero => simpa using ha
    | succ j => simpa using hs j

def combine (h : Hints) (t : Fin n → Terms) : Result Amount := do
  let applied ← sum h (fun i => (t i).applied) .zero
  let force ← sum h (fun i => (t i).force) .zero
  let both ← sum h (fun i => (t i).buoyancy) force
  aligned higher both applied

def larger (f b p : Fin n → ℝ) : ℝ :=
  max ((∑ i, f i) + ∑ i, b i) (∑ i, p i)

theorem combine_spec (h : Hints) (t : Fin n → Terms) (f b p : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hb : ∀ i, 0 ≤ b i) (hp : ∀ i, 0 ≤ p i)
    (each : ∀ i, Covers (t i).force (Real.sqrt (f i)) ∧
      Covers (t i).buoyancy (Real.sqrt (b i)) ∧ Covers (t i).applied (Real.sqrt (p i))) :
    combine h t ⦃ r => Covers r (Real.sqrt (larger f b p)) ⦄ := by
  have start : Covers .zero (Real.sqrt 0) := by rw [Real.sqrt_zero]; exact le_rfl
  obtain ⟨s, applied, hs⟩ := spec_imp_exists (sum_spec h (fun i => (t i).applied)
    p hp (fun i => (each i).2.2) le_rfl start)
  obtain ⟨u, force, hu⟩ := spec_imp_exists (sum_spec h (fun i => (t i).force)
    f hf (fun i => (each i).1) le_rfl start)
  rw [zero_add] at hs hu
  obtain ⟨v, buoyancy, hv⟩ := spec_imp_exists (sum_spec h (fun i => (t i).buoyancy)
    b hb (fun i => (each i).2.1) (Finset.sum_nonneg (fun i _ => hf i)) hu)
  simp only [combine, applied, force, buoyancy, bind_tc_ok, larger, Real.sqrt_monotone.map_max]
  exact max_spec (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hv hs


open Buoyancy (Signal strength)

structure Driving (n : ℕ) where
  force : Fin n → Magnitude
  amplitude : Magnitude
  signal : Fin n → Signal

variable (a : Fin n → Axis) (d : Driving n)

def force (i : Fin n) := (d.force i).value / (a i).spacing.value
def thermal (i : Fin n) := strength d.amplitude d.signal / (a i).spacing.value
def applied (i : Fin n) := (d.signal i).applied / (a i).spacing.value

def base : ℝ := larger (force a d) (thermal a d) (applied a d)

theorem base_nonneg : 0 ≤ base a d :=
  (Finset.sum_nonneg (s := Finset.univ) (fun i _ => div_nonneg
    (d.signal i).applied_nonneg (a i).spacing.pos.le)).trans (le_max_right _ _)

theorem base_formula :
    base a d = max (∑ i, ((d.force i).value + strength d.amplitude d.signal) /
      (a i).spacing.value) (∑ i, (d.signal i).applied / (a i).spacing.value) := by
  simp only [base, larger, force, thermal, applied, add_div, Finset.sum_add_distrib]

def drive (h : Hints) : Result Amount := do
  let s ← Buoyancy.compute h d.amplitude d.signal
  let t ← tabulate (fun i => envelope.change_axis (arithmetic h)
    (d.force i).stored s.1 (s.2 i) (.finite (a i).spacing))
  combine h t

theorem drive_spec (h : Hints) : drive a d h ⦃ t => Covers t (Real.sqrt (base a d)) ⦄ := by
  obtain ⟨s, run, root, bounds⟩ := spec_imp_exists
    (Buoyancy.compute_spec h d.amplitude d.signal)
  have g : 0 ≤ strength d.amplitude d.signal := Real.sqrt_nonneg _
  obtain ⟨t, build, each⟩ := spec_imp_exists (table_spec
    (fun i => envelope.change_axis (arithmetic h) (d.force i).stored
      s.1 (s.2 i) (.finite (a i).spacing))
    (fun i t => Covers t.force (Real.sqrt (force a d i)) ∧
      Covers t.buoyancy (Real.sqrt (thermal a d i)) ∧
      Covers t.applied (Real.sqrt (applied a d i)))
    (fun i => axis h (a i) (d.force i) g (d.signal i).applied_nonneg root (bounds i)))
  simp only [drive, run, build, bind_tc_ok]
  exact combine_spec h t _ _ _
    (fun i => div_nonneg (d.force i).nonneg (a i).spacing.pos.le)
    (fun i => div_nonneg g (a i).spacing.pos.le)
    (fun i => div_nonneg (d.signal i).applied_nonneg (a i).spacing.pos.le) each

/-- One axis of one drag. The raw peak only needs a rounding witness
on the fast path. The explicit scan uses the individual face words. -/
structure Observation where
  raw : U64
  faces : List Pull
  reported : bit ≤ raw.val → raw.val + 2 < infinity → ∀ x ∈ faces, Pull.Reported raw x

structure Row (n : ℕ) extends Observation where
  index : Fin n

abbrev Drags (n : ℕ) := List (Fin n → Observation)

def flatten (xs : Drags n) : List (Row n) :=
  xs.flatMap fun x => (List.finRange n).map fun i => ⟨x i, i⟩

def rate (r : Row n) : ℝ := Pull.peak r.faces / (a r.index).spacing.value

theorem rate_nonneg (r : Row n) : 0 ≤ rate a r :=
  div_nonneg (Pull.peak_nonneg _) (a r.index).spacing.pos.le

def insert (h : Hints) (s : Amount) (r : Row n) : Result Amount := do
  let peak ← dragChange h r.raw r.faces (a r.index).spacing
  aligned (norm h) s peak

theorem insert_spec (h : Hints) (r : Row n) {s : Amount} {x : ℝ} (hx : 0 ≤ x)
    (hs : Covers s (Real.sqrt x)) :
    insert a h s r ⦃ t => Covers t (Real.sqrt (x + rate a r)) ⦄ := by
  obtain ⟨p, run, bound⟩ := spec_imp_exists
    (drag_change h r.raw r.faces (a r.index).spacing r.reported)
  simp only [insert, run, bind_tc_ok]
  exact extend h hx (rate_nonneg a r) hs bound


def value (xs : Drags n) : ℝ :=
  base a d + ((flatten xs).map (rate a)).sum

theorem value_nonneg (xs : Drags n) : 0 ≤ value a d xs :=
  add_nonneg (base_nonneg a d) (List.sum_nonneg (by
    intro x mem
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp mem
    exact rate_nonneg a r))

theorem value_formula (xs : Drags n) :
    value a d xs = (xs.map (fun x => ∑ i, Pull.peak (x i).faces / (a i).spacing.value)).sum +
      base a d := by
  rw [value, add_comm]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [flatten] at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
      List.map_map]
    congr 1

def compute (h : Hints) (xs : Drags n) : Result Amount := do
  let s ← drive a d h
  (flatten xs).foldlM (insert a h) s

theorem compute_spec (h : Hints) (xs : Drags n) :
    compute a d h xs ⦃ t => Covers t (Real.sqrt (value a d xs)) ⦄ := by
  obtain ⟨s, run, bound⟩ := spec_imp_exists (drive_spec a d h)
  simp only [compute, run, bind_tc_ok]
  exact accumulate Real.sqrt (insert a h) (rate a) (rate_nonneg a)
    (fun r _ _ => insert_spec a h r) (flatten xs) (base_nonneg a d) bound

theorem measurement (h : Hints) (xs : Drags n) :
    compute a d h xs ⦃ t => ∃ g : Magnitude, g.stored = t ∧ g.value^2 = value a d xs ⦄ := by
  obtain ⟨t, run, bound⟩ := spec_imp_exists (compute_spec a d h xs)
  rw [run, spec_ok]
  exact ⟨⟨_, _, Real.sqrt_nonneg _, bound⟩, rfl, Real.sq_sqrt (value_nonneg a d xs)⟩

end
/-- info: 'Navier.StepEnvelopeCapture.Change.axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms axis

/-- info: 'Navier.StepEnvelopeCapture.Change.combine_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms combine_spec

/-- info: 'Navier.StepEnvelopeCapture.Change.base_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms base_formula

/-- info: 'Navier.StepEnvelopeCapture.Change.drive_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms drive_spec

/-- info: 'Navier.StepEnvelopeCapture.Change.value_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_formula

/-- info: 'Navier.StepEnvelopeCapture.Change.compute_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compute_spec

/-- info: 'Navier.StepEnvelopeCapture.Change.measurement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measurement

end Navier.StepEnvelopeCapture.Change
