import Max.Generated.FieldEnergySource
import Max.Field.Boundary
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The field update with exact arithmetic. No bound on binary64 errors is assumed. -/

namespace Max.Field.Energy

open Aeneas Aeneas.Std Result
open MaxFieldEnergySource.field.balance

set_option autoImplicit false
noncomputable section

private def copyReal : core.marker.Copy ℝ := ⟨{ clone := ok }⟩
private def fromByte : core.convert.From ℝ U8 := ⟨fun n => ok n.val⟩
private def plus : MaxFieldEnergySource.core.ops.arith.Add ℝ ℝ ℝ := ⟨fun a b => ok (a + b)⟩
private def minus : MaxFieldEnergySource.core.ops.arith.Sub ℝ ℝ ℝ := ⟨fun a b => ok (a - b)⟩
private def times : MaxFieldEnergySource.core.ops.arith.Mul ℝ ℝ ℝ := ⟨fun a b => ok (a * b)⟩
private def ratio : MaxFieldEnergySource.core.ops.arith.Div ℝ ℝ ℝ := ⟨fun a b => ok (a / b)⟩
private def negate : MaxFieldEnergySource.core.ops.arith.Neg ℝ ℝ := ⟨fun a => ok (-a)⟩

def advance := loaded copyReal fromByte ratio times plus minus
def insulator := uniform copyReal plus
def fraction := share fromByte ratio times
def square := energy copyReal times
def sweep := stagger copyReal plus times
def supplied := work times negate
def unexplained := residual plus minus

/-- Storage is twice the effective permittivity divided by the time step.
The sheet term is the conductance at an open end. -/
structure Edge where
  store : ℝ
  loss : ℝ
  sheet : ℝ
  old : ℝ
  curl : ℝ
  current : ℝ

namespace Edge

def load (x : Edge) := x.store / 2 + (x.loss + x.sheet) / 2

def Admissible (x : Edge) : Prop := 0 < x.store ∧ 0 ≤ x.loss ∧ 0 ≤ x.sheet

theorem load_pos {x : Edge} (h : x.Admissible) : 0 < x.load := by
  obtain ⟨hs, hl, ho⟩ := h
  unfold load
  positivity

/-- The returned sum drives both losses and the signed antenna work. -/
theorem update (x : Edge) (h : x.Admissible) :
    ∃ new twice, advance x.store x.load x.old (x.curl - x.current) = ok (new, twice) ∧
      twice = x.old + new ∧
      x.store * (new - x.old) + (x.loss + x.sheet) * twice = 2 * (x.curl - x.current) := by
  have one : ((1#u8 : U8).val : ℝ) = 1 := by simp
  simp only [advance, loaded, fromByte, ratio, times, plus, minus, bind_tc_ok, one]
  have hl := (load_pos h).ne'
  refine ⟨_, _, rfl, by ring, ?_⟩
  field_simp
  unfold load
  ring

theorem uniform_update (x : Edge) (h : x.Admissible) (noLoss : x.loss = 0)
    (closed : x.sheet = 0) :
    insulator x.old (2 * (x.curl - x.current) / x.store) =
      advance x.store x.load x.old (x.curl - x.current) := by
  have hs := h.1.ne'
  simp [insulator, uniform, advance, loaded, fromByte, plus, times, minus, ratio,
    load, noLoss, closed]
  constructor <;> field_simp <;> ring

end Edge

/-- Convert the captured flux product to induction on one face. -/
theorem staggered (area b dt curl : ℝ) :
    sweep (area * b) (-dt * area * curl) =
      ok (area * (b - dt * curl), area^2 * (b * (b - dt * curl))) := by
  simp [sweep, stagger, plus, times]
  constructor <;> ring

theorem electric_energy (s w u : ℝ) : square s w u = ok (s * w * u^2) := by
  simp [square, energy, times]
  ring

/-- A uniform insulator absorbs its permittivity into the scale. -/
theorem uniform_energy (dt volume permittivity u : ℝ) (h : 0 < dt) :
    square ((1/2)*permittivity*volume) 1 u =
      square (dt*volume/4) (2*permittivity/dt) u := by
  rw [electric_energy, electric_energy]
  congr 1
  field_simp
  ring

theorem antenna_work (s j t : ℝ) : supplied (2*s) j t = ok (-(2*s*j)*t) := rfl

theorem ledger (before after heat outflow input : ℝ) :
    unexplained before after heat outflow input = ok (after - before + heat + outflow - input) := rfl

theorem fraction_exact (rate load : ℝ) :
    fraction rate load = ok (rate / (2*load)) := by
  simp [fraction, share, fromByte, times, ratio]

/-- One fraction for the cells and another for the sheet. -/
def portion (s load rate t : ℝ) : Result ℝ := do
  let whole ← square s (2*load) t
  let part ← fraction rate load
  ok (whole * part)

theorem portion_exact (s load rate t : ℝ) (h : 0 < load) :
    portion s load rate t = ok (s * rate * t^2) := by
  rw [portion, electric_energy, bind_tc_ok, fraction_exact, bind_tc_ok]
  congr 1
  field_simp

theorem fractions {x : Edge} (h : x.Admissible) :
    ∃ bulk sheet, fraction x.loss x.load = ok bulk ∧ fraction x.sheet x.load = ok sheet ∧
      0 ≤ bulk ∧ 0 ≤ sheet ∧ bulk + sheet < 1 := by
  have pos := x.load_pos h
  obtain ⟨hs, hl, ho⟩ := h
  refine ⟨_, _, fraction_exact _ _, fraction_exact _ _, by positivity, by positivity, ?_⟩
  rw [← add_div, div_lt_one (by positivity)]
  unfold Edge.load
  linarith

/-- One edge together with the two outputs used by the sweeps. -/
structure Step extends Edge where
  new : ℝ
  twice : ℝ

namespace Step

def Realized (u : Step) : Prop :=
  u.Admissible ∧ advance u.store u.load u.old (u.curl - u.current) = ok (u.new, u.twice)

theorem equation {u : Step} (h : u.Realized) :
    u.twice = u.old + u.new ∧
      u.store * (u.new - u.old) + (u.loss + u.sheet) * u.twice = 2 * (u.curl - u.current) := by
  obtain ⟨a,b,run,sum,eq⟩ := u.toEdge.update h.1
  have pair := Prod.mk.inj (Result.ok.inj (run.symm.trans h.2))
  rw [pair.1, pair.2] at sum eq
  exact ⟨sum,eq⟩

def before (u : Step) (s : ℝ) := s * u.store * u.old^2
def after (u : Step) (s : ℝ) := s * u.store * u.new^2
def heat (u : Step) (s : ℝ) := s * u.loss * u.twice^2
def outflow (u : Step) (s : ℝ) := s * u.sheet * u.twice^2
def input (u : Step) (s : ℝ) := -(2*s*u.current) * u.twice

theorem account {u : Step} (h : u.Realized) (s : ℝ) :
    square s u.store u.old = ok (u.before s) ∧ square s u.store u.new = ok (u.after s) ∧
    portion s u.load u.loss u.twice = ok (u.heat s) ∧
    portion s u.load u.sheet u.twice = ok (u.outflow s) ∧
    supplied (2*s) u.current u.twice = ok (u.input s) :=
  ⟨electric_energy .., electric_energy .., portion_exact _ _ _ _ (u.load_pos h.1),
    portion_exact _ _ _ _ (u.load_pos h.1), antenna_work ..⟩

theorem losses {u : Step} (h : u.Realized) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ u.heat s ∧ 0 ≤ u.outflow s := by
  obtain ⟨_, hl, ho⟩ := h.1
  unfold heat outflow
  constructor <;> positivity

/-- The two ways in which a computed update may miss the exact edge equation. -/
def defect (u : Step) (s : ℝ) :=
  s * ((u.store * (u.new - u.old) + (u.loss + u.sheet) * u.twice -
      2 * (u.curl - u.current)) * u.twice +
    u.store * (u.new - u.old) * (u.old + u.new - u.twice))

theorem defect_zero {u : Step} (h : u.Realized) (s : ℝ) : u.defect s = 0 := by
  obtain ⟨sum, eq⟩ := equation h
  unfold defect
  rw [eq, sum]
  ring

theorem exchange (u : Step) (s : ℝ) :
    u.after s - u.before s + u.heat s + u.outflow s - u.input s =
      2*s*u.curl*u.twice + u.defect s := by
  unfold before after heat outflow input defect
  ring

end Step

/-- Staggered magnetic energy pairs fluxes a full step apart. -/
structure Face where
  weight : ℝ
  previous : ℝ
  middle : ℝ
  next : ℝ

namespace Face

def before (f : Face) := f.weight * (f.previous * f.middle)
def after (f : Face) := f.weight * (f.middle * f.next)
def intensity (f : Face) := f.weight * f.middle

theorem exchange (f : Face) :
    f.after - f.before = f.intensity * (f.next - f.previous) := by
  unfold before after intensity
  ring

end Face

/-- In the varied stencil `s = dt * volume / 4`. The area of this face is the
edge length times the spacing across the difference. -/
theorem metric (dt volume edge across reluctivity : ℝ)
    (he : 0 < edge) (ha : 0 < across) :
    let area := edge * across
    2 * (dt*volume/4) * (1 / (area*across)) * reluctivity =
      dt * edge * ((1/2) * volume / (area * area) * reluctivity) := by
  dsimp
  field_simp
  ring

open Max.Field.Boundary MaxFieldFrameSource.field.domain

def axes (p q : Usize) :=
  Array.make 2#usize [Array.make 2#usize [p,q], Array.make 2#usize [q,p]]

private theorem small_add (i j k : Usize) (h : i.val + j.val = k.val) :
    i + j = ok k := by
  obtain ⟨n, run, eq⟩ := WP.spec_imp_exists (Usize.add_spec
    (show i.val + j.val ≤ Usize.max from by rw [h]; scalar_tac))
  rw [run, (UScalar.eq_equiv n k).mpr (eq.trans h)]

/-- Both curls take the first difference less the second. Exchanging the output
and input component exchanges which difference occurs with positive sign. -/
theorem curl_axes :
    MaxFieldEnergySource.field.grid.curl_axes 0#usize = ok (axes 1#usize 2#usize) ∧
    MaxFieldEnergySource.field.grid.curl_axes 1#usize = ok (axes 2#usize 0#usize) ∧
    MaxFieldEnergySource.field.grid.curl_axes 2#usize = ok (axes 0#usize 1#usize) := by
  simp only [MaxFieldEnergySource.field.grid.curl_axes, MaxFieldEnergySource.field.grid.after,
    small_add 0#usize 1#usize 1#usize rfl, small_add 0#usize 2#usize 2#usize rfl,
    small_add 1#usize 1#usize 2#usize rfl, small_add 1#usize 2#usize 3#usize rfl,
    small_add 2#usize 1#usize 3#usize rfl, small_add 2#usize 2#usize 4#usize rfl, bind_tc_ok]
  exact ⟨rfl, rfl, rfl⟩

/-- One line of the weighted transpose. H includes the local reluctivity.
The opposite curl sign makes the backward difference lower minus upper. -/
theorem line_exchange (e : Ends) {n : Nat} (pos : 0 < n) (E H : Nat → ℝ)
    (zero : ∀ i, ¬Active e true n i → E i = 0)
    (dt volume edge across : ℝ) (he : 0 < edge) (ha : 0 < across) :
    let area := edge * across
    ∑ j ∈ Finset.range n, (dt * edge * (E (top e n j) - E j)) *
      ((1/2) * volume / (area * area) * H j) =
    ∑ i ∈ Finset.range (n+1), 2 * (dt*volume/4) * E i *
      (1 / (area*across) * (sample H (below e n i) - sample H (above n i))) := by
  dsimp
  let k := dt * edge * ((1/2) * volume / ((edge*across) * (edge*across)))
  calc
    _ = k * ∑ j ∈ Finset.range n, (E (top e n j) - E j) * H j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by unfold k; ring
    _ = _ := by
      rw [summation_by_parts e pos E H zero, Finset.mul_sum]
      have coeff := metric dt volume edge across 1 he ha
      simp only [mul_one] at coeff
      unfold k
      rw [← coeff]
      exact Finset.sum_congr rfl fun _ _ => by ring

variable {E F : Type} [Fintype E] [Fintype F]

def total (s : ℝ) (e : E → Step) (f : F → Face) :=
  unexplained ((∑ i, (e i).before s) + ∑ j, (f j).before)
    ((∑ i, (e i).after s) + ∑ j, (f j).after)
    (∑ i, (e i).heat s) (∑ i, (e i).outflow s) (∑ i, (e i).input s)

end
end Max.Field.Energy
