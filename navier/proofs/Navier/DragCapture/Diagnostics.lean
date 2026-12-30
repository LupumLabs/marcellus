import Navier.DragCapture.Reduction

/-! Forces, work and slip dissipation from the captured held-face visits. -/

namespace Navier.DragCapture

open Aeneas Aeneas.Std Result WP NavierDragCapture kernel
open Navier.ExactSumCapture
open Navier.ExactSumCapture.Worker (negated_spec)
open Navier.SourceProofs.Word (exponent)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

/-- The wrapper selects one component and checks the layouts. -/
structure Block where
  held : Slice Face
  field : Slice U64
  fits : inside held field
  valid : ∀ f ∈ held.val, exponent f.rate < 2047 ∧ exponent f.velocity < 2047 ∧
    exponent (speed field f) < 2047 ∧ 0 < realValue f.rate

inductive Quantity | reaction | power

namespace Block

variable (b : Block) (f : Face)

def reaction := realValue f.rate * (realValue (speed b.field f) - realValue f.velocity)

def fluid := -b.reaction f * realValue (speed b.field f)

def loss := realValue f.rate * (realValue (speed b.field f) - realValue f.velocity) ^ 2

/-- A moving body can supply energy. The loss from relative motion is always nonnegative. -/
theorem dissipation (hf : f ∈ b.held.val) :
    0 ≤ b.loss f ∧ b.fluid f + b.reaction f * realValue f.velocity = -b.loss f := by
  have pos := (b.valid f hf).2.2.2
  unfold fluid reaction loss
  exact ⟨by positivity, by ring⟩

def target (q : Quantity) : Face → ℝ :=
  match q with
  | .reaction => b.reaction
  | .power => b.fluid

def emit (q : Quantity) : Face → List Contribution :=
  match q with
  | .reaction => force b.field
  | .power => power b.field

def terms (q : Quantity) := b.held.val.flatMap (b.emit q)

def measure (q : Quantity) := (b.held.val.map (b.target q)).sum

def run (q : Quantity) (seed : List Contribution) :=
  match q with
  | .reaction => drag_force cp neg pair b.held b.field seed
  | .power => drag_power cp neg triple b.held b.field seed

theorem captured (q : Quantity) (seed : List Contribution) :
    b.run q seed = ok (seed ++ b.terms q) := by
  cases q
  · obtain ⟨_, call, rfl⟩ := spec_imp_exists (force_spec b.fits seed)
    exact call
  · obtain ⟨_, call, rfl⟩ := spec_imp_exists (power_spec b.fits seed)
    exact call

theorem ready (q : Quantity) : finite (b.terms q) := by
  intro t ht
  obtain ⟨g, hg, mem⟩ := List.mem_flatMap.mp ht
  obtain ⟨k, v, u, _⟩ := b.valid g hg
  cases q <;> simp [emit, force, power] at mem <;> rcases mem with rfl | rfl <;>
    simp [Contribution.finite, (negated_spec _).1, k, v, u]

theorem value (q : Quantity) :
    ((b.terms q).map Contribution.real).sum = b.measure q := by
  unfold terms measure
  induction b.held.val with
  | nil => simp
  | cons g gs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    congr 1
    cases q <;> simp [target, emit, force, power, reaction, fluid, Contribution.real,
      discount, (negated_spec _).2] <;> ring

theorem size (q : Quantity) : (b.terms q).length ≤ 2^65 := by
  have eq : (b.terms q).length = 2 * b.held.val.length := by
    unfold terms
    induction b.held.val with
    | nil => simp
    | cons g gs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      have pair : (b.emit q g).length = 2 := by cases q <;> rfl
      omega
  have bounded : b.held.val.length ≤ Usize.max := b.held.property
  have word : Usize.max ≤ 2^64 := by
    rw [Usize.max, Usize.numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  omega

theorem passive (rest : ∀ g ∈ b.held.val, realValue g.velocity = 0) : b.measure .power ≤ 0 := by
  have each : ∀ g ∈ b.held.val, b.target .power g ≤ 0 := by
    intro g hg
    obtain ⟨loss, eq⟩ := b.dissipation g hg
    rw [rest g hg, mul_zero, add_zero] at eq
    exact eq.trans_le (neg_nonpos.mpr loss)
  clear rest
  unfold measure
  generalize b.held.val = xs at each ⊢
  induction xs with
  | nil => simp
  | cons g gs ih =>
    rw [List.map_cons, List.sum_cons]
    exact add_nonpos (each g (by simp)) (ih (fun f hf => each f (List.mem_cons_of_mem _ hf)))

end Block

def visits (q : Quantity) (blocks : List Block) := blocks.flatMap (·.terms q)

def reduce (q : Quantity) : List Block → List Contribution → Result (List Contribution)
  | [], seed => ok seed
  | b :: bs, seed => do
    let next ← b.run q seed
    reduce q bs next

theorem captured (q : Quantity) (blocks : List Block) (seed : List Contribution) :
    reduce q blocks seed = ok (seed ++ visits q blocks) := by
  induction blocks generalizing seed with
  | nil => simp [reduce, visits]
  | cons b bs ih => simp only [reduce, Block.captured, bind_tc_ok, ih, visits,
      List.flatMap_cons, List.append_assoc]

/-- One component for reaction, one row for a row readout, or all components for work.
The multipliers select volume and one, span and one, or span and volume. -/
theorem diagnostic (q : Quantity) (blocks : List Block) (dim : blocks.length ≤ 3)
    (a b : U64) (ha : exponent a < 2047) (hb : exponent b < 2047) :
    ∃ xs, reduce q blocks [] = ok xs ∧ ∀ p, Reduces xs p →
      Report.SameScaled (serialPlan xs).run p.run a b 1#u32 (blocks.map (·.measure q)).sum := by
  have ready : finite (visits q blocks) := by
    intro t ht
    obtain ⟨g, _, mem⟩ := List.mem_flatMap.mp ht
    exact g.ready q t mem
  have bound : (visits q blocks).length ≤ blocks.length * 2^65 := by
    clear dim ready
    induction blocks with
    | nil => simp [visits]
    | cons g gs ih =>
      rw [visits, List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
        Nat.add_comm _ (2^65)]
      exact Nat.add_le_add (g.size q) ih
  have value : ((visits q blocks).map Contribution.real).sum = (blocks.map (·.measure q)).sum := by
    clear dim ready bound
    induction blocks with
    | nil => simp [visits]
    | cons g gs ih =>
      simp only [visits, List.flatMap_cons, List.map_append, List.sum_append, Block.value,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
  refine ⟨visits q blocks, by simpa only [List.nil_append] using captured q blocks [], ?_⟩
  intro p proof
  rw [← value]
  exact (Reduces.serial _).report proof ready (by omega) a b ha hb

end
/-- info: 'Navier.DragCapture.diagnostic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diagnostic

end Navier.DragCapture
