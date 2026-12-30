import Navier.DragCapture.Nearest

/-! Both branches of the existing drag ceiling now start at the held-face scan. -/

namespace Navier.DragCapture

open Aeneas Aeneas.Std Result WP
open Navier.ExactSumCapture (realValue)
open Navier.StepReciprocalCapture (seconds infinity bit)
open Navier.SourceProofs.Word (exponent)
open Navier.SourceProofs.Arithmetic.FiniteDecoding (unsigned unsigned_value)
open Navier.StepEnvelopeCapture hiding exponent

set_option autoImplicit false
noncomputable section

/-- Decode the rate and, when finite, the magnitude of the applied pull. -/
structure Input (field : Slice U64) (f : Face) (x : Pull) : Prop where
  target : x.target = f.velocity
  fluid : x.fluid = speed field f
  decodeRate : decode (unsigned f.rate) = ok (.finite x.rate)
  rate : x.rate.value = realValue f.rate
  applied : if exponent (pull field f) < 2047 then
      ∃ m, x.applied = some m ∧ decode (unsigned (pull field f)) = ok m.stored ∧
        m.value = seconds (unsigned (pull field f))
    else x.applied = none

namespace Block

variable (b : Block)

theorem input (f : Face) (mem : f ∈ b.held.val) : ∃ x, Input b.field f x := by
  obtain ⟨k, v, u, pos⟩ := b.valid f mem
  have val : seconds (unsigned f.rate) = realValue f.rate :=
    (absolute_eq _).trans (abs_of_pos pos)
  have nz : (unsigned f.rate).val ≠ 0 := by
    intro eq
    have zero : unsigned f.rate = 0#u64 := UScalar.eq_of_val_eq eq
    rw [← val, zero, seconds, show Navier.SourceProofs.Word.magnitude 0#u64 = 0 by decide] at pos
    simp at pos
  obtain ⟨rate, call, eq⟩ := positive _ nz (live k)
  by_cases finite : exponent (pull b.field f) < 2047
  · obtain ⟨m, load, value⟩ := magnitude _ (live finite)
    refine ⟨⟨rate, _, _, v, u, some m⟩, rfl, rfl, call, eq.trans val, ?_⟩
    rw [if_pos finite]
    exact ⟨m, rfl, load, value⟩
  · refine ⟨⟨rate, _, _, v, u, none⟩, rfl, rfl, call, eq.trans val, ?_⟩
    rw [if_neg finite]

def inputs : List Pull := b.held.val.attach.map fun f => (b.input f.val f.property).choose

theorem member {x : Pull} (mem : x ∈ b.inputs) :
    ∃ f ∈ b.held.val, Input b.field f x := by
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp mem
  exact ⟨_, f.property, (b.input _ f.property).choose_spec⟩

theorem reported {p : U64} (caught : PeakCapture.Capped (b.held.val.map (pull b.field)) p)
    (room : p.val + 2 < infinity) (x : Pull) (mem : x ∈ b.inputs) : Pull.Reported p x := by
  obtain ⟨f, hf, data⟩ := b.member mem
  have finite : exponent p < 2047 := by
    rw [ExactRoundCapture.finite_iff, caught.bits.2]
    exact (Nat.le_add_right _ _).trans_lt room
  have hit := List.mem_map_of_mem (f := pull b.field) hf
  have good := caught.finite.mp finite _ hit
  have applied := data.applied
  rw [if_pos good] at applied
  obtain ⟨m, observed, _, value⟩ := applied
  obtain ⟨sub, mul⟩ := nearest_pull b f hf good
  refine ⟨unsigned (ExactRoundCapture.Op.sub.word f.velocity (speed b.field f)),
    _, m, observed, value, ?_, ?_, ?_⟩
  · rw [data.target, data.fluid]
    exact sub
  · rw [data.rate]
    exact mul
  · rw [unsigned_value]
    exact (caught.largest finite).upper _ hit

/-- A small peak, a nonfinite pull or insufficient headroom for two
successors goes through the verified full rescan. -/
theorem envelope (h : Hints) (spacing : Positive) :
    ∃ p, peak b.held b.field = ok p ∧
      dragChange h p b.inputs spacing
        ⦃ y => Covers y (Real.sqrt (Pull.peak b.inputs / spacing.value)) ⦄ := by
  obtain ⟨p, run, correct⟩ := spec_imp_exists (peak_spec b.fits)
  exact ⟨p, run, drag_change h p b.inputs spacing (fun _ room => b.reported correct room)⟩

end Block
end
/-- info: 'Navier.DragCapture.Block.envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Block.envelope

end Navier.DragCapture
