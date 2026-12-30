import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailCensus
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailMass
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakUse

/-! # The unpaid integral on the original reached set

Separate regular entry from the unpaid multiplicity at exactly the
same depth. One field, one finite sample and every arriving index are
kept throughout. On the residual set no arriving index has the stated
inverse gain. Each has a checked comparison along its entire lift.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailSlice

open Electrostatics Level RaySurface RayAngle RayAtlas RayIntegral RayReached
open JointWeakFloor JointWeakUse JointWeakEntry JointTailNamed JointTailMass JointTailCensus
open Resolution.SplitScale JointBitBudget Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {τ : ℝ} {z : Fin m → Space} {x : Space} {M : Menu n}

def tail (s : Sample p q 0 z) (d : ℕ) :=
  RaySlopeResidual.severe p q (2^d) (ends s)

def marks (_s : Sample p q 0 z) (τ : ℝ) (d : ℕ) (j : Fin m) :=
  exposed p q τ d (z j)

def paid (s : Sample p q 0 z) (τ : ℝ) (d : ℕ) :=
  tail s d ∩ marked s (cover (marks s τ d))

def core (s : Sample p q 0 z) (τ : ℝ) (d : ℕ) :=
  remaining s (marks s τ d) (tail s d)

def unpaid (s : Sample p q 0 z) (τ : ℝ) (d : ℕ) :=
  RayApart.charge p q (core s τ d)

theorem charts (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (d : ℕ) : Nonempty (Atlas (core s τ d)) := by
  obtain ⟨A⟩ := RayReached.charts hp hq 0 s
  exact ⟨trim A (sdiff_subset.trans inter_subset_left)
    (JointTailMass.measured s _ (RaySlopeResidual.measurable _ _ _
      (RayReached.measurable hp hq s)))⟩

theorem split (hn : 2 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (d : ℕ) :
    JointCoulomb.rest s d = unpaid s τ d + RayApart.charge p q (paid s τ d) ∧
      RayApart.charge p q (paid s τ d) ≤ (JointWeakArea.budget n d : ℝ≥0∞) := by
  obtain ⟨A⟩ := RayReached.charts hp hq 0 s
  have sub : tail s d ⊆ Domain p q := inter_subset_left.trans (RayReached.sub s)
  have ms : MeasurableSet (tail s d) :=
    RaySlopeResidual.measurable _ _ _ (RayReached.measurable hp hq s)
  exact ⟨JointTailMass.split s (marks s τ d) sub (trim A inter_subset_left ms),
    (bound hp hq sub s (marks s τ d)).trans (fee hn h s d)⟩

theorem survives (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (h : Floor p q τ)
    (s : Sample p q 0 z) (hd : 32 ≤ d) (valid : Valid p q d M) (mem : x ∈ core s τ d) :
    x ∈ tail s d ∧ (∃ j, arrives s j x) ∧
      ∀ j, arrives s j x →
        ¬Gain p q (z j) (inverseBits d) ∧ Protected p q τ d M (bearing p q x) (z j) ∧
        ∃ k, Checked p q τ d M k x := by
  have pos := (RayReached.sub s mem.1.1).2
  have sq := mem.1.2.1
  refine ⟨mem.1,((RayReached.iff s).mp mem.1.1).2,?_⟩
  intro j r
  have miss := skip s (marks s τ d) mem r
  have all := protect hp hq h.pos valid sq miss
  refine ⟨fun g => miss ?_,all,(all _ pos rfl _ _).2 r⟩
  unfold marks
  rwa [RayShiftCross.entire h (Level.zero_iff.mp (s.reg j)) g (high hd)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailSlice
