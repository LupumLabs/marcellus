import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionEnvelope
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailSparse

/-! # One angular debit across all successful depths

Price every bearing of every original start in the depth-independent
inventory. Count a physical endpoint once, even when several of these
starts arrive there. The remaining set keeps every original arrival
at an unpaid endpoint. The split works on any measurable part of the core.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionArea

open Electrostatics Level RaySurface RayIntegral RayAngle RayAtlas
open RayPruneSectionInterval RayPruneSectionRoster RayPruneSectionEnvelope
open JointTailNamed JointTailMass JointTailSlice Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m M d a : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {j : Fin m} {i l : Fin n} {τ : ℝ} {S : Set Space} {y : Space}

def directions (s : Sample p q 0 z) (a : ℕ) (j : Fin m) :=
  {v ∈ RayBudget.square | j ∈ labels s a}

def residual (s : Sample p q 0 z) (a : ℕ) (S : Set Space) :=
  remaining s (directions s a) S

def charge (s : Sample p q 0 z) (a : ℕ) (S : Set Space) :=
  S ∩ marked s (cover (directions s a))

theorem debit (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (sub : S ⊆ core s τ d) (ms : MeasurableSet S) (a : ℕ) :
    RayApart.charge p q S = RayApart.charge p q (residual s a S) +
      RayApart.charge p q (charge s a S) ∧
      RayApart.charge p q (charge s a S) ≤ ↑(n^2 * (4*(6*a+2)) : ℕ) := by
  have dom : S ⊆ Domain p q := fun _ hy => RayReached.sub s (sub hy).1.1
  obtain ⟨A⟩ := charts hp hq s τ d
  refine ⟨JointTailMass.split s _ dom (trim A sub ms),?_⟩
  apply (JointTailMass.bound hp hq dom s (directions s a)).trans
  have eq (j) : volume (directions s a j) = if j ∈ labels s a then 1 else 0 := by
    by_cases hj : j ∈ labels s a <;> simp [directions,hj,JointWeakEvery.unit]
  simp_rw [eq]
  simpa using (Nat.cast_le.mpr (total s a) :
    ((labels s a).card : ℝ≥0∞) ≤ ↑(n^2 * (4*(6*a+2)) : ℕ))

theorem cubic (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (sub : S ⊆ core s τ d) (ms : MeasurableSet S) :
    RayApart.charge p q (charge s (2^(Nat.log 2 n)) S) ≤ ↑(32*n^3 : ℕ) := by
  apply (debit hp hq s sub ms _).2.trans
  apply Nat.cast_le.mpr
  have small : 4*(6*2^(Nat.log 2 n)+2) ≤ 32*n := by
    have hn := NeZero.pos n
    have low := Nat.pow_log_le_self 2 (NeZero.ne n)
    omega
  exact (Nat.mul_le_mul_left _ small).trans_eq (by ring)

theorem numerous (s : Sample p q 0 z) (sub : S ⊆ core s τ d) (miss : y ∈ residual s a S)
    (arr : arrives s j y) (pos : dist (z j) (p i) ∈
      Icc (left p q i l M) (right p i l M)) :
    4*(6*a+2) < (JointTailRoster.roster z (shell p q i l M)).card := by
  apply lt_of_not_ge
  intro h
  exact skip s _ miss arr ⟨(sub miss.1).1.2.1,member s pos h⟩

theorem blind (s : Sample p q 0 z) (sub : S ⊆ core s τ d) (miss : y ∈ residual s a S)
    (arr : arrives s j y) (pos : dist (z j) (p i) ∈
      Icc (left p q i l M) (right p i l M)) :
    ¬ Seen p q i l M a :=
  fun seen => (numerous s sub miss arr pos).not_ge (one s seen)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionArea
