import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedAccount

/-! # Cost of the entire removed part on the original linear-depth sample

Apply the existing budgets to the complement of the final remainder.
It is important to retain the personal covers and component sizes of
the original sample when restricting the integral.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCost

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open JointMixedRoot JointMixedOverlap
open JointMixedAccount
open JointPolynomialPrice JointTailRoster JointWeakFloor JointTailSlice RayPartition
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ}

def removed (s : Sample p q 0 z) (τ : ℝ) := ends s \ remaining s τ

def cost (s : Sample p q 0 z) :=
  JointTailCrowd.cost n (linear n) (bits n) (light s (level n) (rooms n)).card

theorem measured (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) : MeasurableSet (removed s τ) :=
  (RayReached.measurable hp hq s).diff (JointMixedOverlap.measured hp hq s τ)

theorem priced (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) :
    (linear n : ℝ≥0∞) * (n + 2 * RayApart.charge p q (removed s τ)) ≤
      32*m + linear n * cost s := by
  let d := linear n
  let t := bits n
  let E := removed s τ
  have ms := measured hp hq s τ
  have sub : E ⊆ ends s := sdiff_subset
  obtain ⟨A⟩ := RayReached.charts hp hq 0 s
  have low := JointCoulomb.remove hp hq (sub.trans (RayReached.sub s)) (trim A sub ms) d
  have eq : RaySlopeResidual.severe p q (2^d) E = tail s d ∩ E := by
    ext y
    exact ⟨fun hy => ⟨⟨sub hy.1,hy.2⟩,hy.1⟩,fun hy => ⟨hy.2,hy.1.2⟩⟩
  rw [eq] at low
  have rest := JointMixedRestrict.debit (by omega : 2 ≤ n) hp hq h s ms d t (level n) (rooms n)
  have none : JointTailCrowd.left s τ d t (level n) (rooms n) ∩ removed s τ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hy => hy.2.2 hy.1
  rw [none,show RayApart.charge p q ∅ = 0 by simp [RayApart.charge,number],add_zero] at rest
  have bound := low.trans (add_le_add le_rfl rest)
  have ht : 3 ≤ t := le_trans (by decide) (room hn).1
  have angle := JointTailPrice.total hp hq s τ d t ht
  have high : (d : ℝ≥0∞) * JointTailPrice.amount s τ d t t ≤
      16*m + d * JointTailGrid.bill n t t := by
    simpa only [d,linear,t,bits,Nat.cast_pow,Nat.cast_ofNat] using angle
  apply (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right bound 2)) _).trans
  calc
    _ = 2 * ((d : ℝ≥0∞) * JointTailPrice.amount s τ d t t) +
        d * JointTailFee.loss n d +
        2*d*(↑(4*n^2 : ℕ) + ((light s (level n) (rooms n)).card : ℝ≥0∞)) := by
      unfold JointTailFee.loss d
      push_cast
      ring
    _ ≤ 2 * (16*m + (d:ℝ≥0∞) * JointTailGrid.bill n t t) + d * JointTailFee.loss n d +
        2*d*(↑(4*n^2 : ℕ) + ((light s (level n) (rooms n)).card : ℝ≥0∞)) :=
      add_le_add (add_le_add (mul_le_mul_right high _) le_rfl) le_rfl
    _ = _ := by unfold cost JointTailCrowd.cost d t; push_cast; ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCost
