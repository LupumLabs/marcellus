import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMarked

/-! # Separate the personal angular exclusions from the polynomial fee

The terminals dropped for a personal angle are a measurable subset of
the original removed terminals. Cancel their actual charge before
estimating the losses on a chosen subset of the starting labels.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPlain

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open JointMixedRoot JointMixedOverlap
open JointMixedAccount
open JointPolynomialPrice JointTailRoster JointWeakFloor JointTailSlice RayPartition
open JointMixedCost JointMixedMarked
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ}

def angles (s : Sample p q 0 z) (τ : ℝ) :=
  JointTailDebit.angular s τ (linear n) (bits n) (bits n)

theorem included (s : Sample p q 0 z) (τ : ℝ) : angles s τ ⊆ removed s τ :=
  fun _ hz => ⟨hz.1.1.1.1,fun hh => hh.1.1.2 hz.2⟩

theorem all (s : Sample p q 0 z) (τ : ℝ) : angles s τ ⊆ flagged s Finset.univ := by
  rw [JointMixedMarked.full]
  exact inter_subset_right

theorem measured (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) : MeasurableSet (angles s τ) := by
  unfold angles JointTailDebit.angular
  rw [← JointMixedMarked.full]
  exact (JointTailGrid.measured hp hq s τ _ _ _).inter (JointMixedMarked.measured _ _)

theorem priced (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) :
    (n:ℝ≥0∞) + 2 * RayApart.charge p q (removed s τ \ angles s τ) ≤ cost s := by
  let d := linear n
  let t := bits n
  let E := removed s τ
  have ms := JointMixedCost.measured hp hq s τ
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
  obtain ⟨sep,_,plane⟩ := JointTailDebit.split hp hq s τ d t ht
  have due : JointTailDebit.due s τ d t t ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.natCast_ne_top m) ((RayApart.mono p q
      (show JointTailDebit.residue s τ d t t ⊆ tail s d from fun _ h => h.1.1.1)).trans
      (JointCoulomb.actual hp hq s d).1)
  rw [JointTailPrice.split hp hq s,add_assoc] at sep
  have eq' : RayApart.charge p q E = RayApart.charge p q (E \ angles s τ) +
      RayApart.charge p q (angles s τ) := by
    let B := trim A sub ms
    have dom := sub.trans (RayReached.sub s)
    rw [RayApart.charge,angular B dom RayBudget.measurable,
      RayApart.split B dom (included s τ) (measured hp hq s τ)]
  have fin : RayApart.charge p q (angles s τ) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) ((RayApart.mono p q
      (show angles s τ ⊆ tail s d from fun _ h => h.1.1.1)).trans
      (JointCoulomb.actual hp hq s d).1)
  rw [eq',(ENNReal.add_right_inj due).mp sep] at bound
  apply ENNReal.le_of_add_le_add_right
    (ENNReal.mul_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ∞) fin)
  rw [add_assoc,← mul_add]
  apply (add_le_add le_rfl (mul_le_mul_right bound 2)).trans
  apply (add_le_add le_rfl (mul_le_mul_right (add_le_add le_rfl
    (add_le_add le_rfl (add_le_add (add_le_add le_rfl plane) le_rfl))) 2)).trans_eq
  unfold JointMixedCost.cost JointTailCrowd.cost JointTailFee.loss angles d t
  push_cast
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPlain
