import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedAccount

/-! # From the sender census back to the original roots

At one remaining endpoint each sender can be charged to one or two
different roots on ordinary bearings. The same physical position is
never multiplied by its number of chart descriptions.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedColumn

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open JointMixedRoot JointMixedOverlap
open JointMixedAccount
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space}

def stopped (_s : Sample p q 0 z) (i j : Fin n) :=
  Finset.univ.filter fun a => stopsAt p q i j (z a)

theorem column (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (i j : Fin n) :
    amount s τ i j ≤ named s (remaining s τ) (stopped s i j) ∧
      named s (remaining s τ) (stopped s i j) ≤ 2 * amount s τ i j := by
  have ms := JointMixedOverlap.measured hp hq s τ
  have sub := JointMixedOverlap.subset s τ
  constructor
  · apply lower hp hq s sub ms (fun _ h => h.1)
    rintro _ ⟨_,a,arr,hit⟩ _
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩,arr⟩
  exact JointMixedAccount.upper hp hq s ms (fun _ h => sub h.1) (joint hp hq s τ i j)
    (fun a ha _ hy => ⟨hy.1,a,hy.2,(Finset.mem_filter.mp ha).2⟩)

theorem exchange (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) :
    JointMixedRoot.weighted s τ j =
      ∑ i ∈ senders j, named s (remaining s τ) (stopped s i j) := by
  rw [JointMixedRoot.weighted,rows,Finset.sum_image s.inj.injOn]
  simp only [named,stopped,Finset.sum_filter]
  rw [Finset.sum_comm (s := senders j)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rfl

theorem sandwich (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {w : Fin (maxCount n) → Space} (s : Sample p q 0 w) (τ : ℝ) (j : Fin n) :
    bill s τ j ≤ JointMixedRoot.weighted s τ j ∧
      JointMixedRoot.weighted s τ j ≤ 2 * bill s τ j := by
  rw [exchange,bill,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (column hp hq s τ i j).1,
    Finset.sum_le_sum fun i _ => (column hp hq s τ i j).2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedColumn
