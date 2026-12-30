import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPlain

/-! # Losses of a specified set of labels

The full sample pays for one arrival at each angular exclusion.
Any extra loss to a specified list is paid for by that list's own
angular exclusions. No personal covers or sparse tests are recomputed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPortion

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open JointMixedRoot JointMixedOverlap
open JointMixedAccount
open JointPolynomialPrice JointTailRoster JointWeakFloor JointTailSlice RayPartition
open JointMixedCost JointMixedPlain JointMixedMarked
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ}


def short (s : Sample p q 0 z) (τ : ℝ) (T : Finset (Fin m)) :=
  ∑ i ∈ T, (1 - JointMixedRoot.weight s τ (z i))

theorem full (s : Sample p q 0 z) (τ : ℝ) :
    short s τ Finset.univ = JointMixedDeficit.deficit s τ := by
  rw [JointMixedDeficit.deficit,rows,Finset.sum_image s.inj.injOn]
  rfl

theorem split (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (T : Finset (Fin m)) {S U : Set Space}
    (outer : S ⊆ ends s) (ms : MeasurableSet S) (inner : U ⊆ S) (mt : MeasurableSet U) :
    named s S T = named s (S \ U) T + named s U T := by
  obtain ⟨A⟩ := RayReached.charts hp hq 0 s
  unfold named
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let X := trace p q S (z i)
  let Y := trace p q U (z i)
  have sub : X ⊆ S := fun _ h => h.1
  let B := trim A (sub.trans outer) (JointMixedAccount.measured s ms i)
  have dom := sub.trans (outer.trans (RayReached.sub s))
  have inc : Y ⊆ X := fun _ h => ⟨inner h.1,h.2⟩
  have eq : X \ Y = trace p q (S \ U) (z i) := by
    ext y
    exact ⟨fun h => ⟨⟨h.1.1,fun hy => h.2 ⟨hy,h.1.2⟩⟩,h.1.2⟩,
      fun h => ⟨⟨h.1.1,h.2⟩,fun hy => h.1.2 hy.1⟩⟩
  rw [RayApart.charge,angular B dom RayBudget.measurable,
    RayApart.split B dom inc (JointMixedAccount.measured s mt i),eq]

theorem unit (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (i : Fin m) :
    RayApart.charge p q (trace p q (ends s) (z i)) ≤ 1 := by
  let u : Fin 1 → Space := fun _ => z i
  have a : Sample p q 0 u := ⟨fun _ _ _ => Subsingleton.elim ..,fun _ => s.reg i⟩
  have sub : trace p q (ends s) (z i) ⊆ ends a := fun _ hy =>
    (RayReached.iff a).mpr ⟨RayReached.sub s hy.1,0,hy.2⟩
  apply (RayApart.mono p q sub).trans
  obtain ⟨A⟩ := RayReached.charts hp hq 0 a
  rw [RayApart.charge,angular A (RayReached.sub a) RayBudget.measurable]
  simpa using (RayFinite.actual hp hq 0 a A).1

theorem partial_charge (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (T : Finset (Fin m)) :
    (T.card:ℝ≥0∞) ≤ n + named s (ends s) T := by
  let U := Finset.univ \ T
  have eq : named s (ends s) Finset.univ = named s (ends s) U + named s (ends s) T :=
    (Finset.sum_sdiff (Finset.subset_univ T)).symm
  have le : named s (ends s) U ≤ U.card :=
    (Finset.sum_le_sum fun i (_ : i ∈ U) => unit hp hq s i).trans_eq (by simp)
  have card : T.card + U.card = m := by
    rw [add_comm,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)]
    simp
  apply ENNReal.le_of_add_le_add_right (ENNReal.natCast_ne_top U.card)
  rw [← Nat.cast_add,card]
  apply (JointMixedFull.charge hp hq s).trans
  rw [eq,add_comm (named s (ends s) U),← add_assoc]
  exact add_le_add le_rfl le

theorem bound (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (T : Finset (Fin m)) :
    short s τ T ≤ n + named s (removed s τ) T := by
  have eq : short s τ T + named s (remaining s τ) T = T.card := by
    rw [short,named,← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ T, (1:ℝ≥0∞) := Finset.sum_congr rfl fun i _ =>
        tsub_add_cancel_of_le
          (JointMixedRoot.one hp hq s τ (Finset.mem_image_of_mem z (Finset.mem_univ i)))
      _ = _ := by simp
  have small : named s (remaining s τ) T ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (le_add_self.trans_eq eq)
  apply ENNReal.le_of_add_le_add_right small
  rw [eq,add_assoc,removed,← split hp hq s T Subset.rfl (RayReached.measurable hp hq s)
    (JointMixedOverlap.subset s τ) (JointMixedOverlap.measured hp hq s τ)]
  exact partial_charge hp hq s T

theorem priced (hn : 4096 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (T : Finset (Fin m)) :
    200 * (linear n:ℝ≥0∞) * short s τ T ≤
      200 * (linear n:ℝ≥0∞) * JointMixedCost.cost s + 693*m + 693*T.card := by
  have sub : removed s τ ⊆ ends s := sdiff_subset
  have inc := included s τ
  have ms := JointMixedCost.measured hp hq s τ
  have mt := JointMixedPlain.measured hp hq s τ
  have all := JointMixedPlain.all s τ
  have per := JointMixedMarked.price hn hp hq s T (inc.trans sub)
  have top := JointMixedMarked.price hn hp hq s Finset.univ (inc.trans sub)
  rw [inter_eq_left.mpr all,Finset.card_univ,Fintype.card_fin] at top
  have b := bound hp hq s τ T
  rw [split hp hq s T sub ms inc mt,← add_assoc] at b
  have rem := JointMixedAccount.upper (T := T) hp hq s (ms.diff mt)
    (sdiff_subset.trans sub) (ms.diff mt) (fun _ _ _ hy => hy.1)
  have lo := (add_le_add le_rfl rem).trans (JointMixedPlain.priced (by omega) hp hq h s)
  have hi := limited hp hq s T (inc.trans sub) mt all
  apply (mul_le_mul_right (b.trans (add_le_add lo hi)) _).trans
  rw [← add_assoc,mul_add,mul_add]
  exact add_le_add (add_le_add le_rfl top) per

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPortion
