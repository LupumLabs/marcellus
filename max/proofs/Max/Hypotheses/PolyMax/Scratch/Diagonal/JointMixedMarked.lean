import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedAngle
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedKept

/-! # Pay only one unrestricted arrival at a marked position

A second arrival from a specified list forces a personal exclusion
of a label in that list. The list used below consists of all roots
of weight at most 7/8. Its size can be much smaller than the sample.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMarked

open Electrostatics Level RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed RayDirection RayReached JointMixedRoot
open JointMixedAccount JointMixedArrival JointMixedWeight JointMixedIntegral
open JointPolynomialCrowd JointPolynomialPrice JointMixedCost JointTailDebit
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ} {S : Set Space} {y : Space} {a : Plane}

def personal (s : Sample p q 0 z) (T : Finset (Fin m)) (i : Fin m) :=
  if i ∈ T then hidden s (bits n) (bits n) i else ∅

def flagged (s : Sample p q 0 z) (T : Finset (Fin m)) :=
  marked s (JointTailMass.cover (personal s T))

theorem full (s : Sample p q 0 z) :
    flagged s Finset.univ = marked s (JointTailMass.cover (hidden s (bits n) (bits n))) := by
  have eq : personal s Finset.univ = hidden s (bits n) (bits n) := by
    funext i
    simp [personal]
  rw [flagged,eq]

theorem measured (s : Sample p q 0 z) (T : Finset (Fin m)) : MeasurableSet (flagged s T) :=
  JointTailNamed.measured s fun _ => measurableSet_toMeasurable ..

theorem price [NeZero n] (hn : 4096 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (T : Finset (Fin m)) (sub : S ⊆ ends s) :
    200 * (linear n:ℝ≥0∞) * RayApart.charge p q (S ∩ flagged s T) ≤ 693*T.card := by
  have hk : 12 ≤ bits n := Nat.le_log_of_pow_le (by decide) hn
  have le := JointTailMass.bound hp hq (sub.trans (RayReached.sub s)) s (personal s T)
  refine (mul_le_mul_right le (200*(linear n:ℝ≥0∞))).trans ?_
  rw [Finset.mul_sum]
  have each (i : Fin m) (_ : i ∈ Finset.univ) :
      200 * (linear n:ℝ≥0∞) * volume (personal s T i) ≤ if i ∈ T then 693 else 0 := by
    by_cases h : i ∈ T
    · rw [personal,if_pos h,if_pos h,linear,Nat.cast_pow,Nat.cast_ofNat]
      exact JointMixedAngle.price s hk _ i
    simp [personal,h]
  exact (Finset.sum_le_sum each).trans_eq (by simp [mul_comm])

theorem double (s : Sample p q 0 z) (T : Finset (Fin m)) (hy : y ∈ ends s)
    (eq : bearing p q y = a) (good : Good p q (dir a)) (mark : y ∈ flagged s Finset.univ)
    (two : 2 ≤ (T.filter fun j => y ∈ trace p q S (z j)).card) : y ∈ flagged s T := by
  have inc : (T.filter fun j => y ∈ trace p q S (z j)) ⊆ arrivals s y := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.2⟩
  have same := Finset.eq_of_subset_of_card_le inc ((JointMixedArrival.two s hy eq good).trans two)
  obtain ⟨j,arr,pos⟩ := mark
  have ins : j ∈ T := (Finset.mem_filter.mp (same.symm ▸
    (show j ∈ arrivals s y from Finset.mem_filter.mpr ⟨Finset.mem_univ _,arr⟩))).1
  exact ⟨j,arr,by simpa [JointTailMass.cover,personal,ins] using pos⟩

theorem limited [NeZero n] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (T : Finset (Fin m)) (sub : S ⊆ ends s) (ms : MeasurableSet S)
    (all : S ⊆ flagged s Finset.univ) :
    named s S T ≤ RayApart.charge p q S + RayApart.charge p q (S ∩ flagged s T) := by
  let U : Bool → Set Space := fun b => if b then S ∩ flagged s T else S
  have inc : ∀ b ∈ Finset.univ, U b ⊆ S := by
    rintro (_|_) _ <;> simp [U]
  have meas : ∀ b ∈ Finset.univ, MeasurableSet (U b) := by
    rintro (_|_) _ <;> first | exact ms | exact ms.inter (measured s T)
  obtain ⟨A⟩ := RayReached.charts hp hq 0 s
  obtain ⟨B⟩ := RayAtlas.exists_atlas hp hq 0
  let V := fun i => trace p q S (z i)
  have into : ∀ i ∈ T, V i ⊆ S := fun _ _ _ h => h.1
  have dom := sub.trans (RayReached.sub s)
  rw [show RayApart.charge p q S + RayApart.charge p q (S ∩ flagged s T) =
      ∑ b : Bool, RayApart.charge p q (U b) by simp [U,add_comm],
    ← identity (trim A sub ms) dom inc meas,named,
    ← identity (V := V) (trim A sub ms) dom into (fun i _ => JointMixedAccount.measured s ms i)]
  apply lintegral_mono_ae
  filter_upwards [RayPanels.generic B] with a good
  apply mul_le_mul_left
  apply ENNReal.tsum_le_tsum
  intro y
  have ys := y.property.1
  have ey : bearing p q y.val = a := y.property.2
  have short : T.filter (fun i => y.val ∈ V i) ⊆ arrivals s y.val := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.2⟩
  have le := (Finset.card_le_card short).trans (two s (sub ys) ey good)
  apply Nat.cast_le.mpr
  by_cases big : 2 ≤ overlap T V y.val
  · have h := double (S := S) s T (sub ys) ey good (all ys) big
    have eq : Finset.univ.filter (fun b => y.val ∈ U b) = Finset.univ := by
      ext b
      cases b <;> simp [U,ys,h]
    simpa only [overlap,eq,Finset.card_univ,Fintype.card_bool] using le
  have one : 1 ≤ overlap Finset.univ U y.val :=
    Finset.card_pos.mpr ⟨false,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ys⟩⟩
  exact le_trans (Nat.le_of_lt_succ (lt_of_not_ge big)) one

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMarked
