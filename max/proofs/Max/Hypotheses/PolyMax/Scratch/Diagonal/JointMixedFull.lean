import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedAccount

/-! # At most n units of initial angular weight can miss all terminals

Follow the named roots up to an exact high-field slice separately
on each bearing. Every start that fails to get there contributes a
unit to its own arrival count. Joint arrivals count for both roots
in this statement, before any price for removed positions.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedFull

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open JointMixedRoot JointMixedOverlap
open JointMixedAccount
open RayPartition LevelPeak RayZero RayCount RayEnd
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}

theorem pointwise (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (a : Plane) :
    (m : ℝ≥0∞) ≤ n + ∑ i, number (trace p q (ends s) (z i)) (bearing p q) a := by
  let c := dir a
  have hc : c ≠ 0 := RayAngle.live a
  obtain ⟨R,⟨w,e,_⟩,pos⟩ := ((RayHigh.eventual hp hq hc).and (eventually_gt_atTop 0)).exists
  have finish : Exact p q (RayDirection.path c R 1) w := by rwa [RayDirection.final]
  have ok : LevelGeneric.Good p q (RayDirection.path c R 1) := by
    intro y off val
    obtain ⟨i,rfl⟩ := finish.all y off val
    exact finish.reg i
  let v := RayDirection.path c R
  let b := RayDirection.sample c R s
  let T := RayZero.events v b
  have ct := (RayDirection.line hc pos).cont
  have base : m ≤ n + T.card := RayZero.count hp hq ct (RayDirection.live hc pos) b finish
  have hit (i) (hi : i ∈ T) :
      (1:ℝ≥0∞) ≤ number (trace p q (ends s) (z i)) (bearing p q) a := by
    obtain ⟨t,y,h⟩ := (Finset.mem_filter.mp hi).2
    have ht := RayTerminal.inside ct rfl ok h
    have both := (RayReached.fiber s).mpr
      (show Accessible (dir a) s y from ⟨R,pos,i,t,ht,h⟩)
    have val : 1 ≤ (trace p q (ends s) (z i) ∩ bearing p q ⁻¹' {a}).encard :=
      Set.one_le_encard_iff_nonempty.mpr
        ⟨y,⟨both.1,RayScale.normalized s i ht.1 h⟩,both.2⟩
    simpa only [number,ENat.toENNReal_one] using ENat.toENNReal_mono val
  apply (show (m : ℝ≥0∞) ≤ n + T.card by exact_mod_cast base).trans
  apply add_le_add le_rfl
  apply le_trans _ (Finset.sum_le_sum_of_subset (Finset.subset_univ T))
  simpa using Finset.sum_le_sum hit

theorem charge [NeZero n] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) : (m : ℝ≥0∞) ≤ n + named s (ends s) Finset.univ := by
  obtain ⟨A⟩ := RayReached.charts hp hq 0 s
  let V := fun i => trace p q (ends s) (z i)
  have sub : ∀ i ∈ Finset.univ, V i ⊆ ends s := fun _ _ _ h => h.1
  rw [named,← JointMixedIntegral.identity A (RayReached.sub s) sub
    (fun i _ => JointMixedAccount.measured s (RayReached.measurable hp hq s) i)]
  unfold JointMixedIntegral.value
  have scalar (k : ℕ) : (∫⁻ a, (k:ℝ≥0∞) * RayBudget.window a) = k := by
    rw [lintegral_const_mul _ RayBudget.measurable,RayBudget.unit,mul_one]
  rw [← scalar m,← scalar n,← lintegral_add_left (measurable_const.mul RayBudget.measurable)]
  apply lintegral_mono
  intro a
  dsimp only
  rw [JointMixedWeight.sum _ _ _ sub,← add_mul]
  exact mul_le_mul_left (pointwise hp hq s a) _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedFull
