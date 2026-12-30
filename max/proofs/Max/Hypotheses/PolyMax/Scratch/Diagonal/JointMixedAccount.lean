import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRoot

/-! # Charge observations to original roots with multiplicity one or two

The comparison is made before integrating, on the complement of the
null exceptional bearings given by the atlas theorem. Multiple positions
on the same bearing contribute separately.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedAccount

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open JointMixedRoot JointMixedOverlap
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {S U : Set Space} {T : Finset (Fin m)}

def named (_s : Sample p q 0 z) (S : Set Space) (T : Finset (Fin m)) :=
  ∑ a ∈ T, RayApart.charge p q (trace p q S (z a))

omit [NeZero n] in
theorem measured (s : Sample p q 0 z) (ms : MeasurableSet S) (a : Fin m) :
    MeasurableSet (trace p q S (z a)) :=
  JointMixedRoot.measured s ms (Finset.mem_image_of_mem z (Finset.mem_univ a))

theorem lower (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (sub : S ⊆ ends s) (ms : MeasurableSet S) (inc : U ⊆ S)
    (assign : ∀ y ∈ U, Good p q (dir (bearing p q y)) → ∃ a ∈ T, arrives s a y) :
    RayApart.charge p q U ≤ named s S T := by
  obtain ⟨A⟩ := RayReached.charts hp hq 0 s
  apply JointMixedCover.cover hp hq (trim A sub ms) (sub.trans (RayReached.sub s))
    (fun _ _ _ hy => hy.1) (fun a _ => measured s ms a) inc
  intro y hy good
  obtain ⟨a,mem,hit⟩ := assign y hy good
  exact ⟨a,mem,inc hy,hit⟩

theorem upper (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (ms : MeasurableSet S) (sub : U ⊆ ends s) (mu : MeasurableSet U)
    (inc : ∀ a ∈ T, trace p q S (z a) ⊆ U) :
    named s S T ≤ 2 * RayApart.charge p q U := by
  obtain ⟨A⟩ := RayReached.charts hp hq 0 s
  obtain ⟨B⟩ := RayAtlas.exists_atlas hp hq 0
  let V := fun a => trace p q S (z a)
  rw [named,← JointMixedIntegral.identity (V := V) (trim A sub mu)
    (sub.trans (RayReached.sub s)) inc (fun a _ => measured s ms a)]
  unfold JointMixedIntegral.value RayApart.charge
  rw [← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
  apply lintegral_mono_ae
  filter_upwards [RayPanels.generic B] with b good
  rw [← mul_assoc,← JointMixedWeight.const]
  apply mul_le_mul_left
  apply ENNReal.tsum_le_tsum
  intro y
  have short : T.filter (fun a => y.val ∈ V a) ⊆ JointMixedArrival.arrivals s y.val := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.2⟩
  have le := (Finset.card_le_card short).trans
    (JointMixedArrival.two s (sub y.property.1) y.property.2 good)
  change (↑(T.filter fun a => y.val ∈ V a).card : ℝ≥0∞) ≤ 2
  exact_mod_cast le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedAccount
