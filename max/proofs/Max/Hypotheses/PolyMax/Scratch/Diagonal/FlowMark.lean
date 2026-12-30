import Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowLift
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointLimited
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldDirections

/-! # Charging regular crossings in one direction

Count distinct starts whose regular routes meet one of a finite
family of marked sets. Different starts can use different positive
heights on the ray. Every chosen position belongs to just one start,
even when several marks cover it. The exceptional set uses outer
measure and is uniform over all samples of starts.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowMark

open Electrostatics RayTrace RayAngle RaySurface RayAtlas RayIntegral RayPartition
open RayFoldDirections Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n J : ℕ} {ι : Type} [Fintype ι] {p : Fin n → Space} {q : Fin n → ℝ}
  {S : ι → Set Space} {a : Plane} {T : Finset Space}

def visits (p : Fin n → Space) (q : Fin n → ℝ) (S : ι → Set Space) (a : Plane) (x : Space) :=
  ∃ (i : ι) (y c : Space) (u : unitInterval), y ∈ S i ∧ 0 < c 0 ∧ angle c = a ∧
    (u,y) ∈ route p q x c

def overflow (p : Fin n → Space) (q : Fin n → ℝ) (S : ι → Set Space) (J : ℕ) :=
  {a ∈ RayBudget.square | ∃ T : Finset Space, J < T.card ∧ ∀ x ∈ T, visits p q S a x}

theorem count [Nonempty ι] (above : ∀ i, S i ⊆ JointLimited.Above p q)
    (inside : a ∈ RayBudget.square) (arrive : ∀ x ∈ T, visits p q S a x) :
    (T.card : ℝ≥0∞) ≤ ∑ i, multiplicity p q (S i) a := by
  unfold visits at arrive
  choose! i y c u hit cp view path using arrive
  have inj : InjOn y (↑T : Set Space) := by
    intro x hx z hz eq
    have h := path x hx
    rw [eq] at h
    exact FlowLift.unique (cp x hx) (cp z hz) (view x hx) (view z hz) h (path z hz)
  have split : ∑ j, (T.filter fun x => i x = j).card = T.card := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter T Finset.univ i
  rw [← split,Nat.cast_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have sub : ↑(T.filter fun x => i x = j) ⊆ (↑T : Set Space) :=
    Finset.coe_subset.mpr (Finset.filter_subset ..)
  rw [← Finset.card_image_of_injOn (inj.mono sub)]
  apply dominates inside
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨ht,eq⟩ := Finset.mem_filter.mp hx
  subst j
  exact ⟨hit x ht,(FlowLift.on (path x ht) (cp x ht)
    (above _ (hit x ht)).2).trans (view x ht)⟩

theorem measurable {U : Set Space} (above : U ⊆ JointLimited.Above p q) (A : Atlas U) :
    AEMeasurable (multiplicity p q U) volume := by
  have h (k) := RayArea.measurable (A.image k)
    (RayIntegral.smooth A (fun _ m => JointLimited.positive (above m)) k) RayBudget.measurable
  unfold RayFoldDirections.multiplicity
  simp_rw [RayIntegral.count A,← ENNReal.tsum_mul_right]
  exact AEMeasurable.tsum h

theorem exceptional [Nonempty ι] (above : ∀ i, S i ⊆ JointLimited.Above p q)
    (atlas : ∀ i, Nonempty (Atlas (S i))) (J : ℕ) :
    (↑(J+1) : ℝ≥0∞) * volume (overflow p q S J) ≤ ∑ i, RayApart.charge p q (S i) := by
  let f (i : ι) := multiplicity p q (S i)
  have m (i) : AEMeasurable (f i) volume := measurable (above i) (atlas i).some
  have ms : AEMeasurable (fun a => ∑ i, f i a) volume := by
    have ms' : AEMeasurable (fun a => ∑' i, f i a) volume := AEMeasurable.tsum m
    simpa only [tsum_fintype] using ms'
  have mark := mul_meas_ge_le_lintegral₀ ms (↑(J+1) : ℝ≥0∞)
  rw [lintegral_finsetSum' _ (fun i _ => m i)] at mark
  refine le_trans ?_ mark
  apply mul_le_mul_right
  apply measure_mono
  rintro a ⟨ha,T,large,arrive⟩
  exact (Nat.cast_le.mpr large).trans (count above ha arrive)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowMark
