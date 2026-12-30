import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSpatialLift

/-! # Paying for all angular visits to one spatial set

Cut an atlas by the disjoint open sets belonging to the original
starts. The resulting count is additive even if the angular images
overlap. Each start pays at least the outer area of its own image.
The spatial atlas can include regular points, singular points or both.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSpatialMass

open Electrostatics RaySurface RayAtlas RayIntegral RayFoldDirections JointLimited JointSpatialLift
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {S U : Set Space}

def view (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space) (x : Space) :=
  {a ∈ RayBudget.square | ∃ y ∈ S ∩ region p q x, bearing p q y = a}

theorem split (sub : S ⊆ Above p q) (A : Atlas S) (h : U ⊆ S) (mu : MeasurableSet U) :
    RayApart.charge p q S = RayApart.charge p q (S \ U) + RayApart.charge p q U := by
  have ae := FlowMark.measurable (h.trans sub) (trim A h mu)
  unfold RayApart.charge
  simp_rw [RayApart.plus p q h,add_mul]
  exact lintegral_add_right' _ ae

theorem one (sub : S ⊆ Above p q) (A : Atlas S) (x : Space) :
    volume (view p q S x) ≤ RayApart.charge p q (S ∩ region p q x) := by
  let U := S ∩ region p q x
  have ms : MeasurableSet S := A.cover ▸ MeasurableSet.iUnion A.measurable
  have h : U ⊆ Above p q := inter_subset_left.trans sub
  have m := FlowMark.measurable h
    (trim A inter_subset_left (ms.inter (opened p q x).measurableSet))
  have bound := mul_meas_ge_le_lintegral₀ m (1 : ℝ≥0∞)
  rw [one_mul] at bound
  apply le_trans _ bound
  apply measure_mono
  rintro a ⟨ha,y,hy,ey⟩
  have hit := dominates (S := U) ha {y} (by simpa only [Finset.mem_singleton,
    forall_eq] using (show y ∈ U ∧ bearing p q y = a from ⟨hy,ey⟩))
  simpa using hit

theorem sum (T : Finset Space) (sub : S ⊆ Above p q) (A : Atlas S) :
    ∑ x ∈ T, volume (view p q S x) ≤ RayApart.charge p q S := by
  induction T using Finset.induction_on generalizing S with
  | empty => simp
  | @insert x T nx ih =>
    let U := S ∩ region p q x
    have ms : MeasurableSet S := A.cover ▸ MeasurableSet.iUnion A.measurable
    have mu : MeasurableSet U := ms.inter (opened p q x).measurableSet
    have eq (z) (hz : z ∈ T) : view p q S z = view p q (S \ U) z := by
      ext a
      constructor
      · rintro ⟨ha,y,⟨ys,yz⟩,ey⟩
        refine ⟨ha,y,⟨⟨ys,fun h => nx ?_⟩,yz⟩,ey⟩
        exact (JointSpatialLift.unique yz h.2) ▸ hz
      rintro ⟨ha,y,⟨ys,yz⟩,ey⟩
      exact ⟨ha,y,⟨ys.1,yz⟩,ey⟩
    rw [Finset.sum_insert nx,add_comm,split sub A inter_subset_left mu]
    apply add_le_add _ (one sub A x)
    rw [Finset.sum_congr (s₂ := T) rfl (fun z hz => congrArg volume (eq z hz))]
    exact ih (sdiff_subset.trans sub) (trim A sdiff_subset (ms.diff mu))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSpatialMass
