import Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowWindow
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRoute

/-! # Total angular escape area over the original starts

For any finite population, sum the areas of the open escape sets
of its individual members. Several starts escaping in the same
direction incur separate costs. The upper bound depends only on n
and the number of bits. In particular it applies before selecting
a single common family of directions.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWindowMass

open Electrostatics RayAngle RayAtlas RayIntegral RaySurface RayTrace RayFoldDirections
open Set MeasureTheory FlowWindow JointRoute JointThresholdDomain
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {a : Plane} {T : Finset Space}

theorem leaves (h : a ∈ exposed p q d x) : ¬stays p q d a x := by
  obtain ⟨_,r,rp,u,y,hy,hi⟩ := h
  intro ok
  have cp : 0 < (r • dir a) 0 := by simpa [dir] using rp
  have ea : angle (r • dir a) = a := by simp [angle,dir,rp.ne']
  exact (ok _ cp ea u y hy).not_ge (sub_pos.mp hi).le

theorem area (p : Fin n → Space) (hq : ∀ i, q i ≠ 0) (d : ℕ) (T : Finset Space) :
    ∑ x ∈ T, volume (exposed p q d x) ≤ (price n d : ℝ≥0∞) := by
  let S := surface p q (1/2^(d+1))
  have up (i) : S i ⊆ JointLimited.Above p q := inter_subset_left
  by_cases has : ∃ z, Equilibrium p q z
  case neg =>
    have empty (x) : exposed p q d x = ∅ :=
      eq_empty_of_forall_notMem fun a ha => has ⟨x,start (crossing hq (leaves ha))⟩
    simp [empty]
  obtain ⟨z,root⟩ := has
  have active : ∃ i, q i ≠ 0 := ⟨0,hq 0⟩
  let f (x) := (exposed p q d x).indicator (1 : Plane → ℝ≥0∞)
  let g (i) := RayFoldDirections.multiplicity p q (S i)
  have mf (x) : Measurable (f x) := measurable_one.indicator (opened p q d x).measurableSet
  have mg (i) : AEMeasurable (g i) volume :=
    FlowMark.measurable (up i) (atlas active root (by positivity) i).some
  have val (x) : volume (exposed p q d x) = ∫⁻ a, f x a :=
    (lintegral_indicator_one (opened p q d x).measurableSet).symm
  simp_rw [val]
  rw [← lintegral_finsetSum _ (fun x _ => mf x)]
  apply le_trans (b := ∫⁻ a, ∑ i, g i a)
  · apply lintegral_mono
    intro a
    let U := T.filter fun x => a ∈ exposed p q d x
    have eq : (∑ x ∈ T, f x a) = ↑U.card := by
      simp [f, U, indicator, Finset.sum_boole]
    change (∑ x ∈ T, f x a) ≤ ∑ i, g i a
    rw [eq]
    rcases U.eq_empty_or_nonempty with emp | ⟨x,hx⟩
    · simp [emp]
    have inside := (Finset.mem_filter.mp hx).2.1
    exact FlowMark.count up inside fun y hy => crossing hq (leaves (Finset.mem_filter.mp hy).2)
  rw [lintegral_finsetSum' _ (fun i _ => mg i)]
  have e (i) (_ : i ∈ Finset.univ) :
      (∫⁻ a, g i a) ≤ (JointDepth.budget n d : ℝ≥0∞) :=
    JointThresholdArea.charge active root le_rfl i
  simpa [price] using Finset.sum_le_sum e

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWindowMass
