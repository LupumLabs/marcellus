import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTight
import Max.Hypotheses.PolyMax.Discriminant.Pole

/-! # A physical singular observation at the exact transport cost

The compactness step removes every enlargement of the relative
threshold. The critical locus cannot accumulate at an active pole.
The field is nonzero at the resulting observation by regularity
of the original zeros. No regularity of the merged field is used.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSingular

open Electrostatics Filter Set Topology
open JointWeakDeleteMerge JointWeakDeleteEnds JointWeakDeleteIndex JointWeakDeleteTips
open JointWeakDeletePairs JointWeakDeleteTight

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n}
  {x y : Space} {t : ℝ}

theorem continuity (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) : ContinuousAt (jac p q) x := by
  have smooth : ContDiffAt ℝ 1 (field p q) x := (analyticAt_field off q).contDiffAt
  exact ContinuousLinearMap.continuous_det.continuousAt.comp
    (smooth.continuousAt_fderiv one_ne_zero)

theorem nonzero (r : Regular p q) (off : ∀ i, x ≠ p i) (bad : jac p q x = 0) :
    0 < ‖field p q x‖ := by
  apply norm_pos_iff.mpr
  intro eq
  have good := (r x ⟨off,eq⟩).2
  exact (LinearEquiv.ofBijective (fderiv ℝ (field p q) x).toLinearMap good).isUnit_det'.ne_zero bad

theorem avoid (hp : Function.Injective p) (active : ∀ k, q k ≠ 0) (x : Space)
    (bad : ¬ ((∀ k, x ≠ p k) ∧ jac p q x = 0)) :
    ∀ᶠ y in 𝓝 x, ¬ ((∀ k, y ≠ p k) ∧ jac p q y = 0) := by
  by_cases off : ∀ k, x ≠ p k
  · have nz : jac p q x ≠ 0 := fun e => bad ⟨off,e⟩
    exact ((continuity off q).eventually (eventually_ne_nhds nz)).mono
      fun _ ne h => ne h.2
  push Not at off
  obtain ⟨k,rfl⟩ := off
  filter_upwards [eventually_nhdsWithin_iff.mp (Discriminant.pole hp k (active k))]
    with y near hit
  have neg : jac p q y * q k < 0 := near (hit.1 k)
  rw [hit.2,zero_mul] at neg
  exact neg.false

theorem zero (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (tight : Tight p q i j x y)
    (pos : 0 < jac p q x) (neg : jac p q y < 0) :
    ∃ z, (∀ k, z ≠ p k) ∧ jac p q z = 0 ∧
      ‖field p q z‖ ≤ ‖field p (merge q i j) z - field p q z‖ := by
  by_contra! out
  let new := merge q i j
  let K := closure (zone p q new 2)
  have compact : IsCompact K := bounded p mass (net q i j) 2
  have high : ∀ᶠ t in 𝓝 (1:ℝ), ∀ z ∈ K, (∀ k, z ≠ p k) → jac p q z = 0 →
      0 < score p q new t z := by
    apply compact.eventually_forall_of_forall_eventually
    intro z _
    by_cases hit : (∀ k, z ≠ p k) ∧ jac p q z = 0
    · have a := (analyticAt_field hit.1 q).continuousAt
      have b := (analyticAt_field hit.1 new).continuousAt
      have ct : ContinuousAt (fun w : ℝ × Space => score p q new w.1 w.2) (1,z) :=
        (a.comp (x := ((1:ℝ),z)) (f := Prod.snd) continuousAt_snd).norm.sub
          (continuousAt_fst.mul (((b.sub a).comp (x := ((1:ℝ),z))
            (f := Prod.snd) continuousAt_snd).norm))
      have strict : 0 < score p q new 1 z := by
        rw [score,one_mul]
        exact sub_pos.mpr (out z hit.1 hit.2)
      exact (ct.eventually (lt_mem_nhds strict)).mono fun _ h _ _ => h
    exact (continuousAt_snd.eventually (avoid hp active z hit)).mono
      fun _ bad off eq => (bad ⟨off,eq⟩).elim
  obtain ⟨t,big,guard,sm⟩ := Filter.nonempty_of_mem (inter_mem
    (self_mem_nhdsWithin : Ioi (1:ℝ) ∈ 𝓝[>] (1:ℝ)) (mem_nhdsWithin_of_mem_nhds
      (high.and (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)))))
  let C := connectedComponentIn (zone p q new t) x
  have sub : C ⊆ zone p q new t := connectedComponentIn_subset _ _
  have hy : y ∈ C := tight t big
  have hx : x ∈ C :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_,hy⟩)
  have ct : ContinuousOn (jac p q) C := fun _ h => (continuity (sub h).1 q).continuousWithinAt
  obtain ⟨z,hz,eq⟩ := isPreconnected_connectedComponentIn.intermediate_value hy hx ct
    (show (0:ℝ) ∈ Icc (jac p q y) (jac p q x) from ⟨neg.le,pos.le⟩)
  have mem : z ∈ K := subset_closure (more p q new (show t < 2 from sm).le (sub hz))
  exact (guard _ mem (sub hz).1 eq).not_gt (sub hz).2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSingular
