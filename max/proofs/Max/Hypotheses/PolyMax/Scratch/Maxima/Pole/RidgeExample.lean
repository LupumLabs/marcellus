import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeExampleBranch

/-! # Two fresh maximum arcs on one regular ridge with overlapping charge intervals

The arcs here are whole components in the open half-plane. Neither charge
interval has zero in its closure. The intervals overlap on a neighborhood
of the original pole charge. Thus even the restriction of the staircase
proposal to fresh arcs fails. This establishes a lower bound of two for the
one-near maximum count. The question of three maxima remains open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeExample

open Set Filter Topology Function Ridge RidgeArcs RidgeBase RidgeFar RidgeOverlap
open RidgeBoxPlane RidgeExampleData RidgeExampleSites
open RidgeExampleBranch (T compact connected regular charge_pos later)

set_option autoImplicit false
noncomputable section

/-- Whole maximum arc containing the given peak, in the full open half-plane U. -/
def arc (x : Space) := connectedComponentIn (peaks p q 2 normal 0 U) x

private theorem peak {x : Space} (hm : Maximum p q normal 0 x) (hx : x ∈ T) :
    x ∈ peaks p q 2 normal 0 U ∧ charge p q 2 x = q 2 := by
  apply (mem_maximaAt (single.pos 2 single.ki single.kl)).mp
  exact ⟨(regular hx).1, by simpa using hm⟩

theorem left_peak : left ∈ peaks p q 2 normal 0 U ∧ charge p q 2 left = q 2 :=
  peak both.1 RidgeExampleBranch.left_mem

theorem right_peak : right ∈ peaks p q 2 normal 0 U ∧ charge p q 2 right = q 2 :=
  peak both.2 RidgeExampleBranch.right_mem

/-- Neither arc approaches zero charge, including along any exit through the boundary. -/
theorem away_zero :
    0 ∉ closure (interval p q 2 (arc left)) ∧ 0 ∉ closure (interval p q 2 (arc right)) := by
  obtain ⟨z, hz, hl, hr, high⟩ := later
  exact ⟨zero_excluded single.unit single.level side_open compact connected regular charge_pos
    left_peak.1 RidgeExampleBranch.left_mem hz hl (left_peak.2.trans_le high.le),
    zero_excluded single.unit single.level side_open compact connected regular charge_pos
      right_peak.1 RidgeExampleBranch.right_mem hz hr (right_peak.2.trans_le high.le)⟩

/-- The two components are genuine A arcs, even with the whole side available. -/
theorem both_fresh :
    arc left ∈ fresh p q 2 normal 0 U ∧ arc right ∈ fresh p q 2 normal 0 U :=
  ⟨⟨⟨left, left_peak.1, rfl⟩, fun h => away_zero.1 (old_zero h)⟩,
    ⟨⟨right, right_peak.1, rfl⟩, fun h => away_zero.2 (old_zero h)⟩⟩

/-- Both arcs lie in one regular ridge component but are distinct. -/
theorem same_ridge :
    arc left ≠ arc right ∧ Together (ridges p q 2 normal 0 U) (arc left) (arc right) := by
  obtain ⟨hne, ht, _⟩ := overlap single.unit single.level side_open connected regular
    left_peak.1 right_peak.1 RidgeExampleBranch.left_mem RidgeExampleBranch.right_mem distinct
    (left_peak.2.trans right_peak.2.symm)
  exact ⟨hne, ht⟩

/-- The common charge belongs to the interior of both charge intervals. -/
theorem common :
    interval p q 2 (arc left) ∩ interval p q 2 (arc right) ∈ 𝓝 (q 2) := by
  have hl := charge_interval single.unit single.level side_open both_fresh.1.1
  have hr := charge_interval single.unit single.level side_open both_fresh.2.1
  exact (hl.2.1.inter hr.2.1).mem_nhds
    ⟨⟨left, mem_connectedComponentIn left_peak.1, left_peak.2⟩,
      ⟨right, mem_connectedComponentIn right_peak.1, right_peak.2⟩⟩

/-- The stronger sufficient condition of one active A arc in the whole side fails. -/
theorem two_fresh {t : ℝ}
    (ht : t ∈ interval p q 2 (arc left) ∩ interval p q 2 (arc right)) :
    2 ≤ (active p q 2 normal 0 t U ∩ fresh p q 2 normal 0 U).encard := by
  have sub : ({arc left, arc right} : Set (Set Space)) ⊆
      active p q 2 normal 0 t U ∩ fresh p q 2 normal 0 U := by
    rintro A (rfl | h)
    · exact ⟨⟨both_fresh.1.1, ht.1⟩, both_fresh.1⟩
    rw [mem_singleton_iff] at h
    exact h.symm ▸ ⟨⟨both_fresh.2.1, ht.2⟩, both_fresh.2⟩
  exact (encard_pair same_ridge.1).symm.trans_le (encard_mono sub)

/-- There are two or more physical maxima at all nearby values of the charge. -/
theorem persistent :
    ∀ᶠ t in 𝓝 (q 2), 0 < t ∧ 2 ≤ {z ∈ U | Maximum p (update q 2 t) normal 0 z}.encard := by
  filter_upwards [common] with t ht
  have hp : 0 < t := (charge_interval single.unit single.level side_open
    both_fresh.1.1).2.2.2 ht.1
  refine ⟨hp, ?_⟩
  change 2 ≤ (maximaAt p q 2 normal 0 t U).encard
  rw [RidgeArcs.count (U := U) single.unit single.level side_open hp]
  exact (two_fresh ht).trans (encard_mono inter_subset_left)

theorem not_subsingleton :
    ¬ (active p q 2 normal 0 (q 2) U ∩ fresh p q 2 normal 0 U).Subsingleton := by
  intro h
  have bad := (two_fresh (mem_of_mem_nhds common)).trans (encard_le_one_iff_subsingleton.mpr h)
  norm_num at bad

/-- A simultaneous B arc in this configuration would give a third maximum. -/
theorem three_of_old (h : (active p q 2 normal 0 (q 2) U ∩ old p q 2 normal 0 U).Nonempty) :
    2 < {x ∈ U | Maximum p q normal 0 x}.encard := by
  by_contra! le
  have hmax : (maximaAt p q 2 normal 0 (q 2) U).encard ≤ 2 := by
    simpa [maximaAt] using le
  have pair := (two_iff single.toFrame (single_far single)
    (single.pos 2 single.ki single.kl)).mp hmax
  exact not_subsingleton (pair.2 h)

/-- Counterexample to disjointness even if both arcs must be fresh. -/
theorem no_fresh_staircase : ¬FreshStaircase := by
  intro h
  have dis := h single _ both_fresh.1 _ both_fresh.2 same_ridge.1 same_ridge.2
  exact dis.ne_of_mem (mem_of_mem_nhds common).1 (mem_of_mem_nhds common).2 rfl

/-- Counterexample to disjointness on a single ridge without the freshness restriction. -/
theorem no_staircase : ¬Staircase := fun h => no_fresh_staircase (fresh_of_staircase h)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeExample
