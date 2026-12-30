import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGeneric

/-! # Compactness of the full directed merge locus

Project to space using the closed tests at all positive margins.
The physical clock recovers the true transfer time everywhere,
including the disappearing pole. This argument takes all components
at once and makes no choice of a starting label or a fold.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedLocus

open Electrostatics Set Topology Filter
open JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSpine JointWeakDeleteChord
open JointWeakDeleteClock JointWeakDeleteTrace JointWeakDeleteGeneric

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j k : Fin n} {x : Space}

def support (p : Fin n → Space) (q Q : Fin n → ℝ) :=
  ⋂ u ∈ Ioi (0:ℝ), closure (sweep p q Q u)

private theorem erased (r : Ready p q) (d : Directed q i j)
    (h : p k ∈ support p q (merge q i j)) : merge q i j k = 0 := by
  have le := exact_limit fun u big =>
    at_pole r.prepared.inj (mem_iInter₂.mp h u big)
  by_cases ki : k = i
  · subst k
    exact zero q d.ne
  by_cases kj : k = j
  · subst k
    rw [at_target q d.ne,add_sub_cancel_left] at le
    rw [at_target q d.ne]
    exact abs_eq_zero.mp (by linarith [d.le,abs_nonneg (q j + q i)])
  rw [unchanged q ki kj,sub_self,abs_zero] at le
  linarith [abs_pos.mpr (r.prepared.active k)]

theorem graph (r : Ready p q) (d : Directed q i j) :
    surface p q (merge q i j) =
      lift p q (merge q i j) '' support p q (merge q i j) := by
  let Q := merge q i j
  apply Subset.antisymm
  · rintro ⟨t,y⟩ ⟨ht,root|⟨one,k,eq,gone⟩⟩
    · have zero : travel (field p q y) (field p Q y) t = 0 :=
        (field_load ..).symm.trans root.2
      have nz := live r.prepared.inj d.ne (r.prepared.active i) root.1
      refine ⟨y,mem_iInter₂.mpr fun u big => subset_closure ⟨root.1,sub_neg.mpr ?_⟩,
        Prod.ext ((if_pos root.1).trans (JointWeakDeleteTrace.unique ht zero nz)) rfl⟩
      rw [← equality ht zero]
      exact lt_mul_of_one_lt_left (norm_pos_iff.mpr nz) (lt_add_of_pos_right 1 big)
    change t = 1 at one
    change y = p k at eq
    subst t y
    refine ⟨p k,mem_iInter₂.mpr fun u big => ?_,Prod.ext (end_time ..) rfl⟩
    exact mem_closure_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
      (vanishing r.prepared.inj (r.prepared.active k) gone big)
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨unit ..,?_⟩
  by_cases off : ∀ a, y ≠ p a
  · refine Or.inl ⟨off,(field_load ..).trans ?_⟩
    change travel (field p q y) (field p Q y) (clock p q Q y) = 0
    rw [clock,if_pos off]
    exact converse (exact_limit fun u big => at_point off (mem_iInter₂.mp hy u big))
  push Not at off
  obtain ⟨k,rfl⟩ := off
  exact Or.inr ⟨end_time ..,k,rfl,erased r d hy⟩

theorem compact (r : Ready p q) (d : Directed q i j) :
    IsCompact (surface p q (merge q i j)) := by
  rw [graph r d]
  have cp : IsCompact (support p q (merge q i j)) :=
    (JointWeakDeleteChord.compact p r.net (net q i j) 1).of_isClosed_subset
      (isClosed_biInter fun _ _ => isClosed_closure)
      (fun _ h => mem_iInter₂.mp h 1 (show (0:ℝ) < 1 by norm_num))
  apply cp.image_of_continuousOn
  apply ContinuousOn.prodMk _ continuousOn_id
  intro y hy
  by_cases off : ∀ a, y ≠ p a
  · exact (regular off (live r.prepared.inj d.ne (r.prepared.active i) off)).continuousWithinAt
  push Not at off
  obtain ⟨k,rfl⟩ := off
  exact (terminal r.prepared.inj (r.prepared.active k) (erased r d hy)).continuousWithinAt

def component (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x : Space) :=
  connectedComponentIn (surface p q (merge q i j)) (0,x)

theorem initial (root : Equilibrium p q x) (Q : Fin n → ℝ) : (0,x) ∈ surface p q Q :=
  ⟨⟨le_rfl,zero_le_one⟩,Or.inl (by simpa [load] using root)⟩

theorem seated (root : Equilibrium p q x) (i j : Fin n) : (0,x) ∈ component p q i j x :=
  mem_connectedComponentIn (initial root _)

theorem complete (r : Ready p q) (d : Directed q i j) (root : Equilibrium p q x) :
    IsCompact (component p q i j x) ∧ IsConnected (component p q i j x) := by
  have cp := compact r d
  have sub : component p q i j x ⊆ surface p q (merge q i j) :=
    connectedComponentIn_subset ..
  have exact_closure : closure (component p q i j x) ⊆ component p q i j x :=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (seated root i j)) (closure_minimal sub cp.isClosed)
  exact ⟨cp.of_isClosed_subset (isClosed_of_closure_subset exact_closure) sub,
    isConnected_connectedComponentIn_iff.mpr (initial root _)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedLocus
