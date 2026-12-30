import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-! # Connecting finitely many points off the sites -/

namespace Max.Hypotheses.PolyMax

open Set
set_option autoImplicit false

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ι → Space} {x : κ → Space}

/-- A finite family away from the poles lies in a compact preconnected
set avoiding all poles. The family may be empty. -/
theorem compact_network (away : ∀ k i, x k ≠ p i) :
    ∃ K : Set Space, IsCompact K ∧ IsPreconnected K ∧ range x ⊆ K ∧
      ∀ y ∈ K, ∀ i, y ≠ p i := by
  have dim : 1 < Module.rank ℝ Space :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Space])
  obtain ⟨a,_,join⟩ := (finite_range p).countable.isPathConnected_compl_of_one_lt_rank dim
  have path (k) : JoinedIn (range p)ᶜ a (x k) := join (fun ⟨i,e⟩ => away k i e.symm)
  refine ⟨⋃ k, range (path k).somePath, isCompact_iUnion fun k =>
    isCompact_range (path k).somePath.continuous, ?_, ?_, ?_⟩
  · exact isPreconnected_iUnion ⟨a, mem_iInter.mpr fun k => ⟨0,(path k).somePath.source⟩⟩
      (fun k => isPreconnected_range (path k).somePath.continuous)
  · exact range_subset_iff.mpr fun k => mem_iUnion.mpr ⟨k,1,(path k).somePath.target⟩
  · intro y hy i eq
    obtain ⟨k,t,rfl⟩ := mem_iUnion.mp hy
    exact (path k).somePath_mem t ⟨i,eq.symm⟩

end Max.Hypotheses.PolyMax
