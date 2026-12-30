import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsDip

/-! # A positive dip lowers the Rolle bound by two

Removing the two auxiliary samples leaves a bound of k−1 when
the derivative of order k+1 never vanishes. The count includes
all zeros, even repeated zeros and endpoints.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsSpare

open BranchChartDiff BranchPairsDip Set

set_option autoImplicit false
noncomputable section

variable {I : Set ℝ} {f : ℕ → ℝ → ℝ} {k : ℕ}

theorem count (interval : I.OrdConnected) (chain : Chain f I (k+1))
    (nz : ∀ x ∈ I, f (k+1) x ≠ 0) (dip : Dip (f 0) I) :
    {x ∈ I | f 0 x = 0}.encard ≤ ↑(k-1) := by
  have above : {x ∈ I | f 1 x = 0}.encard ≤ k :=
    BranchChartDiff.count interval (h := fun j => f (j+1))
      (fun j hj => chain _ (Nat.succ_lt_succ hj)) nz
  have finite := finite_of_encard_le_coe above
  rw [finite.encard_eq_coe_toFinset_card,ENat.coe_le_coe] at above
  obtain ⟨l,r,lr,pl,pr,cross⟩ := samples interval (chain 0 (Nat.succ_pos _)) dip
  have small (s : Finset ℝ) (sub : (↑s : Set ℝ) ⊆ {x ∈ I | f 0 x = 0}) :
      s.card ≤ k-1 := by
    have wider : (↑(insert l (insert r s)) : Set ℝ) ⊆ {x ∈ I | f 0 x = 0} ∪ {l,r} := by
      intro x hx
      simp only [Finset.mem_coe,Finset.mem_insert] at hx
      rcases hx with rfl|rfl|mem
      · exact Or.inr (by simp)
      · exact Or.inr (by simp)
      exact Or.inl (sub mem)
    have le : (insert l (insert r s)).card ≤ finite.toFinset.card + 1 := by
      apply Finset.card_le_of_interleaved
      intro x hx y hy lt _
      obtain ⟨z,hz,eq⟩ := cross x (wider hx) y (wider hy) lt
      exact ⟨z,finite.mem_toFinset.mpr eq,hz⟩
    have nl : l ∉ s := fun h => pl.ne' (sub h).2
    have nr : r ∉ s := fun h => pr.ne' (sub h).2
    rw [Finset.card_insert_of_notMem (by simp [lr.ne,nl]),Finset.card_insert_of_notMem nr] at le
    omega
  have fin := Axial.finite_of_card_bound small
  rw [fin.encard_eq_coe_toFinset_card,ENat.coe_le_coe]
  exact small _ fin.coe_toFinset.subset

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsSpare
