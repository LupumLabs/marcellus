import Max.Hypotheses.PolyMax.Sheet.GraphRank.Squarefree
import Max.Hypotheses.PolyMax.Bidegree.Truncated.Cost
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi

/-! # Rank on samples with polynomial first coordinates and rational squares -/

namespace Max.Hypotheses.PolyMax.Sheet.GraphRank

open Bidegree Set Module

set_option autoImplicit false
noncomputable section

variable {J α β ι : Type} {z : J → Point α β} {L : Submodule ℝ (J → ℝ)}
    {A B a h : ℕ} {Q : J → ℝ}

private def factor (z : J → Point α β) (Q : J → ℝ) (h : ℕ) (s : Finset β) :
    J → ℝ := (∏ i ∈ s, eval z (right i)) / Q^(h/2)

private theorem common (den : Q ∈ L^B) (live : ∀ j, Q j ≠ 0)
    {f : Form α β} (hf : f ∈ reduced z L Q A B a h) :
    ∃ s : Finset β, s.card ≤ h ∧ ∃ p ∈ L^(A*a + B*(h/2)), eval z f = p * factor z Q h s := by
  obtain ⟨s,k,p,sz,mem,eq⟩ := hf
  have le : k ≤ h/2 := by omega
  refine ⟨s,by omega,p * Q^(h/2-k),?_,?_⟩
  · have inc := (L^B).pow_mem_pow den (h/2-k)
    rw [← pow_mul] at inc
    have total : A*a + B*(h/2) = A*a + B*k + B*(h/2-k) := by
      rw [add_assoc,← mul_add,Nat.add_sub_of_le le]
    rw [total]
    exact times mem inc
  funext i
  rw [factor,Pi.mul_apply,Pi.div_apply,← mul_div_assoc,
    eq_div_iff (by simpa using pow_ne_zero (h/2) (live i))]
  change eval z f i * (Q^(h/2)) i = (p * Q^(h/2-k) * ∏ j ∈ s, eval z (right j)) i
  rw [show Q^(h/2) = Q^k * Q^(h/2-k) by rw [← pow_add,Nat.add_sub_of_le le]]
  change (eval z f * (Q^k * Q^(h/2-k))) i = _
  rw [← mul_assoc,mul_comm _ (Q^k),eq,mul_right_comm]

variable [Fintype β] [DecidableEq β]

private def subsets (β : Type) [Fintype β] [DecidableEq β] (h : ℕ) :=
  (Finset.range (h+1)).biUnion fun k => Finset.univ.powersetCard (α := β) k

private theorem size (β : Type) [Fintype β] [DecidableEq β] (h : ℕ) :
    (subsets β h).card ≤ Truncated.partialSum (Fintype.card β) h := by
  unfold subsets
  apply Finset.card_biUnion_le.trans
  simp [Truncated.partialSum,Finset.card_powersetCard]

private theorem present {s : Finset β} (le : s.card ≤ h) : s ∈ subsets β h :=
  Finset.mem_biUnion.mpr ⟨s.card,Finset.mem_range.mpr (by omega),
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩

variable [Fintype J] [Fintype ι] {u : ι → J → ℝ}

/-- Rank of the evaluation map at a prescribed bidegree. -/
def rank (z : J → Point α β) (a h : ℕ) :=
  finrank ℝ (LinearMap.range ((eval z).comp (level α β (a,h)).subtype))

/-- The base coordinates may be arbitrary samples. Each second coordinate
may take either sign independently, including at different samples. -/
theorem rank_bound (den : Q ∈ (linear u)^B) (live : ∀ j, Q j ≠ 0)
    (hx : ∀ i, eval z (left i) ∈ (linear u)^A)
    (hy : ∀ i, Q * eval z (right i)^2 ∈ (linear u)^B) (a h : ℕ) :
    rank z a h ≤ (A*a + B*(h/2)+1) ^ Fintype.card ι *
      Truncated.partialSum (Fintype.card β) h := by
  classical
  let d := A*a + B*(h/2)
  let W := (ι → Fin (d+1)) × ↥(subsets β h)
  let gen (w : W) := monomial u w.1 * factor z Q h w.2.val
  let T := Submodule.span ℝ (range gen)
  have bound : level α β (a,h) ≤ T.comap (eval z) := by
    apply (reduce (linear_one u) hx hy a h).trans
    apply Submodule.span_le.mpr
    intro f hf
    obtain ⟨s,hs,p,mem,eq⟩ := common den live hf
    have sub : Submodule.span ℝ (range (monomial (a := d) u)) ≤
        T.comap (LinearMap.mulRight ℝ (factor z Q h s)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨e,rfl⟩
      exact Submodule.subset_span ⟨(e,⟨s,present hs⟩),rfl⟩
    change eval z f ∈ T
    rw [eq]
    exact sub (monomials u d mem)
  have le : LinearMap.range ((eval z).comp (level α β (a,h)).subtype) ≤ T := by
    rintro _ ⟨f,rfl⟩
    exact bound f.property
  refine (Submodule.finrank_mono le).trans ((finrank_range_le_card gen).trans ?_)
  simp only [W,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,d]
  exact Nat.mul_le_mul_left _ (size β h)

omit [DecidableEq β] [Fintype β] in
theorem of_interpolates {b : ℕ} (h : Interpolates z (a,b)) : rank z a b = Fintype.card J := by
  unfold rank
  rw [LinearMap.range_eq_top.mpr h,finrank_top,finrank_pi]

end
end Max.Hypotheses.PolyMax.Sheet.GraphRank
