import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCount
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCone
import Max.Hypotheses.PolyMax.Splitting.Coulomb

/-! # Three ordered roots force a fold obstruction

Suppose the remainders along every chord in a narrow double cone have
positive projection on each forward direction. With three roots,
order them by the axial coordinate and expand the field from the
middle root toward both neighbours. The cross projections have sum
zero by symmetry of the physical derivative. This contradicts the
strict remainder signs, without any lower bound on the axial gain.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFold

open Electrostatics Conditioned SplitScale BranchCone Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x y z e u v : Space} {κ : ℝ} {A : Set Space}

/-- A quantitative one-sided second-order estimate for the field in the double cone. -/
def Fold (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (L d : ℕ) (κ : ℝ) : Prop :=
  ∀ y z v : Space, dist x y ≤ reach p x (L+d) → dist x z ≤ reach p x (L+d) →
    Forward e d v → (Forward e d (z-y) ∨ Forward e d (y-z)) →
    κ * ‖v‖ * ‖z-y‖^2 ≤ ⟪v,field p q z - field p q y - fderiv ℝ (field p q) y (z-y)⟫

private theorem strict (fold : Fold p q x e L d κ) (hk : 0 < κ)
    (hy : dist x y ≤ reach p x (L+d)) (hz : dist x z ≤ reach p x (L+d))
    (ry : Equilibrium p q y) (rz : Equilibrium p q z) (ne : y ≠ z)
    (forward : Forward e d v) (dir : Forward e d (z-y) ∨ Forward e d (y-z)) :
    ⟪v,fderiv ℝ (field p q) y (z-y)⟫ < 0 := by
  have nv : v ≠ 0 := by
    intro eq
    have := forward.1
    simp [eq] at this
  have pos := mul_pos (mul_pos hk (norm_pos_iff.mpr nv))
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)) 2)
  have h := pos.trans_le (fold y z v hy hz forward dir)
  simpa only [ry.2,rz.2,sub_zero,zero_sub,inner_neg_right,neg_pos] using h

theorem middle (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (a : Transverse p q x e L) (w : Weak p q x e (L+d)) (hd : 0 < d)
    (fold : Fold p q x e L d κ) (hk : 0 < κ)
    (hu : dist x u ≤ reach p x (L+d)) (hy : dist x y ≤ reach p x (L+d))
    (hz : dist x z ≤ reach p x (L+d)) (ru : Equilibrium p q u) (ry : Equilibrium p q y)
    (rz : Equilibrium p q z) (uy : u ≠ y) (yz : y ≠ z)
    (first : ⟪e,u⟫ ≤ ⟪e,y⟫) (last : ⟪e,y⟫ ≤ ⟪e,z⟫) : False := by
  have left := ordered active off a w hd hu hy uy ru ry first
  have right := ordered active off a w hd hy hz yz ry rz last
  have b := strict fold hk hy hz ry rz yz left (.inl right)
  have c := strict fold hk hy hu ry ru uy.symm right (.inr left)
  rw [← neg_sub y u,map_neg,inner_neg_right,real_inner_comm,
    symmetric_fderiv_field ry.1 q] at c
  linarith

private theorem two (A : Set Space) (h : Space → ℝ)
    (test : ∀ u ∈ A, ∀ y ∈ A, ∀ z ∈ A, u ≠ y → y ≠ z → h u ≤ h y → h y ≤ h z → False) :
    A.encard ≤ 2 := by
  rcases A.subsingleton_or_nontrivial with thin | ⟨u,hu,z,hz,ne⟩
  · exact (encard_le_one_iff_subsingleton.mpr thin).trans (by norm_num)
  wlog le : h u ≤ h z generalizing u z
  · exact this z hz u hu ne.symm (le_of_not_ge le)
  rw [← encard_pair ne]
  apply encard_le_encard
  intro y hy
  by_cases yu : y = u
  · simp [yu]
  by_cases yz : y = z
  · simp [yz]
  exfalso
  rcases le_total (h y) (h u) with left | left
  · exact test y hy u hu z hz yu ne left le
  rcases le_total (h z) (h y) with right | right
  · exact test u hu z hz y hy ne (Ne.symm yz) le right
  exact test u hu y hy z hz (Ne.symm yu) yz left right

/-- At most two distinct equilibria lie in the comparison ball under the fold condition. -/
theorem local_count (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (a : Transverse p q x e L) (w : Weak p q x e (L+d)) (hd : 0 < d)
    (fold : Fold p q x e L d κ) (hk : 0 < κ)
    (close : ∀ y ∈ A, dist x y ≤ reach p x (L+d)) :
    (A ∩ BranchCount.roots p q).encard ≤ 2 := by
  apply two _ (fun z => ⟪e,z⟫)
  rintro u ⟨hu,ru⟩ y ⟨hy,ry⟩ z ⟨hz,rz⟩
  exact middle active off a w hd fold hk (close u hu) (close y hy) (close z hz) ru ry rz

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFold
