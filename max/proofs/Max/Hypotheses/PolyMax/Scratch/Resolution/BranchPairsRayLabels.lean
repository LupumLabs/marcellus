import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayRoute
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsGeneric

/-! # A common list of regular starts in the protected interval

Only the rightmost positive mark is left out. The list and its
localization are fixed before choosing the bias direction or height.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayLabels

open BranchArcSystem BranchCircleInverse BranchCircleCone BranchPairsData BranchPairsLattice
open BranchPairsCount BranchPairsGeneric BranchPairsRayJet BranchPairsRayFaces BranchPairsRayRegion
open Diagonal Set Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {a : Data (N m)} {R h r : ℝ}

def last (mp : 0 < m) : Spot m := some (.inl ⟨m-1,by omega⟩)

theorem last_site (mp : 0 < m) : site (last mp) = 2*(m:ℝ) := by
  have e : index (last mp) = (m:ℤ) := by simp [last,index]; omega
  rw [site,e,Int.cast_natCast]

theorem location (mp : 0 < m) (hp : 0 < h) (fit : h*(2*(m:ℝ)+1) < r)
    {i : Spot m} (ne : i ≠ last mp) {y : Space}
    (close : dist y (mark h i) < h*(1/2)) : y ∈ region m h r := by
  have lo := (abs_le.mp (bound i)).1
  have hi : site i ≤ 2*(m:ℝ)-2 := by
    have limit := gap ne
    rw [last_site,abs_of_nonpos (sub_nonpos.mpr (abs_le.mp (bound i)).2)] at limit
    linarith
  have small : |axial y - h*site i| < h*(1/2) := by
    have a := abs_real_inner_le_norm Z (y-mark h i)
    rw [inner_sub_right,mark,real_inner_smul_right,real_inner_self_eq_norm_sq,
      BranchSixData.norm_Z,one_pow,mul_one,one_mul] at a
    rw [dist_eq_norm,mark] at close
    exact a.trans_lt close
  refine ⟨mem_closedBall.mpr ?_,?_,?_⟩
  · rw [dist_comm]
    exact ((radius hp (by norm_num : (1:ℝ)/2<1) close).trans fit).le
  · unfold left
    linarith only [(abs_lt.mp small).1,mul_le_mul_of_nonneg_left lo hp.le,hp]
  · unfold right
    linarith only [(abs_lt.mp small).2,mul_le_mul_of_nonneg_left hi hp.le,hp]

theorem select (mp : 0 < m) (hp : 0 < h) (fit : h*(2*(m:ℝ)+1) < r)
    (packet : Packet a R h (1/2)) :
    ∃ z : Fin (2*m) → Space, Level.Sample a.1 a.2 0 z ∧
      ∀ j, z j ∈ roots a 0 R ∩ region m h r := by
  obtain ⟨f,inj,full,near⟩ := packet.locations
  let T := Finset.univ.erase (last mp)
  have num : Fintype.card T = 2*m := by
    rw [Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
      cardinal,Nat.add_sub_cancel]
  let e := (Fintype.equivFinOfCardEq num).symm
  have root (i : Spot m) : f i ∈ roots a 0 R := full ▸ mem_range_self _
  refine ⟨fun j => f (e j),⟨inj.comp (Subtype.val_injective.comp e.injective),?_⟩,?_⟩
  · exact fun j => Level.zero_iff.mpr (packet.regular.1.initial _ (root (e j)).2)
  · exact fun j => ⟨root _,location mp hp fit (Finset.mem_erase.mp (e j).2).1 (near _)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayLabels
