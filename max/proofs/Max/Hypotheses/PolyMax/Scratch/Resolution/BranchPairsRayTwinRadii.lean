import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinBracket

/-! # The full radial inventory, including the pole

The four scalar hits lie strictly below the pole. The continued
two-coordinate expression at the pole has score strictly below
one, leaving room for a pair with opposite first coordinates.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinRadii

open BranchPairsRayTwinCurve BranchPairsRayTwinLimit BranchPairsRayTwinBracket Set

set_option autoImplicit false
noncomputable section


variable {h r : ℝ}

structure Radii (h : ℝ) where
  positive : 0 < h
  small : h < 1/2
  S : Finset ℝ
  card : S.card = 4
  complete : ∀ r, level h r ↔ r ∈ S
  simple : ∀ r, level h r → deriv (score h) r ≠ 0
  below : ∀ r ∈ S, r < 5/4
  both : ∀ i, ∃ r ∈ S, window h i*(3/4) < r ∧ r < window h i*(5/4)
  pole : ℝ
  high : 5/4 < pole
  equation : pole^3 = 2 + 2*h^3
  space : score h pole < 1

theorem pole (ok : Pass h) : ∃ r > (5/4:ℝ), r^3 = 2 + 2*h^3 := by
  have lo : (5/4:ℝ)^3 < 2+2*h^3 := by linarith [pow_pos ok.hp 3]
  have hi : 2+2*h^3 ≤ (2:ℝ)^3 := by
    linarith [pow_lt_pow_left₀ ok.hs ok.hp.le (by decide : (3:ℕ) ≠ 0)]
  obtain ⟨r,hr,eq⟩ := intermediate_value_Icc (by norm_num : (5/4:ℝ) ≤ 2)
    (continuous_id.pow 3).continuousOn (show 2+2*h^3 ∈ Icc _ _ from ⟨lo.le,hi⟩)
  change r^3 = _ at eq
  exact ⟨r,lt_of_le_of_ne hr.1 fun e => lo.ne (by rw [← e] at eq; exact eq),eq⟩

theorem radii (ok : Pass h) : Nonempty (Radii h) := by
  obtain ⟨x,y,xl,xh,yl,yh,hx,hy⟩ := BranchPairsRayTwinBracket.find ok true
  obtain ⟨w,z,wl,wh,zl,zh,hw,hz⟩ := BranchPairsRayTwinBracket.find ok false
  simp [window] at xl xh yl yh wl wh zl zh
  have hs := ok.hs
  have hp := ok.hp
  have xy := xh.trans yl
  have yw : y < w := by linarith
  have wz := wh.trans zl
  let S : Finset ℝ := {x,y,w,z}
  have card : S.card = 4 := by
    simp [S,xy.ne,(xy.trans yw).ne,(xy.trans (yw.trans wz)).ne,
      yw.ne,(yw.trans wz).ne,wz.ne]
  have pass : ∀ r ∈ S, level h r := by
    intro r hr
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> assumption
  have cap : ∀ r ∈ S, r < 5/4 := by
    intro r hr
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> linarith
  have tight := complete hp (show h < 1 by linarith) pass card
  obtain ⟨r,rp,eq⟩ := pole ok
  refine ⟨hp,hs,S,card,fun u => (tight u).1,fun u => (tight u).2,cap,?_,r,rp,eq,?_⟩
  · intro i
    cases i
    · exact ⟨w,by simp [S],by simpa [window] using wl,by simp [window]; linarith⟩
    exact ⟨x,by simp [S],xl,by simp [window]; linarith⟩
  by_contra! bad
  have low : score h (5/4) < 1 := by simpa [window] using ok.high false
  have ct : ContinuousOn (score h) (Icc (5/4) r) := fun u hu =>
    (slope hp ((by norm_num : (0:ℝ)<5/4).trans_le hu.1)).continuousAt.continuousWithinAt
  obtain ⟨u,hu,hit⟩ := intermediate_value_Icc rp.le ct
    (show (1:ℝ) ∈ Icc _ _ from ⟨low.le,bad⟩)
  exact hu.1.not_gt (cap u ((tight u).1.mp
    ⟨(by norm_num : (0:ℝ)<5/4).trans_le hu.1,hit⟩))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinRadii
