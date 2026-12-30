import Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceValley
import Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceSignature

/-! # The two real branches supply exactly the quadratic roots

Shrink the parameter interval arbitrarily before choosing the height
tolerance. Every real root of the model then comes from inside the
chosen interval. A collision with the central level is counted once.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceOnto

open Set Filter Topology TraceValley TraceSignature

set_option autoImplicit false
noncomputable section


variable {a l r t : ℝ} {g : ℝ → ℝ} {N : Set ℝ}

theorem surj (v : Valley g a l r) (lo : g a+t ≤ g l) (hi : g a+t ≤ g r) :
    ∀ z ∈ realRoots t, ∃ x ∈ Icc l r, g x = g a+t ∧ coord g a x = z := by
  intro z hz
  have val : z^2 = t := hz
  have h : g a ≤ g a + t := le_add_of_nonneg_right (val ▸ sq_nonneg z)
  rcases le_or_gt z 0 with sign|sign
  · have inc : Icc l a ⊆ Icc l r := Icc_subset_Icc le_rfl v.hi.le
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc' v.lo.le (v.cont.mono inc)
      (show g a+t ∈ Icc _ _ from ⟨h,lo⟩)
    refine ⟨x,inc hx,e,?_⟩
    rw [coord,if_pos hx.2,e,add_sub_cancel_left,← val,Real.sqrt_sq_eq_abs,
      abs_of_nonpos sign,neg_neg]
  have inc : Icc a r ⊆ Icc l r := Icc_subset_Icc v.lo.le le_rfl
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc v.hi.le (v.cont.mono inc)
    (show g a+t ∈ Icc _ _ from ⟨h,hi⟩)
  have lt : a < x := hx.1.lt_of_ne fun eq =>
    (sq_pos_of_pos sign).ne' (by rw [eq] at e; linarith)
  refine ⟨x,inc hx,e,?_⟩
  rw [coord,if_neg lt.not_ge,e,add_sub_cancel_left,← val,Real.sqrt_sq_eq_abs,
    abs_of_pos sign]

theorem near (v : Valley g a l r) (h : N ∈ 𝓝 a) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ realRoots t,
      ∃ x ∈ N, g x = g a+t ∧ coord g a x = z := by
  have root : Icc l r ∈ 𝓝 a := Icc_mem_nhds v.lo v.hi
  obtain ⟨b,c,_,nb,sub⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem h root)
  obtain ⟨lo,hi⟩ := Icc_mem_nhds_iff.mp nb
  have small : Icc b c ⊆ Icc l r := sub.trans inter_subset_right
  have edges := Icc_subset_Icc_iff (lo.trans hi).le |>.mp small
  have w : Valley g a b c :=
    ⟨lo,hi,v.cont.mono small,v.left.mono (Icc_subset_Icc edges.1 le_rfl),
      v.right.mono (Icc_subset_Icc le_rfl edges.2)⟩
  have u := w.left (left_mem_Icc.mpr lo.le) (right_mem_Icc.mpr lo.le) lo
  have d := w.right (left_mem_Icc.mpr hi.le) (right_mem_Icc.mpr hi.le) hi
  filter_upwards [ge_mem_nhds (sub_pos.mpr u),ge_mem_nhds (sub_pos.mpr d)] with t ht kt
  intro z hz
  obtain ⟨x,hx,e⟩ := surj w (by linarith) (by linarith) z hz
  exact ⟨x,(sub hx).1,e⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceOnto
