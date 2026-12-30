import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsScale
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsMargin
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Counting the remaining roots after the central band is cleared

The response is increasing on each flank. Zeros on opposite flanks
would force a zero inside the cleared band. Large fixed normalized
heights have opposite signs, even after any fixed multiple of the
field-scale error.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsFlanks

open BranchPairsTarget BranchPairsScale Filter Topology Set Finset Polynomial

set_option autoImplicit false
noncomputable section

theorem unique {R r : ℝ} {f : ℝ → ℝ} (rp : 0 ≤ r) (le : r ≤ R)
    (ct : ContinuousOn f (Icc (-R) R)) (away : ∀ z, |z| ≤ r → f z ≠ 0)
    (rise : ∀ z, r ≤ |z| → |z| ≤ R → 0 < deriv f z) :
    {z ∈ Icc (-R) R | f z = 0}.Subsingleton := by
  have left : StrictMonoOn f (Icc (-R) (-r)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (ct.mono (Icc_subset_Icc le_rfl (by linarith)))
    intro z hz
    obtain ⟨lo,hi⟩ := interior_subset hz
    exact rise _ (le_abs.mpr (.inr (by linarith))) (abs_le.mpr ⟨lo,by linarith⟩)
  have right : StrictMonoOn f (Icc r R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (ct.mono (Icc_subset_Icc (by linarith) le_rfl))
    intro z hz
    obtain ⟨lo,hi⟩ := interior_subset hz
    exact rise _ (le_abs.mpr (.inl lo)) (abs_le.mpr ⟨by linarith,hi⟩)
  have step {x y : ℝ} (hx : x ∈ Icc (-R) R) (ex : f x = 0)
      (hy : y ∈ Icc (-R) R) (ey : f y = 0) (lt : x < y) : False := by
    have bigx := lt_of_not_ge fun h => away x h ex
    have bigy := lt_of_not_ge fun h => away y h ey
    rcases lt_abs.mp bigx with u|u
    · exact (right ⟨u.le,hx.2⟩ ⟨(u.trans lt).le,hy.2⟩ lt).ne (ex.trans ey.symm)
    rcases lt_abs.mp bigy with v|v
    · have a := left ⟨hx.1,by linarith⟩ ⟨by linarith,le_rfl⟩ (by linarith : x < -r)
      have b := right ⟨le_rfl,le⟩ ⟨v.le,hy.2⟩ v
      rw [ex] at a
      rw [ey] at b
      obtain ⟨z,hz,eq⟩ := intermediate_value_Icc' (neg_le_self rp)
        (ct.mono (Icc_subset_Icc (neg_le_neg le) le)) ⟨b.le,a.le⟩
      exact away z (abs_le.mpr hz) eq
    exact (left ⟨hx.1,by linarith⟩ ⟨hy.1,by linarith⟩ lt).ne (ex.trans ey.symm)
  rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩
  exact le_antisymm (le_of_not_gt (step hy ey hx ex)) (le_of_not_gt (step hx ex hy ey))

theorem high (m : ℕ) (M : ℝ) : ∃ Y > 0, M < odd m Y := by
  let Y := max M (2*(m:ℝ))+1
  have pos : 0 < Y := by unfold Y; positivity
  have large : 2*(m:ℝ)+1 ≤ Y := add_le_add_left (le_max_right ..) _
  refine ⟨Y,pos,((le_max_left M (2*(m:ℝ))).trans_lt (lt_add_one _)).trans_le ?_⟩
  rw [odd,target,eval_prod]
  apply le_mul_of_one_le_right pos.le
  apply Finset.one_le_prod
  intro i hi
  have h : (i:ℝ)+1 ≤ m := by exact_mod_cast Finset.mem_range.mp hi
  rw [eval_sub,eval_X,eval_C]
  unfold cut
  nlinarith [sq_nonneg ((i:ℝ)*2+2)]

theorem tests (m : ℕ) (M : ℝ) :
    ∃ Y > 0, ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      M*size m w.1 w.2 < axial m w.1 w.2 (w.2*Y) := by
  obtain ⟨Y,yp,high⟩ := high m M
  obtain ⟨R,c,eq,lim⟩ := scaled m Y
  refine ⟨Y,yp,?_⟩
  filter_upwards [lim,c.continuousAt.eventually (lt_mem_nhds (high.trans_eq eq.symm))]
    with w hw less tp hp
  rw [hw,mul_comm M]
  exact mul_lt_mul_of_pos_left less (BranchPairsMargin.positive m tp hp)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsFlanks
