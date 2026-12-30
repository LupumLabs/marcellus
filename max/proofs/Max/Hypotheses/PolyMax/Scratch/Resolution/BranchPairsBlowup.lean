import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsMargin

/-! # Uniform normalized field on bounded multiples of the collision scale

The limiting signed polynomial controls the entire real interval.
The factorization uses no division by t or h, even when testing
joint convergence along paths with arbitrary relative rates.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsBlowup

open BranchPairsScale BranchPairsTarget BranchPairsTaylor Filter Topology Set Metric

set_option autoImplicit false
noncomputable section

abbrev W := (ℝ × ℝ) × ℝ

theorem joint (m : ℕ) :
    ∃ R : W → ℝ, ∀ y : ℝ, ContinuousAt R (0,y) ∧ R (0,y) = odd m y ∧
      ∀ᶠ w : W in 𝓝 (0,y),
        axial m w.1.1 w.1.2 (w.1.2*w.2) = size m w.1.1 w.1.2 * R w := by
  obtain ⟨G,cg,eq⟩ := BranchPairsSource.extract m
  let v := fun w : W => w.2^2/(1+(w.1.2*w.2)^2)
  let u := fun w : W => arg w.1.1 (w.1.2*w.2)
  let R := fun w : W => w.2 * atom 1 ((w.1.2*w.2)^2) * G (v w,u w)
  refine ⟨R,fun y => ⟨?_,?_,?_⟩⟩
  · have cv : ContinuousAt v (0,y) := by unfold v; fun_prop (disch := positivity)
    have cu : ContinuousAt u (0,y) := by unfold u arg; fun_prop (disch := positivity)
    have a : ContinuousAt (fun w : W => atom 1 ((w.1.2*w.2)^2)) (0,y) :=
      (show ContinuousAt (atom 1) (((0:ℝ × ℝ).2*y)^2) by
        simpa using (smooth 1).continuousAt).comp (x := (0,y))
          (f := fun w : W => (w.1.2*w.2)^2) (by fun_prop)
    have z : ContinuousAt G (v (0,y),u (0,y)) := by
      simp only [v,u,arg,Prod.snd_zero,Prod.fst_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),
        add_zero,div_one]
      exact (cg _).1.continuousAt
    exact (continuousAt_snd.mul a).mul (z.comp (f := fun w => (v w,u w)) (cv.prodMk_nhds cu))
  · simp [R,v,u,arg,odd,atom,(cg _).2]
  have cu : ContinuousAt u (0,y) := by unfold u arg; fun_prop (disch := positivity)
  have lim : Tendsto u (𝓝 (0,y)) (𝓝 0) := by simpa [u,arg] using cu.tendsto
  filter_upwards [lim.eventually eq] with w hw
  have rel : u w = w.1.1*w.1.2^2*v w := by unfold u arg v; ring
  change 2*(w.1.2*w.2)*atom 1 ((w.1.2*w.2)^2)*BranchPairsSource.value
    m (w.1.1*w.1.2^2) (u w) = _
  rw [hw _ _ rel]
  unfold size R
  ring

theorem uniform (m : ℕ) (A : ℝ) :
    ∃ B > 0, ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 → ∀ z : ℝ,
      |z| ≤ A*w.2 → |axial m w.1 w.2 z| < size m w.1 w.2 * B := by
  obtain ⟨R,cr⟩ := joint m
  have cont : ContinuousOn (fun y => |R (0,y)|) (Icc (-A) A) := fun y _ =>
    (((cr y).1.comp (f := fun y => (0,y)) (continuousAt_const.prodMk_nhds continuousAt_id)).abs
      ).continuousWithinAt
  obtain ⟨b,hb⟩ := (isCompact_Icc.image_of_continuousOn cont).bddAbove
  let B := max b 0 + 1
  have all : ∀ᶠ w : ℝ × ℝ in 𝓝 0, ∀ y ∈ Icc (-A) A, 0 < w.1 → 0 < w.2 →
      |axial m w.1 w.2 (w.2*y)| < size m w.1 w.2 * B := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    have le : |R (0,y)| ≤ b := hb (mem_image_of_mem _ hy)
    have lt : |R (0,y)| < B := (le.trans (le_max_left ..)).trans_lt (lt_add_one _)
    filter_upwards [(cr y).2.2,(cr y).1.abs.eventually (gt_mem_nhds lt)] with w e l tp hp
    rw [e,abs_mul,abs_of_pos (BranchPairsMargin.positive m tp hp)]
    exact mul_lt_mul_of_pos_left l (BranchPairsMargin.positive m tp hp)
  refine ⟨B,by unfold B; positivity,?_⟩
  filter_upwards [all] with w hw tp hp z hz
  have near : |z/w.2| ≤ A := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hz
  simpa only [mul_div_cancel₀ _ hp.ne'] using hw _ (abs_le.mp near) tp hp

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsBlowup
