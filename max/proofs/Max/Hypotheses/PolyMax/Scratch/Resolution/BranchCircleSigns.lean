import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleEdit

/-! # An unfolding with three sign changes in the reduced field

For each small positive h, a purely radial edit and strength change
give the first-variation numerator 63 t (3 h² − b(t)). Its values
alternate at −h, −h/2, h/2 and h, and these strict inequalities
persist on the true scalar equation for small positive edit size.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSigns

open Electrostatics BranchCircleData BranchCircleInverse BranchCircleApproach BranchCirclePath
open BranchCircleFrame BranchCircleVariation BranchCircleEdit BranchCircleTerms Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def direction (h : ℝ) : Space := WithLp.toLp 2 ![21*h^2-4,12*h^2-52/7,0]

def Alternate (f : ℝ → ℝ) (h : ℝ) :=
  0 < f (-h) ∧ f (-(h/2)) < 0 ∧ 0 < f (h/2) ∧ f h < 0

def test (h t : ℝ) := 63*t*(3*h^2-bump t)

theorem changes {h : ℝ} (pos : 0 < h) (small : h ≤ 1/16) : Alternate (test h) h := by
  have high : 3*h^2-bump h < 0 := by
    have eq := (arc (t := h) (by rw [abs_of_pos pos]; linarith)).2.2
    nlinarith [sq_pos_of_pos pos,sq_nonneg (bump h)]
  have low : 0 < 3*h^2-bump (h/2) := by
    have eq := (narrow (t := h/2) (by rw [abs_of_pos (by positivity)]; linarith)).2.1
    nlinarith [sq_pos_of_pos pos]
  have neg (t : ℝ) : test h (-t) = -test h t := by simp [test,bump]
  have out : test h h < 0 := mul_neg_of_pos_of_neg (by positivity) high
  have mid : 0 < test h (h/2) := mul_pos (by positivity) low
  rw [Alternate,neg,neg]
  exact ⟨neg_pos.mpr out,neg_lt_zero.mpr mid,mid,out⟩

theorem sign {f : ℝ → ℝ} {a c : ℝ} (df : HasDerivAt f a 0) (zero : f 0 = 0)
    (pos : 0 < c*a) : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < c*f s := by
  have lim := (hasDerivAt_iff_tendsto_slope.mp df).mono_left (nhdsGT_le_nhdsNE 0)
  filter_upwards [(tendsto_const_nhds.mul lim).eventually (lt_mem_nhds pos),
    self_mem_nhdsWithin] with s hs sp
  change 0 < c*slope f 0 s at hs
  rw [slope_def_field,sub_zero,zero,sub_zero,← mul_div_assoc] at hs
  simpa using (lt_div_iff₀ (show 0 < s from sp)).mp hs

variable {C : BranchCircleChart.Chart 0} (H : Chart C)

theorem response_sign :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ h c : ℝ, 0 < c*test h t → ∀ᶠ s in 𝓝[>] (0:ℝ),
      0 < c*response H (reference+s • edit (direction h),t) := by
  have zero : BranchCircleField.value p (q 0) 0 = 0 := by rw [value,mul_zero]
  have ct : Tendsto (fun t : ℝ => (reference,t)) (𝓝 0) (𝓝 (reference,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [formula H frame zero,circle H frame zero,
    ct.eventually ((analytic H).eventually (by simp)),
    eventually_lt_nhds (by norm_num : (0:ℝ) < 1/16),
    eventually_gt_nhds (by norm_num : (-1:ℝ)/16 < 0)] with t eq hz smooth hi lo h c pos
  have near : |t| ≤ 1/16 := abs_le.mpr ⟨by linarith,hi.le⟩
  have a : 0 < 1-8*bump t := by linarith [(narrow near).2.2]
  have b : 0 < BranchCircleFrame.scale t := by
    linarith [(positive (t := t) (by linarith)).1]
  have dp : 0 < den t := mul_pos a (pow_pos b _)
  let d := edit (direction h)
  have g : den t * variation H d t = test h t := by
    rw [eq]
    obtain ⟨f,g,l⟩ := BranchCircleEdit.first (direction h)
    unfold d
    rw [f,g,l]
    norm_num [direction,numerator,test,Matrix.cons_val_two]
    ring
  let line := fun s : ℝ => (reference+s • d,t)
  have ref : line 0 = (reference,t) := by simp [line]
  have dl : HasDerivAt line (d,0) 0 := by
    simpa [line] using! ((((hasDerivAt_id' (0:ℝ)).smul_const d).const_add reference).prodMk
      (hasDerivAt_const 0 t))
  rw [← ref] at smooth
  have dr := (smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dl
  rw [ref] at dr
  refine sign dr (by simpa [line,reference] using hz.2) ?_
  change 0 < c * variation H d t
  rw [← g,mul_left_comm] at pos
  exact pos_of_mul_pos_right pos dp.le

theorem pattern :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ),
      Alternate (fun t => response H (reference+s • edit (direction h),t)) h := by
  obtain ⟨r,rp,sub⟩ := Metric.eventually_nhds_iff.mp (response_sign H)
  filter_upwards [self_mem_nhdsWithin,
    ((eventually_lt_nhds rp).and (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/16)))
      |>.filter_mono nhdsWithin_le_nhds] with h hp hi
  change 0 < h at hp
  obtain ⟨a,b,c,d⟩ := changes hp hi.2.le
  have near {x : ℝ} (lo : -h ≤ x) (up : x ≤ h) : dist x 0 < r := by
    rw [Real.dist_eq,sub_zero]
    exact (abs_le.mpr ⟨lo,up⟩).trans_lt hi.1
  filter_upwards [sub (near le_rfl (by linarith)) h 1 (by simpa),
    sub (near (x := -(h/2)) (by linarith) (by linarith)) h (-1) (by simpa),
    sub (near (x := h/2) (by linarith) (by linarith)) h 1 (by simpa),
    sub (near (by linarith) le_rfl) h (-1) (by simpa)] with s sa sb sc sd
  exact ⟨by simpa using sa,by simpa using sb,by simpa using sc,by simpa using sd⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSigns
