import Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage.Controls

/-! Order-zero physical controls on the five-cell patch. The weak trial is the field
`(T(x) p'(y), -T'(x) p(y))`, `p(y) = y (1/2 - y)`, on `[0, 3/2] × [0, 1/2]`, `T` the tent of
height one at `x = 1`, and zero elsewhere. It is defined on two boxes, the lower half of the coarse
cell and the lower-left fine cell, without a common C¹ stream; a box Green identity on each puts it
in `RT0Weak.weakKernel`. -/

open MeasureTheory Set

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage.OrderZero

open RectangularSweep RectangularSweep.RT0BudgetGeometry
open RectangularSweep.Reflection (V square)
open OldOptimum (Faces)
open FrozenTrace (Square gradient dot)
open Controls.RT0Frozen (gradXY gradXY_ae gradXY_mem xyMeans xyMeans_eq_projection)

noncomputable section

section Integrals

/-- A polynomial of degree at most four. -/
def quartic (c₀ c₁ c₂ c₃ c₄ y : ℝ) : ℝ := c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4

private theorem quartic_continuous (c₀ c₁ c₂ c₃ c₄ : ℝ) : Continuous (quartic c₀ c₁ c₂ c₃ c₄) := by
  unfold quartic
  fun_prop

private theorem integral_quartic (a b c₀ c₁ c₂ c₃ c₄ : ℝ) :
    ∫ y in a..b, quartic c₀ c₁ c₂ c₃ c₄ y =
      (c₀ * b + c₁ * b ^ 2 / 2 + c₂ * b ^ 3 / 3 + c₃ * b ^ 4 / 4 + c₄ * b ^ 5 / 5) -
        (c₀ * a + c₁ * a ^ 2 / 2 + c₂ * a ^ 3 / 3 + c₃ * a ^ 4 / 4 + c₄ * a ^ 5 / 5) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    have h := (((((hasDerivAt_id x).const_mul c₀).add ((hasDerivAt_pow 2 x).const_mul (c₁ / 2))).add
      ((hasDerivAt_pow 3 x).const_mul (c₂ / 3))).add ((hasDerivAt_pow 4 x).const_mul (c₃ / 4))).add
      ((hasDerivAt_pow 5 x).const_mul (c₄ / 5))
    convert h using 1
    · funext y
      simp only [id, Pi.add_apply]
      ring
    · norm_num [quartic]
      ring
  · exact (quartic_continuous _ _ _ _ _).intervalIntegrable _ _

private theorem box_measurable (a b c d : ℝ) : MeasurableSet (Ioc a b ×ℂ Ioc c d) :=
  (measurableSet_Ioc.prod measurableSet_Ioc).preimage Complex.measurableEquivRealProd.measurable

private theorem box_integrable {a b c d : ℝ} {f : ℂ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Ioc a b ×ℂ Ioc c d) :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)).mono_set
    fun _ hz => ⟨Ioc_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2⟩

/-- Two separated terms integrate factor by factor on a box. -/
private theorem box_pair {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {g₁ h₁ g₂ h₂ : ℝ → ℝ}
    (hg₁ : Continuous g₁) (hh₁ : Continuous h₁) (hg₂ : Continuous g₂) (hh₂ : Continuous h₂) :
    ∫ z in Ioc a b ×ℂ Ioc c d, (g₁ z.re * h₁ z.im + g₂ z.re * h₂ z.im) =
      (∫ x in a..b, g₁ x) * (∫ y in c..d, h₁ y) + (∫ x in a..b, g₂ x) * ∫ y in c..d, h₂ y := by
  have sep (g h : ℝ → ℝ) : ∫ z in Ioc a b ×ℂ Ioc c d, g z.re * h z.im =
      (∫ x in a..b, g x) * ∫ y in c..d, h y := by
    rw [RectGrid.integral_reProdIm_eq_prod, intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hcd]
    exact setIntegral_prod_mul g h _ _
  rw [integral_add (box_integrable (by fun_prop)) (box_integrable (by fun_prop)), sep, sep]

end Integrals

section Trial

/-- The trial field `(x (1/2 - 2y), -y (1/2 - y))` on the lower half of the coarse cell. -/
def coarseRot (z : ℂ) : ℂ := ⟨z.re * (1 / 2 - 2 * z.im), -(z.im * (1 / 2 - z.im))⟩

/-- The trial field `((3 - 2x) (1/2 - 2y), 2 y (1/2 - y))` on the lower-left fine cell. -/
def fineRot (z : ℂ) : ℂ := ⟨(3 - 2 * z.re) * (1 / 2 - 2 * z.im), 2 * (z.im * (1 / 2 - z.im))⟩

/-- The lower half `(0, 1] × (0, 1/2]` of the coarse cell. -/
def lowerCoarse : Set ℂ := Ioc 0 1 ×ℂ Ioc 0 (1 / 2)

/-- The trial rotation on the plane: `coarseRot` and `fineRot` on their boxes, zero elsewhere. -/
def trialFun : ℂ → ℂ := lowerCoarse.indicator coarseRot + (square 1).cell.indicator fineRot

private theorem coarseRot_smooth : ContDiff ℝ 1 coarseRot := by
  change ContDiff ℝ 1 (fun z => Complex.equivRealProdCLM.symm (_, _))
  have hx : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  have hy : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
  fun_prop

private theorem fineRot_smooth : ContDiff ℝ 1 fineRot := by
  change ContDiff ℝ 1 (fun z => Complex.equivRealProdCLM.symm (_, _))
  have hx : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  have hy : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
  fun_prop

private theorem coarseRot_div (z : ℂ) : planarDivergence coarseRot z = 0 := by
  have dx := Complex.reCLM.hasFDerivAt (x := z)
  have dy := Complex.imCLM.hasFDerivAt (x := z)
  have d := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
    ((dx.mul ((dy.const_mul 2).const_sub (1 / 2))).prodMk ((dy.mul (dy.const_sub (1 / 2))).neg))
  change HasFDerivAt coarseRot _ z at d
  simp [planarDivergence, d.fderiv]
  ring

private theorem fineRot_div (z : ℂ) : planarDivergence fineRot z = 0 := by
  have dx := Complex.reCLM.hasFDerivAt (x := z)
  have dy := Complex.imCLM.hasFDerivAt (x := z)
  have d := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
    ((((dx.const_mul 2).const_sub 3).mul ((dy.const_mul 2).const_sub (1 / 2))).prodMk
      ((dy.mul (dy.const_sub (1 / 2))).const_mul 2))
  change HasFDerivAt fineRot _ z at d
  simp [planarDivergence, d.fderiv]
  ring

private theorem memLp_of_continuous {f : ℂ → ℂ} (hf : Continuous f) (i : Cell) :
    MemLp f 2 (volume.restrict (square i).cell) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
    ((square i).integrable_cell (hf.norm.pow 2).continuousOn)

private theorem trial_memLp (i : Cell) : MemLp trialFun 2 (volume.restrict (square i).cell) :=
  ((memLp_of_continuous coarseRot_smooth.continuous i).indicator (box_measurable _ _ _ _)).add
    ((memLp_of_continuous fineRot_smooth.continuous i).indicator (box_measurable _ _ _ _))

/-- The trial as a broken physical field. -/
def trialField : Broken V := WithLp.toLp 2 fun i => (trial_memLp i).toLp trialFun

theorem trialField_ae (i : Cell) :
    (trialField i : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] trialFun :=
  (trial_memLp i).coeFn_toLp

private theorem cell_mem {i : Cell} {z : ℂ} (hz : z ∈ (square i).cell) :
    z.re ∈ Ioc (square i).left ((square i).left + (square i).side) ∧
      z.im ∈ Ioc (square i).bottom ((square i).bottom + (square i).side) := hz

private theorem lowerCoarse_subset : lowerCoarse ⊆ (square 0).cell := by
  intro z hz
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hz
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [square, Square.right, Square.top] <;> linarith

private theorem not_lowerCoarse {z : ℂ} (h : 1 < z.re ∨ 1 / 2 < z.im) : z ∉ lowerCoarse := by
  rintro ⟨⟨_, h₁⟩, _, h₂⟩
  rcases h with h | h <;> linarith

private theorem not_fine {z : ℂ} (h : z.re ≤ 1 ∨ 3 / 2 < z.re ∨ 1 / 2 < z.im) :
    z ∉ (square 1).cell := by
  intro hz
  obtain ⟨⟨h₁, h₂⟩, _, h₃⟩ := cell_mem hz
  norm_num [square] at h₁ h₂ h₃
  rcases h with h | h | h <;> linarith

private theorem lowerCoarse_measurable : MeasurableSet lowerCoarse := box_measurable _ _ _ _

private theorem cell_measurable (i : Cell) : MeasurableSet (square i).cell := box_measurable _ _ _ _

private theorem dot_indicator (v w : ℂ) (p : Prop) [Decidable p] :
    dot v (if p then w else 0) = if p then dot v w else 0 := by
  split_ifs <;> simp [dot]

/-- On the coarse cell the trial is `coarseRot` on `lowerCoarse` and zero above it. -/
private theorem dot_cell_zero (G : ℂ → ℂ) :
    ∫ z in (square 0).cell, dot (G z) (trialFun z) =
      ∫ z in lowerCoarse, dot (G z) (coarseRot z) := by
  calc ∫ z in (square 0).cell, dot (G z) (trialFun z)
        = ∫ z in (square 0).cell, lowerCoarse.indicator (fun z => dot (G z) (coarseRot z)) z := by
          refine setIntegral_congr_fun (cell_measurable 0) fun z hz => ?_
          have h := cell_mem hz
          norm_num [square] at h
          have hf : z ∉ (square 1).cell := not_fine (Or.inl h.1.2)
          simp only [trialFun, Pi.add_apply, indicator, hf, if_false, add_zero, dot_indicator]
    _ = _ := by
          rw [setIntegral_indicator lowerCoarse_measurable, inter_eq_right.mpr lowerCoarse_subset]

/-- On the lower-left fine cell the trial is `fineRot`. -/
private theorem dot_cell_one (G : ℂ → ℂ) :
    ∫ z in (square 1).cell, dot (G z) (trialFun z) =
      ∫ z in (square 1).cell, dot (G z) (fineRot z) := by
  refine setIntegral_congr_fun (cell_measurable 1) fun z hz => ?_
  have h := cell_mem hz
  norm_num [square] at h
  have hc : z ∉ lowerCoarse := not_lowerCoarse (Or.inl h.1.1)
  simp only [trialFun, Pi.add_apply, indicator, hc, hz, if_false, if_true, zero_add]

private theorem dot_cell_vanish (G : ℂ → ℂ) {i : Cell}
    (hi : ∀ z ∈ (square i).cell, z ∉ lowerCoarse ∧ z ∉ (square 1).cell) :
    ∫ z in (square i).cell, dot (G z) (trialFun z) = 0 := by
  refine (setIntegral_congr_fun (cell_measurable i) fun z hz => ?_).trans (integral_zero _ _)
  obtain ⟨hc, hf⟩ := hi z hz
  simp [trialFun, indicator, hc, hf, dot]

private theorem vanish_two : ∀ z ∈ (square 2).cell, z ∉ lowerCoarse ∧ z ∉ (square 1).cell := by
  intro z hz
  have h := cell_mem hz
  norm_num [square, Matrix.cons_val_two] at h
  exact ⟨not_lowerCoarse (Or.inl (by linarith [h.1.1])),
    not_fine (Or.inr (Or.inl (by linarith [h.1.1])))⟩

private theorem vanish_three : ∀ z ∈ (square 3).cell, z ∉ lowerCoarse ∧ z ∉ (square 1).cell := by
  intro z hz
  have h := cell_mem hz
  norm_num [square, Matrix.cons_val_three] at h
  exact ⟨not_lowerCoarse (Or.inl (by linarith [h.1.1])),
    not_fine (Or.inr (Or.inl (by linarith [h.1.1])))⟩

private theorem vanish_four : ∀ z ∈ (square 4).cell, z ∉ lowerCoarse ∧ z ∉ (square 1).cell := by
  intro z hz
  have h := cell_mem hz
  norm_num [square, Matrix.cons_val_four] at h
  exact ⟨not_lowerCoarse (Or.inr (by linarith [h.2.1])),
    not_fine (Or.inr (Or.inr (by linarith [h.2.1])))⟩

private theorem sum_cells (f : Cell → ℝ) : ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-- The pairing of any broken field with the trial reduces to the two polynomial boxes. -/
private theorem inner_trial {v : Broken V} {G : Cell → ℂ → ℂ}
    (hv : ∀ i, (v i : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] G i) :
    inner ℝ v trialField = (∫ z in lowerCoarse, dot (G 0 z) (coarseRot z)) +
      ∫ z in (square 1).cell, dot (G 1 z) (fineRot z) := by
  have hcell (i : Cell) : inner ℝ (v i) (trialField i) =
      ∫ z in (square i).cell, dot (G i z) (trialFun z) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv i, trialField_ae i] with z hg ht
    rw [hg, ht]
    simp [dot, Complex.inner, Complex.mul_re, mul_comm]
  rw [PiLp.inner_apply, sum_cells, hcell, hcell, hcell, hcell, hcell, dot_cell_zero, dot_cell_one,
    dot_cell_vanish _ vanish_two, dot_cell_vanish _ vanish_three, dot_cell_vanish _ vanish_four]
  ring

/-- Box Green identity for a C¹ divergence-free field against a C¹ potential. -/
private theorem box_green {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {w : ℂ → ℂ}
    (hw : ContDiff ℝ 1 w) (hdiv : ∀ z, planarDivergence w z = 0) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    ∫ z in Ioc a b ×ℂ Ioc c d, dot (gradient φ z) (w z) =
      ((∫ y in c..d, φ ⟨b, y⟩ * (w ⟨b, y⟩).re) - ∫ y in c..d, φ ⟨a, y⟩ * (w ⟨a, y⟩).re) +
        ((∫ x in a..b, φ ⟨x, d⟩ * (w ⟨x, d⟩).im) - ∫ x in a..b, φ ⟨x, c⟩ * (w ⟨x, c⟩).im) := by
  let F := fun z => φ z • w z
  have hF : ContDiff ℝ 1 F := hφ.smul hw
  have hproduct (z : ℂ) : dot (gradient φ z) (w z) = planarDivergence F z := by
    have h := hdiv z
    simp only [planarDivergence] at h
    simp only [F, planarDivergence, dot, gradient,
      fderiv_fun_smul (hφ.differentiable one_ne_zero z) (hw.differentiable one_ne_zero z),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    linear_combination (-(φ z)) * h
  have hbox := integral_planarDivergence_box (F := F) hab hcd isOpen_univ (subset_univ _)
    hF.contDiffOn
  simp only [F, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hbox
  rw [← hbox, setIntegral_congr_set (RectGrid.reProdIm_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc)]
  exact integral_congr_ae (Filter.Eventually.of_forall hproduct)

private theorem cell_one_box : (square 1).cell = Ioc 1 (3 / 2) ×ℂ Ioc 0 (1 / 2) := by
  simp only [square, Square.cell, Square.right, Square.top, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  norm_num

/-- The trial rotation annihilates every measured gradient. -/
theorem trialField_mem_weakKernel : trialField ∈ RT0Weak.weakKernel := by
  rw [RT0Weak.weakKernel_iff]
  intro φ hφ
  rw [inner_trial (G := fun _ => gradient φ) (RT0Weak.gradientField_ae φ hφ), cell_one_box,
    lowerCoarse,
    box_green (by norm_num) (by norm_num) coarseRot_smooth coarseRot_div hφ,
    box_green (by norm_num) (by norm_num) fineRot_smooth fineRot_div hφ]
  simp only [coarseRot, fineRot]
  norm_num

end Trial

section Values

/-- `∫ quartic` over `[a, b]` by its antiderivative. -/
def quarticInt (c₀ c₁ c₂ c₃ c₄ a b : ℝ) : ℝ :=
  (c₀ * b + c₁ * b ^ 2 / 2 + c₂ * b ^ 3 / 3 + c₃ * b ^ 4 / 4 + c₄ * b ^ 5 / 5) -
    (c₀ * a + c₁ * a ^ 2 / 2 + c₂ * a ^ 3 / 3 + c₃ * a ^ 4 / 4 + c₄ * a ^ 5 / 5)

/-- A sum of two separated quartic terms integrates exactly on a box. -/
private theorem box_eval {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (f : ℂ → ℝ)
    (p₀ p₁ p₂ p₃ p₄ q₀ q₁ q₂ q₃ q₄ r₀ r₁ r₂ r₃ r₄ s₀ s₁ s₂ s₃ s₄ : ℝ)
    (hf : ∀ z, f z = quartic p₀ p₁ p₂ p₃ p₄ z.re * quartic q₀ q₁ q₂ q₃ q₄ z.im +
      quartic r₀ r₁ r₂ r₃ r₄ z.re * quartic s₀ s₁ s₂ s₃ s₄ z.im) :
    ∫ z in Ioc a b ×ℂ Ioc c d, f z =
      quarticInt p₀ p₁ p₂ p₃ p₄ a b * quarticInt q₀ q₁ q₂ q₃ q₄ c d +
        quarticInt r₀ r₁ r₂ r₃ r₄ a b * quarticInt s₀ s₁ s₂ s₃ s₄ c d := by
  rw [show f = fun z => quartic p₀ p₁ p₂ p₃ p₄ z.re * quartic q₀ q₁ q₂ q₃ q₄ z.im +
      quartic r₀ r₁ r₂ r₃ r₄ z.re * quartic s₀ s₁ s₂ s₃ s₄ z.im from funext hf,
    box_pair hab hcd (quartic_continuous _ _ _ _ _) (quartic_continuous _ _ _ _ _)
      (quartic_continuous _ _ _ _ _) (quartic_continuous _ _ _ _ _)]
  simp only [integral_quartic, quarticInt]

/-- The same evaluation on a physical cell. -/
private theorem cell_eval (i : Cell) (f : ℂ → ℝ)
    (p₀ p₁ p₂ p₃ p₄ q₀ q₁ q₂ q₃ q₄ r₀ r₁ r₂ r₃ r₄ s₀ s₁ s₂ s₃ s₄ : ℝ)
    (hf : ∀ z, f z = quartic p₀ p₁ p₂ p₃ p₄ z.re * quartic q₀ q₁ q₂ q₃ q₄ z.im +
      quartic r₀ r₁ r₂ r₃ r₄ z.re * quartic s₀ s₁ s₂ s₃ s₄ z.im) :
    ∫ z in (square i).cell, f z =
      quarticInt p₀ p₁ p₂ p₃ p₄ (square i).left ((square i).left + (square i).side) *
          quarticInt q₀ q₁ q₂ q₃ q₄ (square i).bottom ((square i).bottom + (square i).side) +
        quarticInt r₀ r₁ r₂ r₃ r₄ (square i).left ((square i).left + (square i).side) *
          quarticInt s₀ s₁ s₂ s₃ s₄ (square i).bottom ((square i).bottom + (square i).side) :=
  box_eval (by simp only [Square.right]; linarith [(square i).side_pos])
    (by simp only [Square.top]; linarith [(square i).side_pos]) f
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf

/-- The squared norm of a broken field from one pointwise representative per cell. -/
private theorem norm_sq_of_ae {v : Broken V} {G : Cell → ℂ → ℂ}
    (hv : ∀ i, (v i : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] G i) :
    ‖v‖ ^ 2 = ∑ i, ∫ z in (square i).cell, dot (G i z) (G i z) := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv i] with z h
  rw [h, real_inner_self_eq_norm_sq, Complex.sq_norm, Complex.normSq_apply]
  rfl

/-- The trial energy is `23/960`. -/
theorem trialField_norm_sq : ‖trialField‖ ^ 2 = 23 / 960 := by
  rw [← real_inner_self_eq_norm_sq, inner_trial (G := fun _ => trialFun) trialField_ae]
  have h0 : ∫ z in lowerCoarse, dot (trialFun z) (coarseRot z) =
      ∫ z in lowerCoarse, dot (coarseRot z) (coarseRot z) := by
    refine setIntegral_congr_fun lowerCoarse_measurable fun z hz => ?_
    have hf : z ∉ (square 1).cell := not_fine (Or.inl hz.1.2)
    simp only [trialFun, Pi.add_apply, indicator, hz, hf, if_true, if_false, add_zero]
  have h1 : ∫ z in (square 1).cell, dot (trialFun z) (fineRot z) =
      ∫ z in (square 1).cell, dot (fineRot z) (fineRot z) := by
    refine setIntegral_congr_fun (cell_measurable 1) fun z hz => ?_
    have h := cell_mem hz
    norm_num [square] at h
    have hc : z ∉ lowerCoarse := not_lowerCoarse (Or.inl h.1.1)
    simp only [trialFun, Pi.add_apply, indicator, hz, hc, if_true, if_false, zero_add]
  rw [h0, h1, cell_one_box, lowerCoarse,
    box_eval (by norm_num) (by norm_num) _ 0 0 1 0 0 (1 / 4) (-2) 4 0 0 1 0 0 0 0 0 0 (1 / 4) (-1) 1
      (fun z => by simp only [dot, coarseRot, quartic]; ring),
    box_eval (by norm_num) (by norm_num) _ 9 (-12) 4 0 0 (1 / 4) (-2) 4 0 0 4 0 0 0 0 0 0 (1 / 4)
      (-1) 1 (fun z => by simp only [dot, fineRot, quartic]; ring)]
  norm_num [quarticInt]

/-- The measured source energy is `10/3`. -/
theorem gradXY_norm_sq : ‖gradXY‖ ^ 2 = 10 / 3 := by
  have hdot (z : ℂ) : dot (⟨z.im, z.re⟩ : ℂ) ⟨z.im, z.re⟩ =
      quartic 0 0 1 0 0 z.re * quartic 1 0 0 0 0 z.im +
        quartic 1 0 0 0 0 z.re * quartic 0 0 1 0 0 z.im := by
    simp only [dot, quartic]
    ring
  rw [norm_sq_of_ae (G := fun _ z => ⟨z.im, z.re⟩) gradXY_ae, sum_cells]
  simp only [cell_eval _ _ 0 0 1 0 0 1 0 0 0 0 1 0 0 0 0 0 0 1 0 0 hdot]
  norm_num [square, quarticInt, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

/-- The trial work against the projected `xy` source is `1/64`. -/
theorem trialField_work_xy :
    inner ℝ ((RT0Weak.brokenRT0).starProjection gradXY) trialField = 1 / 64 := by
  rw [xyMeans_eq_projection,
    inner_trial (G := fun i => (xyMeans i).onSquare (square i))
      fun i => RT0Representation.faceField_ae i (xyMeans i),
    cell_one_box, lowerCoarse,
    box_eval (by norm_num) (by norm_num) _ 0 (1 / 2) 0 0 0 (1 / 2) (-2) 0 0 0 (-1 / 2) 0 0 0 0 0
      (1 / 2) (-1) 0 0 (fun z => by
        simp only [dot, coarseRot, quartic, xyMeans, Faces.onSquare, Faces.parent,
          PhysicalRT0.ParentRT0.eval, Matrix.cons_val_zero]
        ring),
    box_eval (by norm_num) (by norm_num) _ (3 / 4) (-1 / 2) 0 0 0 (1 / 2) (-2) 0 0 0 (5 / 2) 0 0 0
      0 0 (1 / 2) (-1) 0 0 (fun z => by
        simp only [dot, fineRot, quartic, xyMeans, Faces.onSquare, Faces.parent,
          PhysicalRT0.ParentRT0.eval, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring)]
  norm_num [quarticInt]

/-- Faces of the anchor `(0, 1)` on the four fine cells, zero on the coarse cell. -/
def anchorFaces : Cell → Faces :=
  ![⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 1⟩, ⟨0, 0, 1, 1⟩, ⟨0, 0, 1, 1⟩, ⟨0, 0, 1, 1⟩]

/-- The order-zero anchor field. Its feasibility for prescribed patch data is not used here. -/
def anchor : Broken V := faceField anchorFaces

theorem anchor_norm_sq : ‖anchor‖ ^ 2 = 1 := by
  rw [anchor, faceField_norm_sq]
  norm_num [form, anchorFaces, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

/-- The trial work against `-anchor` is `-1/48`. -/
theorem trialField_work_anchor : inner ℝ (0 - anchor) trialField = -(1 / 48) := by
  rw [zero_sub, inner_neg_left, anchor,
    inner_trial (G := fun i => (anchorFaces i).onSquare (square i))
      fun i => RT0Representation.faceField_ae i (anchorFaces i),
    cell_one_box, lowerCoarse,
    box_eval (by norm_num) (by norm_num) _ 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (fun z => by
        simp only [dot, coarseRot, quartic, anchorFaces, Faces.onSquare, Faces.parent,
          PhysicalRT0.ParentRT0.eval, Matrix.cons_val_zero]
        ring),
    box_eval (by norm_num) (by norm_num) _ 0 0 0 0 0 0 0 0 0 0 2 0 0 0 0 0 (1 / 2) (-1) 0 0
      (fun z => by
        simp only [dot, fineRot, quartic, anchorFaces, Faces.onSquare, Faces.parent,
          PhysicalRT0.ParentRT0.eval, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring)]
  norm_num [quarticInt]

end Values

section Controls

/-- The native homogeneous space of the RT₀ patch. -/
abbrev native : Submodule ℝ (Broken V) := PhysicalComparison.native RT0Representation.localStreams

private theorem native_le_brokenRT0 : native ≤ RT0Weak.brokenRT0 := by
  unfold native
  rw [RT0Representation.native_eq_line, Submodule.span_singleton_le_iff_mem,
    RT0Representation.field_tent]
  exact RT0Weak.target_mem_brokenRT0 _

private theorem gradXY_mem_weak : gradXY ∈ (RT0Weak.weakKernel)ᗮ :=
  RT0Weak.gradients.le_orthogonal_orthogonal gradXY_mem

/-- The order-zero `xy` control on the physical patch, `u = P_V ∇(xy)`: source `10/3`, output
`25/8`, tail `5/24`, the trial in the weak kernel with energy `23/960` and work `1/64`,
`M_N = ‖u‖`, `920 M_Z² ≤ 917 M_N²` and `15 M_N² ≤ 16 M_Z²`; in particular `M_Z < M_N`. -/
theorem order_zero_xy_control :
    let u := (RT0Weak.brokenRT0).starProjection gradXY
    ‖gradXY‖ ^ 2 = 10 / 3 ∧ ‖u‖ ^ 2 = 25 / 8 ∧ ‖gradXY - u‖ ^ 2 = 5 / 24 ∧
      trialField ∈ RT0Weak.weakKernel ∧ ‖trialField‖ ^ 2 = 23 / 960 ∧
      inner ℝ u trialField = 1 / 64 ∧ minimumError native 0 u = ‖u‖ ∧
      920 * minimumError RT0Weak.weakKernel 0 u ^ 2 ≤ 917 * minimumError native 0 u ^ 2 ∧
      15 * minimumError native 0 u ^ 2 ≤ 16 * minimumError RT0Weak.weakKernel 0 u ^ 2 ∧
      minimumError RT0Weak.weakKernel 0 u < minimumError native 0 u := by
  intro u
  have hu : ‖u‖ ^ 2 = 25 / 8 := Controls.RT0Frozen.frozen_witness_control.2.1
  have hsplit := source_norm_sq_split RT0Weak.brokenRT0 (u := u) (g := gradXY) rfl
  have htail : ‖gradXY - u‖ ^ 2 = 5 / 24 := by
    rw [gradXY_norm_sq, hu] at hsplit
    linarith
  have hc : Real.sqrt (16 / 15) ^ 2 = 16 / 15 := Real.sq_sqrt (by norm_num)
  obtain ⟨hN, hNZ⟩ := minimumError_le_of_relative_tail RT0Weak.brokenRT0 (RT0Weak.weakKernel)ᗮ
    native RT0Weak.weakKernel native_le_brokenRT0
    (RT0Weak.native_le_weakKernel.trans (Submodule.le_orthogonal_orthogonal _))
    (Submodule.le_orthogonal_orthogonal _) gradXY_mem_weak (a := 0) (q := u)
    (by rw [sub_zero, sub_eq_zero.mpr rfl]; exact native.zero_mem)
    (Real.sqrt_nonneg _)
    (by rw [hc]; change ‖gradXY - u‖ ^ 2 ≤ _ * ‖u‖ ^ 2; rw [htail, hu]; norm_num)
  change minimumError native 0 u = ‖u‖ at hN
  change minimumError native 0 u ≤ _ at hNZ
  have htrial := Controls.weak_sq_le_of_trial RT0Weak.weakKernel (a := 0) (q := u)
    trialField_mem_weakKernel
  rw [sub_zero, trialField_norm_sq, hu, trialField_work_xy] at htrial
  have hZ : 0 ≤ minimumError RT0Weak.weakKernel 0 u := norm_nonneg _
  have hsq : minimumError native 0 u ^ 2 ≤ 16 / 15 * minimumError RT0Weak.weakKernel 0 u ^ 2 := by
    rw [← hc, ← mul_pow]
    exact pow_le_pow_left₀ (hN ▸ norm_nonneg _) hNZ 2
  refine ⟨gradXY_norm_sq, hu, htail, trialField_mem_weakKernel, trialField_norm_sq,
    trialField_work_xy, hN, by rw [hN, hu]; nlinarith, by linarith, ?_⟩
  rw [hN]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [hu]
  nlinarith

/-- The anchor is orthogonal to the native line, so its native distance is its norm. -/
theorem anchor_native : minimumError native anchor 0 = ‖0 - anchor‖ := by
  have horth : 0 - anchor ∈ nativeᗮ := by
    unfold native
    rw [RT0Representation.native_eq_line, Submodule.mem_orthogonal_singleton_iff_inner_right,
      RT0Representation.field_tent, zero_sub, inner_neg_right, neg_eq_zero]
    change inner ℝ (faceField (RT0Representation.targetFaces _)) (faceField anchorFaces) = 0
    rw [faceField_inner]
    norm_num [pairingForm, anchorFaces, RT0Representation.targetFaces, RT0Schedule.facesOf,
      FiniteComparison.SplitRT0.horizontalComponent, FiniteComparison.SplitRT0.verticalComponent,
      FiniteComparison.SplitRT0.coefficientIndex, FiniteComparison.SplitRT0.zReal,
      FiniteComparison.SplitRT0.z, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four]
  rw [minimumError, affineMinimizer_residual, native.starProjection_apply_eq_zero_iff.mpr horth,
    sub_zero]

/-- The order-zero anchor control: `a` is `(0, 1)` on the fine cells and zero on the coarse cell,
`q = 0`. Then `M_N = ‖q - a‖ = 1`, the trial work is `-1/48` and `276 M_Z² ≤ 271 M_N²`; in
particular `M_Z < M_N`. -/
theorem order_zero_anchor_control :
    ‖0 - anchor‖ ^ 2 = 1 ∧ minimumError native anchor 0 = ‖0 - anchor‖ ∧
      inner ℝ (0 - anchor) trialField = -(1 / 48) ∧
      276 * minimumError RT0Weak.weakKernel anchor 0 ^ 2 ≤ 271 * minimumError native anchor 0 ^ 2 ∧
      minimumError RT0Weak.weakKernel anchor 0 < minimumError native anchor 0 := by
  have hn : ‖0 - anchor‖ ^ 2 = 1 := by rw [zero_sub, norm_neg, anchor_norm_sq]
  have htrial := Controls.weak_sq_le_of_trial RT0Weak.weakKernel (a := anchor) (q := 0)
    trialField_mem_weakKernel
  rw [trialField_norm_sq, hn, trialField_work_anchor] at htrial
  have hZ : 0 ≤ minimumError RT0Weak.weakKernel anchor 0 := norm_nonneg _
  refine ⟨hn, anchor_native, trialField_work_anchor, by rw [anchor_native, hn]; nlinarith, ?_⟩
  rw [anchor_native]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [hn]
  nlinarith

end Controls

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage.OrderZero
