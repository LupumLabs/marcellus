import Max.Hypotheses.PolyMax.Parametric
import Max.Hypotheses.PolyMax.WeightGeneric.Chart
import Max.Hypotheses.PolyMax.Sheet.Relative
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Generic regularity for all softened force sheets -/

namespace Max.Hypotheses.PolyMax.Sheet.Proper

open Filter Topology MeasureTheory Soft Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {t : ℝ}

private def response (p : Fin n → Space) (s : Signs n) (t : ℝ) (x : Space) :
    (Fin n → ℝ) →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => ∑ i, (charges q s i / Real.sqrt (square p t x i) ^ 3) • (x - p i)
      map_add' := by
        intro q r
        simp only [charges,Pi.add_apply,mul_add,add_div,add_smul,sum_add_distrib]
      map_smul' := by
        intro a q
        simp only [charges,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_sum,
          mul_left_comm (polarity _),mul_div_assoc,mul_smul] }

private theorem onto (full : affineSpan ℝ (Set.range p) = ⊤) (s : Signs n) (ht : 0 < t)
    (x : Space) : Function.Surjective (response p s t x) := by
  obtain ⟨L,hL⟩ := WeightChart.section_exists full
  intro y
  let u := L (-y)
  have mass : ∑ i, u i = 0 := (hL _).1
  have moment : ∑ i, u i • p i = -y := (hL _).2
  let q := fun i => (u i * Real.sqrt (square p t x i)^3) / polarity (s i)
  have coeff (i) : charges q s i / Real.sqrt (square p t x i) ^ 3 = u i := by
    rw [charges,show q i = _ from rfl,mul_div_cancel₀ _ (polarity_ne _)]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 3 (Relative.radial_pos ht p x i).ne')
  refine ⟨q,?_⟩
  change (∑ i, (charges q s i / Real.sqrt (square p t x i) ^ 3) • (x - p i)) = y
  simp only [coeff,smul_sub,sum_sub_distrib,← sum_smul,mass,moment,zero_smul,zero_sub,neg_neg]

theorem regular_joint (p : Fin n → Space) (s : Signs n) (j : Fin n) (ht : 0 < t)
    (z : (Fin n → ℝ) × Space) :
    ContDiffAt ℝ 1 (fun y : (Fin n → ℝ) × Space => soft p (charges y.1 s) j t y.2) z := by
  have den (i) : ContDiffAt ℝ 1 (fun y : (Fin n → ℝ) × Space =>
      Real.sqrt (square p t y.2 i) ^ 3) z := by
    have sm : ContDiffAt ℝ 1 (fun y : (Fin n → ℝ) × Space => square p t y.2 i) z := by
      simp only [square,dist_eq_norm]
      exact ((contDiffAt_snd.sub contDiffAt_const).norm_sq ℝ).add contDiffAt_const
    exact (sm.sqrt (square_pos p ht.ne' z.2 i).ne').pow 3
  have nz (i) := pow_ne_zero 3 (Relative.radial_pos ht p z.2 i).ne'
  unfold soft
  apply ContDiffAt.sub
  · refine ContDiffAt.sum fun i _ => ?_
    have a : ContDiffAt ℝ 1 (fun y : (Fin n → ℝ) × Space => charges y.1 s i) z := by
      unfold charges
      fun_prop
    exact (a.div (den i) (nz i)).smul (contDiffAt_snd.sub contDiffAt_const)
  have num : ContDiffAt ℝ 1 (fun y : (Fin n → ℝ) × Space => t * ‖y.2 - p j‖ ^ 2) z :=
    contDiffAt_const.mul ((contDiffAt_snd.sub contDiffAt_const).norm_sq ℝ)
  exact (num.div (den j) (nz j)).smul contDiffAt_const

/-- A single full-measure set works for every signing. -/
theorem ae_soft (full : affineSpan ℝ (Set.range p) = ⊤) (j : Fin n) (ht : 0 < t) :
    ∀ᵐ q : Fin n → ℝ ∂volume, ∀ s : Signs n, ∀ x, soft p (charges q s) j t x = 0 →
      Function.Bijective (fderiv ℝ (soft p (charges q s) j t) x) := by
  apply ae_all_iff.mpr
  intro s
  let F (z : (Fin n → ℝ) × Space) := soft p (charges z.1 s) j t z.2
  have rank (z : (Fin n → ℝ) × Space) :
      Function.Surjective (fderiv ℝ (fun q => F (q,z.2)) z.1) := by
    let c : Space := (t * ‖z.2 - p j‖ ^ 2 / (Real.sqrt (square p t z.2 j)) ^ 3) •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    have h : HasFDerivAt (fun q => F (q,z.2)) (response p s t z.2) z.1 :=
      (response p s t z.2).hasFDerivAt.sub_const c
    rw [h.fderiv]
    exact onto full s ht z.2
  have good := Parametric.ae_regular volume (F := F) (U := Set.univ)
    (fun z _ => regular_joint p s j ht z) (fun z _ _ => rank z)
  filter_upwards [good] with q h x
  exact h x (Set.mem_univ _)

end
end Max.Hypotheses.PolyMax.Sheet.Proper
