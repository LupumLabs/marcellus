import Navier.HangingFaceFlux.RepairContract.TargetGap.Poincare

/-! Realizing energy limits by scalar L² potentials using the full H¹ graph norm. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology

namespace Navier.HangingFaceFlux.RepairContract.TargetGap

open FrozenTrace (gradient Square)

noncomputable section

abbrev Scalar := Lp ℝ 2 (volume.restrict unitSquare.cell)

def scalarField (u : ℂ → ℝ) (hu : Continuous u) : Scalar :=
  let h : MemLp u 2 (volume.restrict unitSquare.cell) :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).2
      (unitSquare.integrable_cell (hu.norm.pow 2).continuousOn)
  h.toLp u

theorem scalar_ae (u : ℂ → ℝ) (hu : Continuous u) :
    (scalarField u hu : ℂ → ℝ) =ᵐ[volume.restrict unitSquare.cell] u := by
  unfold scalarField
  exact MemLp.coeFn_toLp _

/-- The conforming H¹ graph closure: both scalar values and gradients converge
in physical L², and the smooth approximants are single functions on the square. -/
def HasH1Gradient (v : Scalar) (q : Field) : Prop :=
  (v,q) ∈ closure {p | ∃ (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u),
    p = (scalarField u hu.continuous, gradientField u hu)}

def centered (u : ℂ → ℝ) (z : ℂ) : ℝ := u z - diagonalMean u

private theorem centered_smooth (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) : ContDiff ℝ 1 (centered u) :=
  hu.sub contDiff_const

private theorem diagonal_sub (u v : ℂ → ℝ) (hu : Continuous u) (hv : Continuous v) :
    diagonalMean (u-v) = diagonalMean u - diagonalMean v := by
  have h : Continuous (fun t : ℝ => (⟨t,t⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_id)
  exact intervalIntegral.integral_sub ((hu.comp h).intervalIntegrable _ _) ((hv.comp h).intervalIntegrable _ _)

private theorem scalar_difference (u v : ℂ → ℝ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ‖scalarField (centered u) (centered_smooth u hu).continuous -
      scalarField (centered v) (centered_smooth v hv).continuous‖^2 =
      ∫ z in unitSquare.cell, ((u-v) z - diagonalMean (u-v))^2 := by
  let a := scalarField (centered u) (centered_smooth u hu).continuous
  let b := scalarField (centered v) (centered_smooth v hv).continuous
  change ‖a-b‖^2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub a b, scalar_ae (centered u) (centered_smooth u hu).continuous,
    scalar_ae (centered v) (centered_smooth v hv).continuous] with z h ha hb
  change (a z) = _ at ha
  change (b z) = _ at hb
  rw [h, Pi.sub_apply, ha, hb, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  simp only [centered, Pi.sub_apply, diagonal_sub u v hu.continuous hv.continuous]
  ring

private theorem gradient_ae' (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) (c : Child) :
    ((gradientField u hu c) : ℂ → ℂ) =ᵐ[volume.restrict (box c).cell] gradient u := field_ae _ _ _

private theorem gradient_difference (u v : ℂ → ℝ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    gradientField (u-v) (hu.sub hv) = gradientField u hu - gradientField v hv := by
  apply PiLp.ext
  intro c
  apply Lp.ext
  filter_upwards [gradient_ae' (u-v) (hu.sub hv) c, gradient_ae' u hu c, gradient_ae' v hv c,
    Lp.coeFn_sub (gradientField u hu c) (gradientField v hv c)] with z h huv hvv hsub
  change (gradientField (u-v) _ c) z = ((gradientField u hu c - gradientField v hv c : Lp ℂ 2 _) z)
  rw [hsub, Pi.sub_apply, huv, hvv, h]
  apply Complex.ext <;> simp [gradient, fderiv_sub (hu.differentiable one_ne_zero z)
    (hv.differentiable one_ne_zero z), sub_apply]

private theorem gradient_center (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) :
    gradientField (centered u) (centered_smooth u hu) = gradientField u hu := by
  apply PiLp.ext
  intro c
  apply Lp.ext
  filter_upwards [gradient_ae' (centered u) (centered_smooth u hu) c, gradient_ae' u hu c]
    with z h h'
  rw [h, h']
  have hd : fderiv ℝ (centered u) z = fderiv ℝ u z := fderiv_sub_const _
  simp only [gradient, hd]

private theorem gradient_energy (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) :
    ‖gradientField u hu‖^2 = ∫ z in unitSquare.cell, ‖gradient u z‖^2 := by
  rw [gradientField, norm_field_sq]
  symm
  apply integral_square_sum
  have h := hu.continuous_fderiv (by norm_num)
  change Continuous (fun z => ‖Complex.equivRealProdCLM.symm (fderiv ℝ u z 1, fderiv ℝ u z Complex.I)‖^2)
  fun_prop

/-- The normalized scalar values vary at most twice as fast as their gradients in L². -/
theorem centered_lipschitz (u v : ℂ → ℝ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    dist (scalarField (centered u) (centered_smooth u hu).continuous)
      (scalarField (centered v) (centered_smooth v hv).continuous) ≤
      2*dist (gradientField u hu) (gradientField v hv) := by
  rw [dist_eq_norm, dist_eq_norm]
  have h := centered_bound (u-v) (hu.sub hv)
  rw [← scalar_difference u v hu hv, ← gradient_energy (u-v) (hu.sub hv), gradient_difference u v hu hv] at h
  nlinarith [norm_nonneg (gradientField u hu-gradientField v hv)]

/-- Convergence of classical gradients produces an actual scalar L² element whose
H¹ graph contains this limit. The estimate above supplies convergence of the values. -/
theorem potential_of_limit {q : Field} (u : ℕ → ℂ → ℝ) (hu : ∀ n, ContDiff ℝ 1 (u n))
    (hg : Tendsto (fun n => gradientField (u n) (hu n)) atTop (𝓝 q)) :
    ∃ v : Scalar, HasH1Gradient v q := by
  let values := fun n => scalarField (centered (u n)) (centered_smooth _ (hu n)).continuous
  have hc : CauchySeq values := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hg.cauchySeq (ε/2) (half_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    exact (centered_lipschitz _ _ (hu m) (hu n)).trans_lt (by linarith [hN m hm n hn])
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v, mem_closure_of_tendsto (hv.prodMk_nhds hg) (.of_forall (fun n => ?_))⟩
  exact ⟨centered (u n), centered_smooth _ (hu n), Prod.ext rfl (gradient_center _ (hu n)).symm⟩

end
end Navier.HangingFaceFlux.RepairContract.TargetGap
