import Navier.HangingFaceFlux.RepairContract.TargetGap.Green
import Navier.HangingFaceFlux.RepairContract.TargetGap.Moments

/-! The same solenoidal test separates every feasible childwise RT₁ flux from gradients. -/

open MeasureTheory Set InnerProductSpace
open scoped BigOperators

namespace Navier.HangingFaceFlux.RepairContract.TargetGap

open FrozenTrace (Square dot)

noncomputable section

private theorem smooth_witness (c : Child) : ContDiff ℝ 1 (witness c) := by
  unfold witness cubic slope cubicDx shape
  change ContDiff ℝ 1 (fun z => Complex.equivRealProdCLM.symm (_, _))
  apply Complex.equivRealProdCLM.symm.contDiff.comp
  have hr : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  have hi' : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
  fun_prop

private theorem div_witness (c : Child) (z : ℂ) : planarDivergence (witness c) z = 0 := by
  have dy := Complex.imCLM.hasFDerivAt (x := z)
  have dr := ((Complex.reCLM.hasFDerivAt (x := z)).sub_const (lo c.1)).const_mul 2
  have dφ := (dr.mul (dr.const_sub 1)).mul (dr.sub_const (1/2))
  have dφx := (((dr.pow 2).const_mul (-6)).add (dr.const_mul 6)).sub_const 1
  have dk := (dy.const_mul 2).const_sub 1
  have dw := dy.mul (dy.const_sub 1)
  have deriv := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
    ((dφ.mul dk).prodMk (dφx.neg.mul dw))
  change HasFDerivAt (witness c) _ z at deriv
  simp [planarDivergence, deriv.fderiv, add_apply, neg_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  ring

theorem witness_frozen : Frozen witness (fun _ => 0) where
  smooth := smooth_witness
  div_zero c z _ := div_witness c z
  vertical _ _ _ := by norm_num [witness, lo, cubic]
  horizontal _ _ _ := rfl
  west _ _ _ := by norm_num [witness, lo, cubic]
  east _ _ _ := by norm_num [witness, lo, cubic]
  south _ _ _ := by norm_num [witness, shape]
  north _ _ _ := by norm_num [witness, shape]

def testField : Field := field witness (fun c => (smooth_witness c).continuous)

theorem test_orthogonal (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) :
    ⟪gradientField u hu, testField⟫_ℝ = 0 := by
  simpa [testField, boundaryWork] using frozen_green witness_frozen u hu

theorem test_energy : ‖testField‖ ^ 2 = 89/12600 := by
  rw [testField, norm_field_sq, Fintype.sum_prod_type]
  have onCell (i j : Fin 2) : (∫ z in (box (i,j)).cell, ‖witness (i,j) z‖ ^ 2) =
      ∫ y in lo j..hi j, (slope y^2/840 + shape y^2/5)/2 := by
    rw [cell_iterated i j _ ((smooth_witness _).continuous.norm.pow 2)]
    simp_rw [energy_x]
  have hc : Continuous (fun y => (slope y^2/840 + shape y^2/5)/2) := by
    unfold slope shape
    fun_prop
  simp only [Fin.sum_univ_two, onCell, split_y _ hc, half_test_energy]
  norm_num

private def jumpMoment (p : Child → RT1) (i j : Fin 2) (y : ℝ) : ℝ :=
  ((trial p (i,j) ⟨hi i,y⟩).re - (trial p (i,j) ⟨lo i,y⟩).re)*slope y/240

private theorem jumpContinuous (p : Child → RT1) (i j : Fin 2) : Continuous (jumpMoment p i j) := by
  have hc : Continuous (trial p (i,j)) := (rtSmooth _ _).continuous
  have face (x : ℝ) : Continuous (fun y : ℝ => (trial p (i,j) ⟨x,y⟩).re) := by
    apply Complex.continuous_re.comp
    apply hc.comp
    change Continuous (fun y : ℝ => Complex.equivRealProdCLM.symm (x, y))
    fun_prop
  unfold jumpMoment slope
  fun_prop

/-- The vertical trace terms telescope on each of the two horizontal rows. -/
theorem trial_test_pairing {p : Child → RT1} (hp : Frozen (trial p) datum) :
    ⟪trialField p, testField⟫_ℝ = -1/1440 := by
  have onCell (i j : Fin 2) :
      (∫ z in (box (i,j)).cell, dot (trial p (i,j) z) (witness (i,j) z)) =
      ∫ y in lo j..hi j, jumpMoment p i j y := by
    have hc := (hp.smooth (i,j)).continuous
    have hw := (smooth_witness (i,j)).continuous
    rw [cell_iterated i j _ (by unfold dot; fun_prop)]
    exact intervalIntegral.integral_congr fun y _ => pair_x _ _ _ _
  have row (j : Fin 2) : (∫ y in lo j..hi j, jumpMoment p 0 j y) +
      (∫ y in lo j..hi j, jumpMoment p 1 j y) = ∫ y in lo j..hi j, datum y*slope y/240 := by
    rw [← intervalIntegral.integral_add ((jumpContinuous _ _ _).intervalIntegrable _ _)
      ((jumpContinuous _ _ _).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by unfold hi; linarith)] at hy
    norm_num [jumpMoment, hi, lo, hp.west j y hy, hp.east j y hy, hp.vertical j y hy]
    ring
  have hc : Continuous (fun y => datum y*slope y/240) := by unfold datum slope; fun_prop
  rw [trialField, testField, inner_field, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, onCell]
  rw [add_add_add_comm, row, row, split_y _ hc, boundary_moment]

theorem discrete_lower {q t : Field} (hq : ⟪q, testField⟫_ℝ = 0) (ht : t ∈ DiscreteFeasible) :
    7/102528 ≤ ‖t-q‖^2 := by
  obtain ⟨p, hp, rfl⟩ := ht
  have h := abs_real_inner_le_norm (trialField p-q) testField
  rw [inner_sub_left, trial_test_pairing hp, hq, sub_zero] at h
  norm_num at h
  have hs := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/1440) h
  rw [← pow_two, ← pow_two, mul_pow, test_energy] at hs
  linarith

end
end Navier.HangingFaceFlux.RepairContract.TargetGap
