import Navier.HangingFaceFlux.RepairContract.PolynomialCauchy.Physical.Bubbles
import Navier.HangingFaceFlux.RepairContract.PolynomialCauchy.Physical.Green

/-! Smooth cell and single-edge tests detect the polynomial defects independently. -/

open Set MeasureTheory InnerProductSpace
open scoped BigOperators Polynomial.Bivariate

namespace Navier.HangingFaceFlux.RepairContract.PolynomialCauchy

open TargetGap (Child box lo hi unitSquare rotatedField)

noncomputable section

def DetectorVanishes (p : Child → Flux) : Prop :=
  ∀ (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 2 ψ), (∀ z ∉ unitSquare.interior, ψ z = 0) →
    ⟪fluxField p, rotatedField ψ hψ⟫_ℝ = 0

theorem detector_curl {p : Child → Flux} (h : DetectorVanishes p) (c : Child) : (p c).curl = 0 := by
  let q := scalarEval (p c).curl
  let ψ := fun z => cellWeight c z * q z
  have hq : ContDiff ℝ 2 q := scalarEval_smooth _ _
  have hψ : ContDiff ℝ 2 ψ := (cellWeight_smooth c).mul hq
  have hs (z) (hz : z ∉ unitSquare.interior) : ψ z = 0 := by simp [ψ, cellWeight_out c hz]
  have he := h ψ hψ hs
  rw [detector_green p ψ hψ hs] at he
  have vx (t : ℝ) : ψ ⟨1/2,t⟩ = 0 := by
    dsimp only [ψ, cellWeight]; simp only [halfWindow_middle, zero_mul]
  have hy (t : ℝ) : ψ ⟨t,1/2⟩ = 0 := by
    dsimp only [ψ, cellWeight]; simp only [halfWindow_middle, mul_zero, zero_mul]
  simp only [vx, hy, zero_mul, intervalIntegral.integral_zero, Finset.sum_const_zero, add_zero] at he
  rw [Finset.sum_eq_single c] at he
  · exact eq_zero_of_scalarEval (box c) (cell_weighted_zero c q hq.continuous he)
  · intro d _ hd
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro z hz
    simp [ψ, cellWeight_other hd.symm z hz]
  · simp

private theorem half_edge_test (q : Fin 2 → ℝ → ℝ) (hq : ∀ j, Continuous (q j)) {a : ℝ}
    (ha : 0 < a) (test : ∀ i, (∑ j, ∫ t in lo j..hi j,
      a * halfWindow i t * q i t * q j t) = 0) (i : Fin 2) :
    ∀ t ∈ Ioo (lo i) (hi i), q i t = 0 := by
  have he := test i
  rw [Finset.sum_eq_single i] at he
  · exact edge_weighted_zero i (q i) (hq i) ha he
  · intro j _ hj
    rw [← intervalIntegral.integral_zero (E := ℝ) (a := lo j) (b := hi j)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (show lo j ≤ hi j by unfold hi; linarith)] at ht
    simp [halfWindow_other hj.symm ht]
  · simp

private theorem jumps_balance {p : Child → Flux} (h : DetectorVanishes p) (ψ : ℂ → ℝ)
    (hψ : ContDiff ℝ 2 ψ) (hs : ∀ z ∉ unitSquare.interior, ψ z = 0) :
    (∑ j, ∫ y in lo j..hi j, ψ ⟨1/2,y⟩ * verticalJump p j y) +
    (∑ i, ∫ x in lo i..hi i, ψ ⟨x,1/2⟩ * horizontalJump p i x) = 0 := by
  have he := h ψ hψ hs
  rw [detector_green p ψ hψ hs] at he
  simpa [detector_curl h, scalarEval] using he

private theorem tensor_out {x y : ℝ} {i : Fin 2} (h : ¬(x ∈ Ioo 0 1 ∧ y ∈ Ioo 0 1)) :
    window 0 1 x * halfWindow i y = 0 := by
  by_cases hx : x ∈ Ioo 0 1
  · have hy : y ∉ Ioo (lo i) (hi i) := fun he => h ⟨hx, half_inside he⟩
    exact mul_eq_zero_of_right _ (window_zero hy)
  · rw [window_zero hx, zero_mul]

theorem detector_vertical {p : Child → Flux} (h : DetectorVanishes p) (j : Fin 2) :
    ∀ y ∈ Ioo (lo j) (hi j), verticalJump p j y = 0 := by
  have hd (i : Fin 2) : ContDiff ℝ 2 (verticalJump p i) :=
    ((scalarEval_smooth (p (1,i)).y 2).comp (lineX_smooth (1/2))).sub
      ((scalarEval_smooth (p (0,i)).y 2).comp (lineX_smooth (1/2)))
  apply half_edge_test (verticalJump p) (fun i => (hd i).continuous)
    (window_pos (a := 0) (b := 1) (t := 1/2) (by norm_num)) _ j
  intro i
  let ψ := fun z : ℂ => window 0 1 z.re * halfWindow i z.im * verticalJump p i z.im
  have hψ : ContDiff ℝ 2 ψ :=
    (((window_smooth 0 1).comp Complex.reCLM.contDiff).mul
      ((window_smooth _ _).comp Complex.imCLM.contDiff)).mul ((hd i).comp Complex.imCLM.contDiff)
  have hs (z) (hz : z ∉ unitSquare.interior) : ψ z = 0 := by
    change window 0 1 z.re * halfWindow i z.im * _ = 0
    rw [tensor_out (i := i) (fun hmem => hz ((mem_unitSquare z).mpr hmem)), zero_mul]
  have he := jumps_balance h ψ hψ hs
  have hh (t : ℝ) : ψ ⟨t,1/2⟩ = 0 := by
    dsimp only [ψ]; simp only [halfWindow_middle, mul_zero, zero_mul]
  simpa only [hh, zero_mul, intervalIntegral.integral_zero, Finset.sum_const_zero, add_zero, ψ] using he

theorem detector_horizontal {p : Child → Flux} (h : DetectorVanishes p) (i : Fin 2) :
    ∀ x ∈ Ioo (lo i) (hi i), horizontalJump p i x = 0 := by
  have hd (j : Fin 2) : ContDiff ℝ 2 (horizontalJump p j) :=
    ((scalarEval_smooth (p (j,0)).x 2).comp (lineY_smooth (1/2))).sub
      ((scalarEval_smooth (p (j,1)).x 2).comp (lineY_smooth (1/2)))
  apply half_edge_test (horizontalJump p) (fun j => (hd j).continuous)
    (window_pos (a := 0) (b := 1) (t := 1/2) (by norm_num)) _ i
  intro j
  let ψ := fun z : ℂ => window 0 1 z.im * halfWindow j z.re * horizontalJump p j z.re
  have hψ : ContDiff ℝ 2 ψ :=
    (((window_smooth 0 1).comp Complex.imCLM.contDiff).mul
      ((window_smooth _ _).comp Complex.reCLM.contDiff)).mul ((hd j).comp Complex.reCLM.contDiff)
  have hs (z) (hz : z ∉ unitSquare.interior) : ψ z = 0 := by
    change window 0 1 z.im * halfWindow j z.re * _ = 0
    rw [tensor_out (i := j) (fun hmem => hz ((mem_unitSquare z).mpr hmem.symm)), zero_mul]
  have he := jumps_balance h ψ hψ hs
  have hv (t : ℝ) : ψ ⟨1/2,t⟩ = 0 := by
    dsimp only [ψ]; simp only [halfWindow_middle, mul_zero, zero_mul]
  simpa only [hv, zero_mul, intervalIntegral.integral_zero, Finset.sum_const_zero, zero_add, ψ] using he

end
end Navier.HangingFaceFlux.RepairContract.PolynomialCauchy
