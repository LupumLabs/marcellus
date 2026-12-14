import Navier.HangingFaceFlux.RepairContract.PolynomialCauchy.Physical.Evaluation
import Navier.HangingFaceFlux.RepairContract.TargetGap.RotatedTests

/-! Green's formula for the physical cell curls and oriented tangential jumps. -/

open Set MeasureTheory InnerProductSpace
open scoped BigOperators

namespace Navier.HangingFaceFlux.RepairContract.PolynomialCauchy

open TargetGap (Child box lo hi unitSquare rotatedGradient rotatedField)
open FrozenTrace (Square dot gradient)

noncomputable section

def verticalJump (p : Child → Flux) (j : Fin 2) (y : ℝ) : ℝ :=
  ((p (1,j)).eval ⟨1/2,y⟩).im - ((p (0,j)).eval ⟨1/2,y⟩).im

def horizontalJump (p : Child → Flux) (i : Fin 2) (x : ℝ) : ℝ :=
  ((p (i,0)).eval ⟨x,1/2⟩).re - ((p (i,1)).eval ⟨x,1/2⟩).re

def lineX (x y : ℝ) : ℂ := ⟨x,y⟩
def lineY (y x : ℝ) : ℂ := ⟨x,y⟩

theorem lineX_smooth (x : ℝ) : ContDiff ℝ 2 (lineX x) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)

theorem lineY_smooth (y : ℝ) : ContDiff ℝ 2 (lineY y) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)

private def vWork (ψ : ℂ → ℝ) (p : Flux) (x : ℝ) (j : Fin 2) : ℝ :=
  ∫ y in lo j..hi j, ψ ⟨x,y⟩ * (p.eval ⟨x,y⟩).im

private def hWork (ψ : ℂ → ℝ) (p : Flux) (y : ℝ) (i : Fin 2) : ℝ :=
  ∫ x in lo i..hi i, ψ ⟨x,y⟩ * (p.eval ⟨x,y⟩).re

private theorem cell_green (p : Flux) (i j : Fin 2) (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 2 ψ) :
    (∫ z in (box (i,j)).cell, dot (p.eval z) (rotatedGradient ψ z)) =
    (vWork ψ p (lo i) j - vWork ψ p (hi i) j) + (hWork ψ p (hi j) i - hWork ψ p (lo j) i) +
    ∫ z in (box (i,j)).cell, ψ z * scalarEval p.curl z := by
  let t : ℂ → ℂ := fun z => ⟨-scalarEval p.y z, scalarEval p.x z⟩
  let F := fun z => ψ z • t z
  have ht : ContDiff ℝ 1 t := Complex.equivRealProdCLM.symm.contDiff.comp
    ((scalarEval_smooth p.y 1).neg.prodMk (scalarEval_smooth p.x 1))
  have hψ' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hs : ContDiff ℝ 1 F := hψ'.smul ht
  have div (z : ℂ) : planarDivergence t z = -scalarEval p.curl z := by
    have d := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
      ((((scalarEval_smooth p.y 1).differentiable one_ne_zero z).hasFDerivAt.neg).prodMk
        (((scalarEval_smooth p.x 1).differentiable one_ne_zero z).hasFDerivAt))
    change HasFDerivAt t _ z at d
    simp [planarDivergence, d.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      (scalarEval_partials p.y z).1, (scalarEval_partials p.x z).2, Flux.curl, scalarEval]
    ring
  have ident (z : ℂ) : dot (p.eval z) (rotatedGradient ψ z) - ψ z * scalarEval p.curl z =
      planarDivergence F z := by
    rw [← neg_eq_iff_eq_neg.mpr (div z)]
    simp only [F, planarDivergence, fderiv_fun_smul (hψ'.differentiable one_ne_zero z)
      (ht.differentiable one_ne_zero z), dot, gradient, TargetGap.rotatedGradient,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    dsimp only [t, Flux.eval]
    ring
  have hdot : Continuous (fun z => dot (p.eval z) (rotatedGradient ψ z)) := by
    have hf := (p.eval_smooth 1).continuous
    have hg := (TargetGap.contDiff_rotatedGradient ψ hψ).continuous
    exact ((Complex.continuous_re.comp hf).mul (Complex.continuous_re.comp hg)).add
      ((Complex.continuous_im.comp hf).mul (Complex.continuous_im.comp hg))
  have ij (k : Fin 2) : lo k ≤ hi k := by unfold hi; linarith
  have face := integral_planarDivergence_box (F := F) (ij i) (ij j) isOpen_univ
    (subset_univ _) hs.contDiffOn
  apply eq_add_of_sub_eq
  rw [← integral_sub (f := fun z => dot (p.eval z) (rotatedGradient ψ z))
    (g := fun z => ψ z * scalarEval p.curl z) ((box (i,j)).integrable_cell hdot.continuousOn)
    ((box (i,j)).integrable_cell (hψ.continuous.mul (scalarEval_smooth p.curl 1).continuous).continuousOn)]
  simp_rw [ident]
  rw [setIntegral_congr_set (box (i,j)).cell_ae_closed]
  change (∫ z in Icc (lo i) (hi i) ×ℂ Icc (lo j) (hi j), planarDivergence F z) = _
  rw [face]
  simp only [F, t, Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_neg,
    intervalIntegral.integral_neg, vWork, hWork, Flux.eval]
  ring

/-- Exterior face terms vanish, leaving the curl and the two signed interior jumps. -/
theorem detector_green (p : Child → Flux) (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (hs : ∀ z ∉ unitSquare.interior, ψ z = 0) :
    ⟪fluxField p, rotatedField ψ hψ⟫_ℝ =
    (∑ c, ∫ z in (box c).cell, ψ z * scalarEval (p c).curl z) +
    (∑ j, ∫ y in lo j..hi j, ψ ⟨1/2,y⟩ * verticalJump p j y) +
    (∑ i, ∫ x in lo i..hi i, ψ ⟨x,1/2⟩ * horizontalJump p i x) := by
  have vout (q : Flux) (j : Fin 2) (x : ℝ) (hx : x = 0 ∨ x = 1) : vWork ψ q x j = 0 := by
    have he (y : ℝ) : ψ ⟨x,y⟩ = 0 := hs _ (by
      intro h
      have h' : x ∈ Ioo 0 (0+1) := h.1
      norm_num at h'
      rcases hx with rfl|rfl <;> linarith)
    simp [vWork, he]
  have hout (q : Flux) (i : Fin 2) (y : ℝ) (hy : y = 0 ∨ y = 1) : hWork ψ q y i = 0 := by
    have he (x : ℝ) : ψ ⟨x,y⟩ = 0 := hs _ (by
      intro h
      have h' : y ∈ Ioo 0 (0+1) := h.2
      norm_num at h'
      rcases hy with rfl|rfl <;> linarith)
    simp [hWork, he]
  have vi (q : Flux) (j : Fin 2) : IntervalIntegrable
      (fun y : ℝ => ψ ⟨1/2,y⟩ * (q.eval ⟨1/2,y⟩).im) volume (lo j) (hi j) :=
    ((hψ.continuous.mul (Complex.continuous_im.comp (q.eval_smooth 1).continuous)).comp
      (lineX_smooth (1/2)).continuous).intervalIntegrable _ _
  have hi' (q : Flux) (i : Fin 2) : IntervalIntegrable
      (fun x : ℝ => ψ ⟨x,1/2⟩ * (q.eval ⟨x,1/2⟩).re) volume (lo i) (hi i) :=
    ((hψ.continuous.mul (Complex.continuous_re.comp (q.eval_smooth 1).continuous)).comp
      (lineY_smooth (1/2)).continuous).intervalIntegrable _ _
  have vjump (j : Fin 2) : (∫ y in lo j..hi j, ψ ⟨1/2,y⟩ * verticalJump p j y) =
      vWork ψ (p (1,j)) (1/2) j - vWork ψ (p (0,j)) (1/2) j := by
    simp only [verticalJump, mul_sub, vWork]
    exact intervalIntegral.integral_sub (vi _ _) (vi _ _)
  have hjump (i : Fin 2) : (∫ x in lo i..hi i, ψ ⟨x,1/2⟩ * horizontalJump p i x) =
      hWork ψ (p (i,0)) (1/2) i - hWork ψ (p (i,1)) (1/2) i := by
    simp only [horizontalJump, mul_sub, hWork]
    exact intervalIntegral.integral_sub (hi' _ _) (hi' _ _)
  rw [fluxField, rotatedField, TargetGap.inner_field]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, cell_green _ _ _ ψ hψ, vjump, hjump]
  norm_num [lo, hi, vout, hout]
  ring

end
end Navier.HangingFaceFlux.RepairContract.PolynomialCauchy
