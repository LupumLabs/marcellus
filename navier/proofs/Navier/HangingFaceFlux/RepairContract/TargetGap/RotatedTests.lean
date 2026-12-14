import Navier.HangingFaceFlux.RepairContract.TargetGap.WeakGradient
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.ReImTopology

/-! Smooth rotated tests are orthogonal to physical weak gradients on the square. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped Topology

namespace Navier.HangingFaceFlux.RepairContract.TargetGap

noncomputable section

theorem contDiff_directional (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 2 ψ) (d : ℂ) :
    ContDiff ℝ 1 (fun z => fderiv ℝ ψ z d) :=
  (hψ.fderiv_right (by norm_num)).clm_apply contDiff_const

def rotatedGradient (ψ : ℂ → ℝ) (z : ℂ) : ℂ :=
  ⟨(FrozenTrace.gradient ψ z).im, -(FrozenTrace.gradient ψ z).re⟩

theorem contDiff_rotatedGradient (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 1 (rotatedGradient ψ) := by
  change ContDiff ℝ 1 (fun z =>
    Complex.equivRealProdCLM.symm (fderiv ℝ ψ z Complex.I, -fderiv ℝ ψ z 1))
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_directional ψ hψ Complex.I).prodMk (contDiff_directional ψ hψ 1).neg)

def rotatedField (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 2 ψ) : Field :=
  field (fun _ => rotatedGradient ψ) (fun _ => (contDiff_rotatedGradient ψ hψ).continuous)

private theorem closure_exterior_interior :
    closure (interior (unitSquare.interior)ᶜ) = (unitSquare.interior)ᶜ := by
  rw [interior_compl, closure_compl]
  congr 1
  simp only [unitSquare, FrozenTrace.Square.interior, FrozenTrace.Square.right,
    FrozenTrace.Square.top, zero_add, Complex.closure_reProdIm, closure_Ioo zero_ne_one,
    Complex.interior_reProdIm, interior_Icc]

/-- The derivative vanishes throughout the closed exterior, including the square's edges. -/
private theorem fderiv_eq_zero_off_square (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (h₀ : ∀ z ∉ unitSquare.interior, ψ z = 0) :
    ∀ z ∉ unitSquare.interior, fderiv ℝ ψ z = 0 := by
  have hclosed : IsClosed {z | fderiv ℝ ψ z = 0} :=
    isClosed_eq (hψ.continuous_fderiv (by norm_num)) continuous_const
  have hzero : interior (unitSquare.interior)ᶜ ⊆ {z | fderiv ℝ ψ z = 0} := by
    intro z hz
    have hmem : ∀ᶠ w in 𝓝 z, w ∈ (unitSquare.interior)ᶜ := mem_interior_iff_mem_nhds.mp hz
    have heq : ψ =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := hmem.mono (fun w hw => h₀ w hw)
    rw [mem_setOf_eq, heq.fderiv_eq]
    simp
  intro z hz
  exact closure_minimal hzero hclosed (by rwa [closure_exterior_interior])

private theorem fderiv_directional_comm (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 2 ψ) (d e : ℂ) :
    (fun z => fderiv ℝ (fun w => fderiv ℝ ψ w d) z e) =
      (fun z => fderiv ℝ (fun w => fderiv ℝ ψ w e) z d) := by
  funext z
  have hfd : DifferentiableAt ℝ (fderiv ℝ ψ) z :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have heval (u v : ℂ) :
      fderiv ℝ (fun w => fderiv ℝ ψ w u) z v = fderiv ℝ (fderiv ℝ ψ) z v u := by
    have hd := (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp z hfd.hasFDerivAt
    exact congrArg (fun D : ℂ →L[ℝ] ℝ => D v) hd.fderiv
  rw [heval, heval]
  exact (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq e d

private theorem derivativeTest_comm (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 2 ψ) (d e : ℂ) :
    derivativeTest (fun z => fderiv ℝ ψ z d) (contDiff_directional ψ hψ d) e =
      derivativeTest (fun z => fderiv ℝ ψ z e) (contDiff_directional ψ hψ e) d := by
  unfold derivativeTest
  congr 1
  exact fderiv_directional_comm ψ hψ d e

private theorem rotatedField_eq_sub_vectorTests (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 2 ψ) :
    rotatedField ψ hψ =
      vectorTest (fun z => fderiv ℝ ψ z Complex.I) (contDiff_directional ψ hψ Complex.I) 1 -
        vectorTest (fun z => fderiv ℝ ψ z 1) (contDiff_directional ψ hψ 1) Complex.I := by
  let a := vectorTest (fun z => fderiv ℝ ψ z Complex.I) (contDiff_directional ψ hψ Complex.I) 1
  let b := vectorTest (fun z => fderiv ℝ ψ z 1) (contDiff_directional ψ hψ 1) Complex.I
  change rotatedField ψ hψ = a - b
  apply PiLp.ext
  intro c
  apply Lp.ext
  have hr : ((rotatedField ψ hψ c) : ℂ → ℂ) =ᵐ[volume.restrict (box c).cell]
      rotatedGradient ψ := field_ae _ _ _
  have ha : (a c : ℂ → ℂ) =ᵐ[volume.restrict (box c).cell]
      (fun z => fderiv ℝ ψ z Complex.I • (1 : ℂ)) := field_ae _ _ _
  have hb : (b c : ℂ → ℂ) =ᵐ[volume.restrict (box c).cell]
      (fun z => fderiv ℝ ψ z 1 • Complex.I) := field_ae _ _ _
  filter_upwards [hr, ha, hb, Lp.coeFn_sub (a c) (b c)] with z hrot hx hy hsub
  change rotatedField ψ hψ c z = ((a c - b c : Lp ℂ 2 _) z)
  rw [hrot, hsub, Pi.sub_apply, hx, hy]
  apply Complex.ext <;> simp [rotatedGradient, FrozenTrace.gradient]

/-- Subtract the two weak tests with interchanged coordinate derivatives. -/
theorem WeakGradient.inner_rotatedField_eq_zero {v : Scalar} {q : Field}
    (h : WeakGradient v q) (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (h₀ : ∀ z ∉ unitSquare.interior, ψ z = 0) :
    ⟪q, rotatedField ψ hψ⟫_ℝ = 0 := by
  have hz (d : ℂ) (z : ℂ) (hz : z ∉ unitSquare.interior) : fderiv ℝ ψ z d = 0 := by
    rw [fderiv_eq_zero_off_square ψ hψ h₀ z hz]
    rfl
  have hx := h (fun z => fderiv ℝ ψ z Complex.I) (contDiff_directional ψ hψ Complex.I)
    (hz Complex.I) 1
  have hy := h (fun z => fderiv ℝ ψ z 1) (contDiff_directional ψ hψ 1) (hz 1) Complex.I
  rw [derivativeTest_comm ψ hψ Complex.I 1] at hx
  rw [rotatedField_eq_sub_vectorTests, inner_sub_right]
  linarith only [hx, hy]

end
end Navier.HangingFaceFlux.RepairContract.TargetGap
