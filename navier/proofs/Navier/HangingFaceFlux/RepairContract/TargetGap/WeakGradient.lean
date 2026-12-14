import Navier.HangingFaceFlux.RepairContract.TargetGap.Potential

/-! The H¹ graph gives the directional weak derivative on the open square. -/

open MeasureTheory Set InnerProductSpace

namespace Navier.HangingFaceFlux.RepairContract.TargetGap

open FrozenTrace (gradient dot Square)

noncomputable section

private theorem directional (u : ℂ → ℝ) (z d : ℂ) : dot (gradient u z) d = fderiv ℝ u z d := by
  trans fderiv ℝ u z (d.re • (1 : ℂ) + d.im • Complex.I)
  · simp only [map_add, map_smul, smul_eq_mul, gradient, dot]
    ring
  · simp

private theorem cont_directional (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) (d : ℂ) :
    Continuous (fun z => fderiv ℝ u z d) := by
  have h := hu.continuous_fderiv (by norm_num)
  fun_prop

def derivativeTest (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) (d : ℂ) : Scalar :=
  scalarField (fun z => fderiv ℝ φ z d) (cont_directional _ hφ d)

def vectorTest (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) (d : ℂ) : Field :=
  field (fun _ z => φ z • d) (fun _ => hφ.continuous.smul continuous_const)

/-- The distributional integration-by-parts identity, with all coordinate directions
and all global C¹ tests vanishing off the open square (in particular, interior bumps). -/
def WeakGradient (v : Scalar) (q : Field) : Prop :=
  ∀ (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ), (∀ z ∉ unitSquare.interior, φ z = 0) →
    ∀ d : ℂ, ⟪v, derivativeTest φ hφ d⟫_ℝ + ⟪q, vectorTest φ hφ d⟫_ℝ = 0

private theorem classical_weak (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) :
    WeakGradient (scalarField u hu.continuous) (gradientField u hu) := by
  intro φ hφ h0 d
  have scalarPair : ⟪scalarField u hu.continuous, derivativeTest φ hφ d⟫_ℝ =
      ∫ z in unitSquare.cell, u z * fderiv ℝ φ z d := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [scalar_ae u hu.continuous, scalar_ae _ (cont_directional φ hφ d)] with z ha hb
    change inner ℝ (scalarField u hu.continuous z) (scalarField _ (cont_directional φ hφ d) z) = _
    rw [ha, hb, Real.inner_apply, mul_comm]
  have mulDot (z : ℂ) : dot (gradient u z) (φ z • d) = φ z * fderiv ℝ u z d := by
    rw [← directional]
    simp [dot]
    ring
  have vectorPair : ⟪gradientField u hu, vectorTest φ hφ d⟫_ℝ =
      ∫ z in unitSquare.cell, φ z * fderiv ℝ u z d := by
    rw [gradientField, vectorTest, inner_field]
    simp_rw [mulDot]
    exact (integral_square_sum (hφ.continuous.mul (cont_directional _ hu d))).symm
  have productPair : (∫ z in unitSquare.cell, dot (gradient (u*φ) z) d) = 0 := by
    have adm := FrozenTrace.constantFlux_admitted (fun _ : Unit => unitSquare) d
    have h := adm.test_cell () (hu.mul hφ)
    have l (y : ℝ) : φ ⟨0,y⟩ = 0 := h0 _ (by simp [unitSquare, Square.interior, Complex.mem_reProdIm])
    have r (y : ℝ) : φ ⟨1,y⟩ = 0 := h0 _ (by simp [unitSquare, Square.interior, Square.right, Complex.mem_reProdIm])
    have b (x : ℝ) : φ ⟨x,0⟩ = 0 := h0 _ (by simp [unitSquare, Square.interior, Complex.mem_reProdIm])
    have t (x : ℝ) : φ ⟨x,1⟩ = 0 := h0 _ (by simp [unitSquare, Square.interior, Square.top, Complex.mem_reProdIm])
    simpa [FrozenTrace.constantFlux, unitSquare, Square.right, Square.top, FrozenTrace.verticalIntegral,
      FrozenTrace.horizontalIntegral, Pi.mul_def, l, r, b, t] using h
  rw [scalarPair, vectorPair, ← integral_add (f := fun z => u z * fderiv ℝ φ z d) (g := fun z => φ z * fderiv ℝ u z d)
    (unitSquare.integrable_cell (hu.continuous.mul (cont_directional _ hφ d)).continuousOn)
    (unitSquare.integrable_cell (hφ.continuous.mul (cont_directional _ hu d)).continuousOn), ← productPair]
  apply integral_congr_ae
  exact .of_forall fun z => by
    change u z * fderiv ℝ φ z d + φ z * fderiv ℝ u z d = dot (gradient (u*φ) z) d
    rw [directional, fderiv_mul (hu.differentiable one_ne_zero z) (hφ.differentiable one_ne_zero z)]
    simp [add_apply, smul_apply]

theorem HasH1Gradient.weakGradient {v : Scalar} {q : Field} (h : HasH1Gradient v q) : WeakGradient v q := by
  intro φ hφ h0 d
  let Z := {p : Scalar × Field | ⟪p.1, derivativeTest φ hφ d⟫_ℝ + ⟪p.2, vectorTest φ hφ d⟫_ℝ = 0}
  have closed : IsClosed Z := isClosed_eq (continuous_fst.inner continuous_const |>.add
    (continuous_snd.inner continuous_const)) continuous_const
  have hs : {p | ∃ (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u),
      p = (scalarField u hu.continuous, gradientField u hu)} ⊆ Z := by
    rintro _ ⟨u, hu, rfl⟩
    exact classical_weak u hu φ hφ h0 d
  exact closure_minimal hs closed h

end
end Navier.HangingFaceFlux.RepairContract.TargetGap
