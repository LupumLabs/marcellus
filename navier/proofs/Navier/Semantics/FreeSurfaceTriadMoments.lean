import Navier.Semantics.FreeSurfaceTriadTestClosure
import Navier.Semantics.FreeSurfaceHorizontalRealization

/-! Exact physical-area orthogonality and polynomial moments of the full
six-mode complete tensor. No quadrature samples or source-reported values are
used as mathematical authority. -/
namespace Navier.Semantics.FreeSurfaceTriadMoments
open Set MeasureTheory FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen
open scoped BigOperators ENNReal RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
noncomputable section

abbrev HorizontalRealization := FreeSurfaceHorizontalRealization.Horizontal

theorem horizontalIntegral_eq_patchMean (f : (ℝ×ℝ) → ℝ) (hf : Continuous f) :
    horizontalIntegral f=FreeSurfaceHorizontalRealization.patchMean (fun x => f (x 0,x 1)) := by
  rw [horizontalIntegral,horizontalMeasure,integral_prod _ (horizontal_continuous_integrable hf)]
  unfold FreeSurfaceHorizontalRealization.patchMean
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,
    intervalIntegral.integral_of_le FreeSurfaceHorizontalRealization.period_pos.le,
    ←integral_Icc_eq_integral_Ioc,integral_const_mul]
  change period^(-2:ℤ)*(∫ x in Icc 0 period,∫ y in Icc 0 period,f (x,y))=
    period⁻¹*(period⁻¹*(∫ x in Icc 0 period,∫ y in Icc 0 period,f (x,y)))
  simp only [zpow_neg,pow_two,zpow_ofNat]
  ring

def catalog : FreeSurfaceHorizontalRealization.Band (Fin 6) where
  frequency m := ⟨wave m,by
    have nonzero : ∀ n : Fin 6,wave n≠0 := by decide
    exact nonzero m⟩
  distinct := by decide
  noOpposite := by decide

def quadratureCoefficients (c s : ℝ) : FreeSurfaceCellCertificate.PhaseVector :=
  WithLp.toLp 2 ![c/Real.sqrt 2,s/Real.sqrt 2]

theorem quadratureCoefficients_height (c s : ℝ) (m : Fin 6) (x : HorizontalRealization) :
    FreeSurfaceHorizontalRealization.height (wave m) (quadratureCoefficients c s) x=
      c*Real.cos (phase m (x 0) (x 1))+s*Real.sin (phase m (x 0) (x 1)) := by
  rw [FreeSurfaceHorizontalRealization.height_apply]
  simp only [quadratureCoefficients,PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    FreeSurfaceHorizontalRealization.angle,phase]
  field_simp

theorem quadratureCoefficients_norm_sq (c s : ℝ) :
    ‖quadratureCoefficients c s‖^2=(c^2+s^2)/2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [quadratureCoefficients,Fin.sum_univ_two,PiLp.toLp_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  ring

theorem horizontal_series_square (c s : Fin 6 → ℝ) :
    horizontalIntegral (fun p => (∑ m,(c m*Real.cos (phase m p.1 p.2)+
      s m*Real.sin (phase m p.1 p.2)))^2)=∑ m,(c m^2+s m^2)/2 := by
  rw [horizontalIntegral_eq_patchMean _ (by dsimp only [phase]; fun_prop)]
  have representation : (fun x : HorizontalRealization =>
      (∑ m,(c m*Real.cos (phase m (x 0) (x 1))+s m*Real.sin (phase m (x 0) (x 1))))^2)=
      fun x => (FreeSurfaceHorizontalRealization.bandHeight catalog
        (fun m => quadratureCoefficients (c m) (s m)) x)^2 := by
    funext x
    simp only [FreeSurfaceHorizontalRealization.bandHeight,catalog,quadratureCoefficients_height]
  rw [representation,FreeSurfaceHorizontalRealization.bandHeight_mean_square]
  exact Finset.sum_congr rfl (fun m _ => quadratureCoefficients_norm_sq (c m) (s m))

def tensorCos (a _b : Coeff) (r : ℝ) (i j : Fin 3) (m : Fin 6) : ℝ :=
  if i=2 ∧ j=2 then
    ((wave m 0:ℝ)*nonlinear a m 0+(wave m 1:ℝ)*nonlinear a m 1)/2*primitiveThree r
  else if i=2 ∨ j=2 then 0
  else r*((horizontalWave m j)*amplitude a m i+(horizontalWave m i)*amplitude a m j)

def tensorSin (a b : Coeff) (r : ℝ) (i j : Fin 3) (m : Fin 6) : ℝ :=
  if i=2 ∧ j=2 then 0 else
  if j=2 then amplitude a m i+amplitude b m i*primitiveOne r+nonlinear a m i/2*primitiveTwo r
  else if i=2 then amplitude a m j+amplitude b m j*primitiveOne r+nonlinear a m j/2*primitiveTwo r
  else 0

theorem tensor_synthesis (a b : Coeff) (x y r : ℝ) (i j : Fin 3) :
    completeTensor a b x y r i j=∑ m,
      (tensorCos a b r i j m*Real.cos (phase m x y)+tensorSin a b r i j m*Real.sin (phase m x y)) := by
  fin_cases i <;> fin_cases j <;>
    simp [completeTensor,velocityGradient,stress,tensorCos,tensorSin,
      horizontalWave,amplitude,nonlinear,wave,Fin.sum_univ_succ] <;> ring

theorem tensor_horizontal_square (a b : Coeff) (r : ℝ) (i j : Fin 3) :
    horizontalIntegral (fun p => completeTensor a b p.1 p.2 r i j^2)=
      ∑ m,(tensorCos a b r i j m^2+tensorSin a b r i j m^2)/2 := by
  simp_rw [tensor_synthesis]
  exact horizontal_series_square _ _

theorem slabIntegral_fiber (f : Point → ℝ) (hf : Continuous f) :
    slabIntegral f=∫ r in Icc (0:ℝ) 1,horizontalIntegral (fun p => f (p,r)) := by
  rw [slabIntegral,slabMeasure,integral_prod_symm _ (continuous_integrable hf)]
  simp only [horizontalIntegral,integral_const_mul]

theorem completeTensorL2_norm_sq (a b : Coeff) :
    ‖FreeSurfaceTriadTestClosure.completeTensorL2 a b‖^2=
      ∑ i,∑ j,∫ p,(completeTensor a b p.1.1 p.1.2 p.2 i j)^2 ∂slabMeasure := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact FreeSurfaceTriadTestClosure.slabL2_norm_sq _ (completeTensor_continuous a b i j)

/-- Actual squared stress majorant at one physical time, in W/m². -/
def squaredWorkMajorant (a b : Coeff) : ℝ :=
  period^(-2:ℤ)/2*‖FreeSurfaceTriadTestClosure.completeTensorL2 a b‖^2

theorem squaredWorkMajorant_eq_fibers (a b : Coeff) : squaredWorkMajorant a b=
    (1/2:ℝ)*∑ i,∑ j,∫ r in Icc (0:ℝ) 1,
      horizontalIntegral (fun p => completeTensor a b p.1 p.2 r i j^2) := by
  rw [squaredWorkMajorant,completeTensorL2_norm_sq]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have fiber := slabIntegral_fiber
    (fun p => completeTensor a b p.1.1 p.1.2 p.2 i j^2) ((completeTensor_continuous a b i j).pow 2)
  change period^(-2:ℤ)/2*(∫ p,completeTensor a b p.1.1 p.1.2 p.2 i j^2 ∂slabMeasure)=_
  rw [←fiber,slabIntegral]
  ring

theorem squaredWorkMajorant_eq_horizontal_modes (a b : Coeff) : squaredWorkMajorant a b=
    (1/4:ℝ)*∑ i,∑ j,∫ r in Icc (0:ℝ) 1,
      ∑ m,(tensorCos a b r i j m^2+tensorSin a b r i j m^2) := by
  rw [squaredWorkMajorant_eq_fibers]
  simp_rw [tensor_horizontal_square]
  simp only [←Finset.sum_div,integral_div]
  ring

end
end Navier.Semantics.FreeSurfaceTriadMoments
