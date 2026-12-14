import Navier.Semantics.FreeSurfaceSurfaceActiveUpper
import Navier.Semantics.FreeSurfaceSurfaceActiveFourier
import Navier.Semantics.FreeSurfacePoloidalTriadUpperFixture

/-! Actual complete-tensor Fourier layout. The mean has unit weight and every
retained nonzero wave has weight one half, with the viscous and auxiliary
parts added before any square. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout
open Set MeasureTheory FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveMoments
open FreeSurfaceSurfaceActiveWork FreeSurfaceSurfaceActiveWeak FreeSurfaceSurfaceActiveStress
open FreeSurfaceSurfaceActiveUpper
open FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceSurfaceActiveSpectrum (wave phase)
open FreeSurfacePoloidalTriadMoments (series)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def cosineEntry (i j : Fin 3) : Prop := (i≠2 ∧ j≠2) ∨ (i=2 ∧ j=2)
instance (i j : Fin 3) : Decidable (cosineEntry i j) := by unfold cosineEntry; infer_instance

def tensorHorizontal (i j : Fin 3) : Mode → (ℝ×ℝ) → ℝ
  | none => fun _ => 1
  | some m => fun x => if cosineEntry i j then Real.cos (phase m.castSucc x.1 x.2)
    else Real.sin (phase m.castSucc x.1 x.2)
def primaryViscous (a : Coeff) (p : Fin 3) (i j : Fin 3) (r : ℝ) : ℝ :=
  2*(if cosineEntry i j then strainCos a r i j ⟨p.val,by omega⟩
    else strainSin a r i j ⟨p.val,by omega⟩)
def viscousProfile (a : Coeff) (m : Fin 8) (i j : Fin 3) (r : ℝ) : ℝ :=
  if m.val=0 then primaryViscous a 0 i j r else
  if m.val=1 then primaryViscous a 1 i j r else
  if m.val=2 then primaryViscous a 2 i j r else 0
def tensorProfile (a b : Coeff) (z n : Height) (s : Shear) (i j : Fin 3) : Mode → ℝ → ℝ
  | none => profile a b z n s i j none
  | some m => fun r => viscousProfile a m i j r+profile a b z n s i j (some m) r

theorem viscous_synthesis (a : Coeff) (p : Point) (i j : Fin 3) :
    viscous a p i j=∑ m : Fin 8,tensorHorizontal i j (some m) p.1*viscousProfile a m i j p.2 := by
  have twice : viscous a p i j=2*FreeSurfaceSurfaceActiveAlgebra.strain a p.1.1 p.1.2 p.2 i j := by
    unfold viscous FreeSurfaceSurfaceActiveAlgebra.strain
    ring
  rw [twice,strain_series]
  fin_cases i <;> fin_cases j <;>
    simp [tensorHorizontal,viscousProfile,primaryViscous,cosineEntry,series,strainCos,strainSin,
      gradientCos,gradientSin,depthCos,depthSin,velocityCos,velocitySin,
      FreeSurfacePoloidalTriadConvection.wave,FreeSurfacePoloidalTriadConvection.phase,
      wave,phase,Fin.sum_univ_succ] <;> ring

theorem stress_horizontal_relayout (a b : Coeff) (z n : Height) (s : Shear)
    (i j : Fin 3) (m : Mode) (p : Point) :
    horizontal i j m p.1*profile a b z n s i j m p.2=
      tensorHorizontal i j m p.1*profile a b z n s i j m p.2 := by
  cases m <;> fin_cases i <;> fin_cases j <;> simp [horizontal,tensorHorizontal,cosineEntry,profile]

theorem completeTensor_synthesis (a b : Coeff) (z n : Height) (s : Shear) (p : Point) (i j : Fin 3) :
    completeTensor a b z n s p i j=
      ∑ m : Mode,tensorHorizontal i j m p.1*tensorProfile a b z n s i j m p.2 := by
  unfold completeTensor
  rw [viscous_synthesis]
  simp_rw [stress,stress_horizontal_relayout]
  simp [tensorProfile,Fintype.sum_option,Finset.sum_add_distrib,mul_add,tensorHorizontal]
  ring

def retainedSeries (c s : Fin 8 → ℝ) (x : ℝ×ℝ) : ℝ :=
  ∑ m,(c m*Real.cos (phase m.castSucc x.1 x.2)+s m*Real.sin (phase m.castSucc x.1 x.2))
def extend (f : Fin 8 → ℝ) (m : Fin 9) : ℝ := if h : m.val<8 then f ⟨m.val,h⟩ else 0
@[simp] theorem extend_castSucc (f : Fin 8 → ℝ) (m : Fin 8) : extend f m.castSucc=f m := by
  simp [extend,m.isLt]
@[simp] theorem extend_last (f : Fin 8 → ℝ) : extend f (Fin.last 8)=0 := by simp [extend]
theorem series_extend (c s : Fin 8 → ℝ) (x : ℝ×ℝ) :
    FreeSurfaceSurfaceActiveFourier.series (extend c) (extend s) x=retainedSeries c s x := by
  unfold FreeSurfaceSurfaceActiveFourier.series retainedSeries
  rw [Fin.sum_univ_castSucc]
  simp only [extend_castSucc,extend_last,zero_mul,add_zero]

theorem horizontal_mean_square (n : ℝ) (c s : Fin 9 → ℝ) :
    horizontalIntegral (fun p => (n+FreeSurfaceSurfaceActiveFourier.series c s p)^2)=
      n^2+∑ m,(c m^2+s m^2)/2 := by
  have expand : (fun p => (n+FreeSurfaceSurfaceActiveFourier.series c s p)^2)=
      fun p => n^2+n*FreeSurfaceSurfaceActiveFourier.series c s p+
        (n+FreeSurfaceSurfaceActiveFourier.series c s p)*FreeSurfaceSurfaceActiveFourier.series c s p := by
    funext p
    ring
  have intN : Integrable (fun p : ℝ×ℝ => n^2) horizontalMeasure := horizontal_continuous_integrable continuous_const
  have intF : Integrable (fun p => n*FreeSurfaceSurfaceActiveFourier.series c s p) horizontalMeasure :=
    (horizontal_continuous_integrable (FreeSurfaceSurfaceActiveFourier.series_continuous c s)).const_mul n
  have intP : Integrable (fun p => (n+FreeSurfaceSurfaceActiveFourier.series c s p)*
      FreeSurfaceSurfaceActiveFourier.series c s p) horizontalMeasure :=
    horizontal_continuous_integrable ((continuous_const.add
      (FreeSurfaceSurfaceActiveFourier.series_continuous c s)).mul
      (FreeSurfaceSurfaceActiveFourier.series_continuous c s))
  have linear : horizontalIntegral (fun p => n*FreeSurfaceSurfaceActiveFourier.series c s p)=0 := by
    unfold horizontalIntegral
    rw [integral_const_mul]
    have zero := FreeSurfaceSurfaceActiveFourier.horizontal_mean c s
    unfold horizontalIntegral at zero
    calc
      _ = n*(period^(-2:ℤ)*(∫ p,FreeSurfaceSurfaceActiveFourier.series c s p ∂horizontalMeasure)) := by ring
      _ = 0 := by rw [zero,mul_zero]
  have product := FreeSurfaceSurfaceActiveFourier.horizontal_mean_bilinear n c s c s
  rw [expand,horizontalIntegral,integral_add
    (f := fun p => n^2+n*FreeSurfaceSurfaceActiveFourier.series c s p)
    (g := fun p => (n+FreeSurfaceSurfaceActiveFourier.series c s p)*FreeSurfaceSurfaceActiveFourier.series c s p)
    (intN.add intF) intP,
    integral_add (f := fun _ => n^2) (g := fun p => n*FreeSurfaceSurfaceActiveFourier.series c s p) intN intF]
  unfold horizontalIntegral at linear product
  have constant := FreeSurfacePoloidalTriadUpperFixture.horizontal_constant (n^2)
  unfold horizontalIntegral at constant
  simp_rw [←pow_two] at product
  linear_combination constant+linear+product

theorem retained_mean_square (n : ℝ) (c s : Fin 8 → ℝ) :
    horizontalIntegral (fun x => (n+retainedSeries c s x)^2)=n^2+∑ m,(c m^2+s m^2)/2 := by
  simp_rw [←series_extend]
  rw [horizontal_mean_square,Fin.sum_univ_castSucc]
  simp only [extend_castSucc,extend_last,zero_pow (by decide : (2:ℕ)≠0),zero_div,add_zero]

theorem tensor_mean_series (a b : Coeff) (z n : Height) (s : Shear) (p : Point) (i j : Fin 3) :
    completeTensor a b z n s p i j=tensorProfile a b z n s i j none p.2+
      retainedSeries (fun m => if cosineEntry i j then tensorProfile a b z n s i j (some m) p.2 else 0)
        (fun m => if cosineEntry i j then 0 else tensorProfile a b z n s i j (some m) p.2) p.1 := by
  rw [completeTensor_synthesis,Fintype.sum_option]
  by_cases h : cosineEntry i j <;>
    simp [retainedSeries,tensorHorizontal,h,mul_comm]

theorem tensor_horizontal_square (a b : Coeff) (z n : Height) (s : Shear) (i j : Fin 3) (r : ℝ) :
    horizontalIntegral (fun x => completeTensor a b z n s (x,r) i j^2)=
      tensorProfile a b z n s i j none r^2+
        ∑ m : Fin 8,tensorProfile a b z n s i j (some m) r^2/2 := by
  simp_rw [tensor_mean_series]
  rw [retained_mean_square]
  by_cases h : cosineEntry i j <;> simp [h]

end
end Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout
