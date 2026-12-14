import Navier.Semantics.FreeSurfacePoloidalTriadWeak

/-! An independently admitted doubled-harmonic test. Its normal top trace is
4c cos(2x), retained in the existing free-top weak space. -/
namespace Navier.Semantics.FreeSurfacePoloidalTriadTest
open Set MeasureTheory FreeSurfacePoloidalTriadAlgebra FreeSurfacePoloidalTriadConvection
open FreeSurfacePoloidalTriadMoments FreeSurfacePoloidalTriadWeak
open FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure FreeSurfaceWeakPhysicalWork
open FreeSurfaceWeakPeriodic FreeSurfaceWeakIntrinsicTrace FreeSurfaceWeakSmoothEmbedding
open FreeSurfaceTriadMoments (slabIntegral_fiber)
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def sineLinear (c : ℝ) : ScalarC1 where
  value p := c*p.2*Real.sin (2*p.1.1)
  dx p := 2*c*p.2*Real.cos (2*p.1.1)
  dy _ := 0
  dr p := c*Real.sin (2*p.1.1)
  continuous_value := by fun_prop
  continuous_dx := by fun_prop
  continuous_dy := continuous_const
  continuous_dr := by fun_prop
  derivative_x x y r := by
    convert! (((Real.hasDerivAt_sin (2*x)).comp x ((hasDerivAt_id x).const_mul 2)).const_mul (c*r)) using 1
    all_goals first | rfl | ring
  derivative_y x y r := hasDerivAt_const y (c*r*Real.sin (2*x))
  derivative_r x y r := by
    convert! ((hasDerivAt_id r).const_mul c).mul_const (Real.sin (2*x)) using 1
    all_goals first | rfl | ring

def cosineQuadratic (c : ℝ) : ScalarC1 where
  value p := c*p.2^2*Real.cos (2*p.1.1)
  dx p := -2*c*p.2^2*Real.sin (2*p.1.1)
  dy _ := 0
  dr p := 2*c*p.2*Real.cos (2*p.1.1)
  continuous_value := by fun_prop
  continuous_dx := by fun_prop
  continuous_dy := continuous_const
  continuous_dr := by fun_prop
  derivative_x x y r := by
    convert! (((Real.hasDerivAt_cos (2*x)).comp x ((hasDerivAt_id x).const_mul 2)).const_mul (c*r^2)) using 1
    all_goals first | rfl | ring
  derivative_y x y r := hasDerivAt_const y (c*r^2*Real.cos (2*x))
  derivative_r x y r := by
    convert! (((hasDerivAt_id r).pow 2).const_mul c).mul_const (Real.cos (2*x)) using 1
    all_goals simp only [id_eq]
    all_goals ring

def field (c : ℝ) : C1Field where
  component i := if i=2 then cosineQuadratic (4*c) else sineLinear (if i=0 then -4*c else 0)
  periodic_x i x y r := by
    have hs : Real.sin (2*(x+period))=Real.sin (2*x) := by
      simpa [phase,wave] using sine_period_x (6 : Fin 7) x y
    have hc : Real.cos (2*(x+period))=Real.cos (2*x) := by
      simpa [phase,wave] using cosine_period_x (6 : Fin 7) x y
    fin_cases i <;> simp [sineLinear,cosineQuadratic,hs,hc]
  periodic_y i x y r := by fin_cases i <;> simp [sineLinear,cosineQuadratic]
  bottom_zero p i := by fin_cases i <;> simp [sineLinear,cosineQuadratic]

def value (c x r : ℝ) : Vector := ![-4*c*r*Real.sin (2*x),0,4*c*r^2*Real.cos (2*x)]
def gradient (c x r : ℝ) : Tensor :=
  ![![-8*c*r*Real.cos (2*x),0,-4*c*Real.sin (2*x)],![0,0,0],
    ![-8*c*r^2*Real.sin (2*x),0,8*c*r*Real.cos (2*x)]]
def testStrain (c x r : ℝ) (i j : Fin 3) : ℝ := (gradient c x r i j+gradient c x r j i)/2

theorem field_value (c : ℝ) (p : Point) (i : Fin 3) : ((field c).component i).value p=value c p.1.1 p.2 i := by
  fin_cases i <;> simp [field,value,sineLinear,cosineQuadratic]

theorem field_derivative (c : ℝ) (p : Point) (i j : Fin 3) : (field c).derivative i j p=gradient c p.1.1 p.2 i j := by
  fin_cases i <;> fin_cases j <;> simp [field,C1Field.derivative,gradient,sineLinear,cosineQuadratic]
  all_goals ring_nf
  all_goals simp

theorem compatible (c : ℝ) : embedC1 (field c)∈CompatibleWeakFields := by
  refine ⟨embedC1_intrinsic_zero_bottom _,?_⟩
  rw [weakJet_embedC1]
  apply c1Jet_solenoidal
  intro p
  simp_rw [field_derivative]
  simp [gradient,Fin.sum_univ_succ]

theorem top_normal (c : ℝ) (p : ℝ×ℝ) :
    ((field c).component 2).value (p,1)=4*c*Real.cos (2*p.1) := by
  rw [field_value]
  simp [value]

theorem nonzero_top_normal : ((field 1).component 2).value ((0,0),1)=4 := by
  rw [top_normal]
  norm_num

theorem intrinsic_top_normal (c : ℝ) :
    FreeSurfaceWeakSlabMoments.topTrace ((embedC1 (field c)).value 2)
      ((embedC1 (field c)).derivative 2 2) =ᵐ[horizontalMeasure]
        fun p => 4*c*Real.cos (2*p.1) := by
  filter_upwards [c1_topTrace_ae (field c) 2] with p hp
  rw [hp,top_normal]

def valueCos (c r : ℝ) (m : Fin 7) : Vector := if m=6 then ![0,0,4*c*r^2] else 0
def valueSin (c r : ℝ) (m : Fin 7) : Vector := if m=6 then ![-4*c*r,0,0] else 0
def strainCos (c r : ℝ) (i j : Fin 3) (m : Fin 7) : ℝ :=
  if m=6 then (![![-8*c*r,0,0],![0,0,0],![0,0,8*c*r]] : Tensor) i j else 0
def strainSin (c r : ℝ) (i j : Fin 3) (m : Fin 7) : ℝ :=
  if m=6 then (![![0,0,-c*(2+4*r^2)],![0,0,0],![-c*(2+4*r^2),0,0]] : Tensor) i j else 0

theorem value_series (c x y r : ℝ) (i : Fin 3) :
    value c x r i=series (fun m => valueCos c r m i) (fun m => valueSin c r m i) (x,y) := by
  fin_cases i <;> simp [value,series,valueCos,valueSin,phase,wave,Fin.sum_univ_succ]

theorem strain_series (c x y r : ℝ) (i j : Fin 3) :
    testStrain c x r i j=series (strainCos c r i j) (strainSin c r i j) (x,y) := by
  fin_cases i <;> fin_cases j <;>
    simp [testStrain,gradient,series,strainCos,strainSin,phase,wave] <;> ring

theorem field_strain (c : ℝ) (p : Point) (i j : Fin 3) :
    FreeSurfaceTriadGreen.strain (fun k l => (field c).derivative k l p) i j=testStrain c p.1.1 p.2 i j := by
  simp only [FreeSurfaceTriadGreen.strain,field_derivative,testStrain]

/-- The existing L2 strain norm agrees with actual C1 dissipation. -/
theorem dissipation_embed (w : C1Field) : FreeSurfacePairedWork.dissipation (embedC1 w)=
    2*slabIntegral (fun p => ∑ i,∑ j,
      FreeSurfaceTriadGreen.strain (fun k l => w.derivative k l p) i j^2) := by
  rw [FreeSurfacePairedWork.dissipation,FreeSurfacePairedWork.strainTensor,
    weakJet_embedC1,c1_strain_tensor,←real_inner_self_eq_norm_sq,tensorL2_inner]
  have smooth (i j : Fin 3) : Continuous (fun p =>
      FreeSurfaceTriadGreen.strain (fun k l => w.derivative k l p) i j) :=
    ((w.derivative_continuous i j).add (w.derivative_continuous j i)).div_const 2
  unfold slabIntegral
  rw [integral_finsetSum (f := fun i p => ∑ j,FreeSurfaceTriadGreen.strain
    (fun k l => w.derivative k l p) i j^2) _ (fun i _ => continuous_integrable (continuous_finsetSum _
      (fun j _ => (smooth i j).pow 2)))]
  have row (i : Fin 3) : (∫ p,∑ j,FreeSurfaceTriadGreen.strain (fun k l => w.derivative k l p) i j^2 ∂slabMeasure)=
      ∑ j,∫ p,FreeSurfaceTriadGreen.strain (fun k l => w.derivative k l p) i j^2 ∂slabMeasure :=
    integral_finsetSum _ (fun j _ => continuous_integrable ((smooth i j).pow 2))
  simp_rw [row,pow_two]
  ring

theorem dissipation_horizontal (c r : ℝ) :
    2*horizontalIntegral (fun p => ∑ i,∑ j,testStrain c p.1 r i j^2)=c^2*(8+160*r^2+32*r^4) := by
  have continuousStrain (i j : Fin 3) : Continuous (fun p : ℝ×ℝ => testStrain c p.1 r i j) := by
    fin_cases i <;> fin_cases j <;> unfold testStrain gradient <;> fun_prop
  rw [horizontal_sum (fun i p => ∑ j,testStrain c p.1 r i j^2) (fun i =>
    continuous_finsetSum _ (fun j _ => (continuousStrain i j).pow 2))]
  have row (i : Fin 3) := horizontal_sum (fun j p => testStrain c p.1 r i j^2)
    (fun j => (continuousStrain i j).pow 2)
  have component (i j : Fin 3) : horizontalIntegral (fun p => testStrain c p.1 r i j^2)=
      ∑ m,(strainCos c r i j m*strainCos c r i j m+strainSin c r i j m*strainSin c r i j m)/2 := by
    calc
      _ = horizontalIntegral (fun p => series (strainCos c r i j) (strainSin c r i j) p*
          series (strainCos c r i j) (strainSin c r i j) p) := by
        congr 1
        funext p
        rw [strain_series c p.1 p.2 r i j,pow_two]
      _ = _ := horizontal_bilinear _ _ _ _
  simp_rw [row,component]
  simp [strainCos,strainSin,Fin.sum_univ_succ]
  ring

theorem dissipation_shape_integral :
    (∫ r in Icc (0:ℝ) 1,8+160*r^2+32*r^4)=1016/15 := by
  have expand : (fun r : ℝ => 8+160*r^2+32*r^4)=fun r =>
      ∑ i : Fin 5,(![8,0,160,0,32] : Fin 5 → ℝ) i*r^i.val := by
    funext r
    simp [Fin.sum_univ_succ]
    ring
  rw [expand,polynomial_integral]
  norm_num [Fin.sum_univ_succ]

theorem exact_dissipation (c : ℝ) :
    FreeSurfacePairedWork.dissipation (embedC1 (field c))=c^2*(1016/15) := by
  rw [dissipation_embed]
  simp_rw [field_strain]
  have smooth : Continuous (fun p : Point => ∑ i,∑ j,testStrain c p.1.1 p.2 i j^2) := by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    fin_cases i <;> fin_cases j <;> unfold testStrain gradient <;> fun_prop
  rw [slabIntegral_fiber _ smooth,←integral_const_mul]
  simp_rw [dissipation_horizontal]
  rw [integral_const_mul,dissipation_shape_integral]

end
end Navier.Semantics.FreeSurfacePoloidalTriadTest
