import Navier.Semantics.FreeSurfaceTriadAlgebra
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-! Actual integration by parts on the fixed physical slab, before any work
functional is extended to a graph-of-derivative closure. All coordinates are
physical metres, r=z+1; horizontal integrals are divided by (2*pi)^2.
-/
namespace Navier.Semantics.FreeSurfaceTriadGreen
open Set MeasureTheory FreeSurfaceTriadAlgebra
open scoped BigOperators ENNReal RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

abbrev Point := (ℝ×ℝ)×ℝ

def period : ℝ := 2*Real.pi
def square : Set (ℝ×ℝ) := Icc 0 period ×ˢ Icc 0 period
def slabBox : Set Point := square ×ˢ Icc 0 1
def horizontalMeasure : Measure (ℝ×ℝ) := (volume.restrict (Icc 0 period)).prod (volume.restrict (Icc 0 period))
def slabMeasure : Measure Point := horizontalMeasure.prod (volume.restrict (Icc 0 1))
def horizontalIntegral (f : (ℝ×ℝ) → ℝ) : ℝ := period^(-2:ℤ)*∫ p,f p ∂horizontalMeasure
def slabIntegral (f : Point → ℝ) : ℝ := period^(-2:ℤ)*∫ p,f p ∂slabMeasure

theorem period_pos : 0 < period := by unfold period; positivity

theorem horizontalMeasure_eq : horizontalMeasure = volume.restrict square := by
  rw [horizontalMeasure,Measure.prod_restrict]
  rfl

theorem slabMeasure_eq : slabMeasure = volume.restrict slabBox := by
  rw [slabMeasure,horizontalMeasure_eq,Measure.prod_restrict]
  rfl

theorem square_compact : IsCompact square := isCompact_Icc.prod isCompact_Icc

theorem slabBox_compact : IsCompact slabBox := square_compact.prod isCompact_Icc

instance horizontalMeasure_finite : IsFiniteMeasure horizontalMeasure := by
  constructor
  rw [horizontalMeasure_eq,Measure.restrict_apply_univ]
  exact square_compact.measure_lt_top

instance slabMeasure_finite : IsFiniteMeasure slabMeasure := by
  constructor
  rw [slabMeasure_eq,Measure.restrict_apply_univ]
  exact slabBox_compact.measure_lt_top

theorem continuous_integrable {f : Point → ℝ} (hf : Continuous f) : Integrable f slabMeasure := by
  rw [slabMeasure_eq]
  exact hf.continuousOn.integrableOn_compact slabBox_compact

theorem horizontal_continuous_integrable {f : (ℝ×ℝ) → ℝ} (hf : Continuous f) :
    Integrable f horizontalMeasure := by
  rw [horizontalMeasure_eq]
  exact hf.continuousOn.integrableOn_compact square_compact

structure ScalarC1 where
  value : Point → ℝ
  dx : Point → ℝ
  dy : Point → ℝ
  dr : Point → ℝ
  continuous_value : Continuous value
  continuous_dx : Continuous dx
  continuous_dy : Continuous dy
  continuous_dr : Continuous dr
  derivative_x : ∀ x y r, HasDerivAt (fun v => value ((v,y),r)) (dx ((x,y),r)) x
  derivative_y : ∀ x y r, HasDerivAt (fun v => value ((x,v),r)) (dy ((x,y),r)) y
  derivative_r : ∀ x y r, HasDerivAt (fun v => value ((x,y),v)) (dr ((x,y),r)) r

def ScalarC1.mul (f g : ScalarC1) : ScalarC1 where
  value := fun p => f.value p*g.value p
  dx := fun p => f.dx p*g.value p+f.value p*g.dx p
  dy := fun p => f.dy p*g.value p+f.value p*g.dy p
  dr := fun p => f.dr p*g.value p+f.value p*g.dr p
  continuous_value := f.continuous_value.mul g.continuous_value
  continuous_dx := (f.continuous_dx.mul g.continuous_value).add (f.continuous_value.mul g.continuous_dx)
  continuous_dy := (f.continuous_dy.mul g.continuous_value).add (f.continuous_value.mul g.continuous_dy)
  continuous_dr := (f.continuous_dr.mul g.continuous_value).add (f.continuous_value.mul g.continuous_dr)
  derivative_x := fun x y r => (f.derivative_x x y r).mul (g.derivative_x x y r)
  derivative_y := fun x y r => (f.derivative_y x y r).mul (g.derivative_y x y r)
  derivative_r := fun x y r => (f.derivative_r x y r).mul (g.derivative_r x y r)

def ScalarC1.PeriodicX (f : ScalarC1) : Prop := ∀ x y r, f.value ((x+period,y),r)=f.value ((x,y),r)
def ScalarC1.PeriodicY (f : ScalarC1) : Prop := ∀ x y r, f.value ((x,y+period),r)=f.value ((x,y),r)

theorem ScalarC1.slice_x_integral (f : ScalarC1) (y r : ℝ) :
    (∫ x in Icc 0 period, f.dx ((x,y),r))=f.value ((period,y),r)-f.value ((0,y),r) := by
  have cont : Continuous (fun x => f.dx ((x,y),r)) := f.continuous_dx.comp (by fun_prop)
  have result := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _hx => f.derivative_x x y r)
    (cont.intervalIntegrable 0 period)
  rw [intervalIntegral.integral_of_le period_pos.le,← integral_Icc_eq_integral_Ioc] at result
  exact result

theorem ScalarC1.slice_y_integral (f : ScalarC1) (x r : ℝ) :
    (∫ y in Icc 0 period, f.dy ((x,y),r))=f.value ((x,period),r)-f.value ((x,0),r) := by
  have cont : Continuous (fun y => f.dy ((x,y),r)) := f.continuous_dy.comp (by fun_prop)
  have result := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _hy => f.derivative_y x y r)
    (cont.intervalIntegrable 0 period)
  rw [intervalIntegral.integral_of_le period_pos.le,← integral_Icc_eq_integral_Ioc] at result
  exact result

theorem ScalarC1.slice_r_integral (f : ScalarC1) (x y : ℝ) :
    (∫ r in Icc 0 1, f.dr ((x,y),r))=f.value ((x,y),1)-f.value ((x,y),0) := by
  have cont : Continuous (fun r => f.dr ((x,y),r)) := f.continuous_dr.comp (by fun_prop)
  have result := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _hr => f.derivative_r x y r)
    (cont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),← integral_Icc_eq_integral_Ioc] at result
  exact result

theorem ScalarC1.integral_dx_zero (f : ScalarC1) (periodic : f.PeriodicX) : slabIntegral f.dx=0 := by
  have int := continuous_integrable f.continuous_dx
  rw [slabIntegral,slabMeasure,integral_prod_symm _ int]
  have zero (r : ℝ) : (∫ p,f.dx (p,r) ∂horizontalMeasure)=0 := by
    have c : Continuous (fun p => f.dx (p,r)) := f.continuous_dx.comp (by fun_prop)
    rw [horizontalMeasure,integral_prod_symm _ (horizontal_continuous_integrable c)]
    have slice (y : ℝ) : (∫ x in Icc 0 period, f.dx ((x,y),r))=0 := by
      rw [f.slice_x_integral,show f.value ((period,y),r)=f.value ((0,y),r) by
        simpa using periodic 0 y r,sub_self]
    simp_rw [slice]
    simp
  simp_rw [zero]
  simp

theorem ScalarC1.integral_dy_zero (f : ScalarC1) (periodic : f.PeriodicY) : slabIntegral f.dy=0 := by
  have int := continuous_integrable f.continuous_dy
  rw [slabIntegral,slabMeasure,integral_prod_symm _ int]
  have zero (r : ℝ) : (∫ p,f.dy (p,r) ∂horizontalMeasure)=0 := by
    have c : Continuous (fun p => f.dy (p,r)) := f.continuous_dy.comp (by fun_prop)
    rw [horizontalMeasure,integral_prod _ (horizontal_continuous_integrable c)]
    have slice (x : ℝ) : (∫ y in Icc 0 period, f.dy ((x,y),r))=0 := by
      rw [f.slice_y_integral,show f.value ((x,period),r)=f.value ((x,0),r) by
        simpa using periodic x 0 r,sub_self]
    simp_rw [slice]
    simp
  simp_rw [zero]
  simp

theorem ScalarC1.integral_dr (f : ScalarC1) :
    slabIntegral f.dr=horizontalIntegral (fun p => f.value (p,1)-f.value (p,0)) := by
  rw [slabIntegral,slabMeasure,integral_prod _ (continuous_integrable f.continuous_dr)]
  simp only [f.slice_r_integral,horizontalIntegral]

@[fun_prop] theorem primitiveOne_continuous : Continuous primitiveOne := by
  unfold primitiveOne
  fun_prop

@[fun_prop] theorem primitiveTwo_continuous : Continuous primitiveTwo := by
  unfold primitiveTwo
  fun_prop

@[fun_prop] theorem primitiveThree_continuous : Continuous primitiveThree := by
  unfold primitiveThree
  fun_prop

theorem stress_continuous (a b : Coeff) (i j : Fin 3) :
    Continuous (fun p : Point => stress a b p.1.1 p.1.2 p.2 i j) := by
  by_cases hi : i=2 <;> by_cases hj : j=2 <;> simp [stress,hi,hj]
  all_goals try dsimp only [phase]
  all_goals fun_prop

theorem stressDerivative_continuous (a b : Coeff) (i j k : Fin 3) :
    Continuous (fun p : Point => stressDerivative a b p.1.1 p.1.2 p.2 i j k) := by
  by_cases hk : k=2 <;> by_cases hi : i=2 <;> by_cases hj : j=2
  all_goals simp [stressDerivative,hk,hi,hj]
  all_goals try dsimp only [acceleration,velocity,fullConvection,phase]
  all_goals fun_prop

def stressScalar (a b : Coeff) (i j : Fin 3) : ScalarC1 where
  value := fun p => stress a b p.1.1 p.1.2 p.2 i j
  dx := fun p => stressDerivative a b p.1.1 p.1.2 p.2 i j 0
  dy := fun p => stressDerivative a b p.1.1 p.1.2 p.2 i j 1
  dr := fun p => stressDerivative a b p.1.1 p.1.2 p.2 i j 2
  continuous_value := stress_continuous a b i j
  continuous_dx := stressDerivative_continuous a b i j 0
  continuous_dy := stressDerivative_continuous a b i j 1
  continuous_dr := stressDerivative_continuous a b i j 2
  derivative_x := fun x y r => stress_dx a b x y r i j
  derivative_y := fun x y r => stress_dy a b x y r i j
  derivative_r := fun x y r => stress_dr a b x y r i j

theorem sine_period_x (m : Fin 6) (x y : ℝ) : Real.sin (phase m (x+period) y)=Real.sin (phase m x y) := by
  have same : phase m (x+period) y=phase m x y+(wave m 0:ℝ)*(2*Real.pi) := by unfold phase period; ring
  rw [same,Real.sin_add_int_mul_two_pi]

theorem sine_period_y (m : Fin 6) (x y : ℝ) : Real.sin (phase m x (y+period))=Real.sin (phase m x y) := by
  have same : phase m x (y+period)=phase m x y+(wave m 1:ℝ)*(2*Real.pi) := by unfold phase period; ring
  rw [same,Real.sin_add_int_mul_two_pi]

theorem cosine_period_x (m : Fin 6) (x y : ℝ) : Real.cos (phase m (x+period) y)=Real.cos (phase m x y) := by
  have same : phase m (x+period) y=phase m x y+(wave m 0:ℝ)*(2*Real.pi) := by unfold phase period; ring
  rw [same,Real.cos_add_int_mul_two_pi]

theorem cosine_period_y (m : Fin 6) (x y : ℝ) : Real.cos (phase m x (y+period))=Real.cos (phase m x y) := by
  have same : phase m x (y+period)=phase m x y+(wave m 1:ℝ)*(2*Real.pi) := by unfold phase period; ring
  rw [same,Real.cos_add_int_mul_two_pi]

theorem stress_periodic_x (a b : Coeff) (i j : Fin 3) : (stressScalar a b i j).PeriodicX := by
  intro x y r
  simp only [stressScalar,stress,sine_period_x,cosine_period_x]

theorem stress_periodic_y (a b : Coeff) (i j : Fin 3) : (stressScalar a b i j).PeriodicY := by
  intro x y r
  simp only [stressScalar,stress,sine_period_y,cosine_period_y]

/-- All actual C1 periodic vector fields with bottom value zero. There is no
finite-mode restriction and no Green identity among the fields of this type. -/
structure C1Field where
  component : Fin 3 → ScalarC1
  periodic_x : ∀ i, (component i).PeriodicX
  periodic_y : ∀ i, (component i).PeriodicY
  bottom_zero : ∀ p i, (component i).value (p,0)=0

def C1Field.derivative (w : C1Field) (i j : Fin 3) : Point → ℝ :=
  if j=0 then (w.component i).dx else if j=1 then (w.component i).dy else (w.component i).dr

theorem C1Field.derivative_continuous (w : C1Field) (i j : Fin 3) : Continuous (w.derivative i j) := by
  unfold C1Field.derivative
  split_ifs
  · exact (w.component i).continuous_dx
  · exact (w.component i).continuous_dy
  · exact (w.component i).continuous_dr

theorem green_component (a b : Coeff) (w : C1Field) (i j : Fin 3) :
    slabIntegral (fun p => stressDerivative a b p.1.1 p.1.2 p.2 i j j*(w.component i).value p+
      stress a b p.1.1 p.1.2 p.2 i j*w.derivative i j p)=0 := by
  let product := (stressScalar a b i j).mul (w.component i)
  fin_cases j
  · have periodic : product.PeriodicX := by
      intro x y r
      dsimp [product,ScalarC1.mul]
      rw [stress_periodic_x a b i 0 x y r,w.periodic_x i x y r]
    simpa [product,ScalarC1.mul,stressScalar,C1Field.derivative] using product.integral_dx_zero periodic
  · have periodic : product.PeriodicY := by
      intro x y r
      dsimp [product,ScalarC1.mul]
      rw [stress_periodic_y a b i 1 x y r,w.periodic_y i x y r]
    simpa [product,ScalarC1.mul,stressScalar,C1Field.derivative] using product.integral_dy_zero periodic
  · have formula := product.integral_dr
    have zero : (fun p => product.value (p,1)-product.value (p,0))=fun _ => (0:ℝ) := by
      funext p
      simp [product,ScalarC1.mul,stressScalar,stress_top_zero,w.bottom_zero]
    rw [zero] at formula
    simpa [product,ScalarC1.mul,stressScalar,C1Field.derivative,horizontalIntegral] using formula

theorem slabIntegral_add {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g) :
    slabIntegral (fun p => f p+g p)=slabIntegral f+slabIntegral g := by
  simp only [slabIntegral,integral_add (continuous_integrable hf) (continuous_integrable hg),mul_add]

theorem slabIntegral_neg (f : Point → ℝ) : slabIntegral (fun p => -f p)= -slabIntegral f := by
  simp only [slabIntegral,integral_neg,mul_neg]

theorem slabIntegral_sum {ι : Type} [Fintype ι] (f : ι → Point → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    slabIntegral (fun p => ∑ i,f i p)=∑ i,slabIntegral (f i) := by
  classical
  unfold slabIntegral
  rw [integral_finsetSum _ (fun i _ => continuous_integrable (hf i)),Finset.mul_sum]

theorem acceleration_continuous (a b : Coeff) (i : Fin 3) :
    Continuous (fun p : Point => acceleration a b p.1.1 p.1.2 p.2 i) := by
  dsimp only [acceleration,velocity,fullConvection,phase]
  fun_prop

theorem velocityGradient_continuous (a : Coeff) (i j : Fin 3) :
    Continuous (fun p : Point => velocityGradient a p.1.1 p.1.2 p.2 i j) := by
  unfold velocityGradient
  split_ifs
  all_goals dsimp only [phase]; fun_prop

theorem completeTensor_continuous (a b : Coeff) (i j : Fin 3) :
    Continuous (fun p : Point => completeTensor a b p.1.1 p.1.2 p.2 i j) :=
  ((velocityGradient_continuous a i j).add (velocityGradient_continuous a j i)).add
    (stress_continuous a b i j)

theorem acceleration_green (a b : Coeff) (w : C1Field) (i : Fin 3) :
    slabIntegral (fun p => acceleration a b p.1.1 p.1.2 p.2 i*(w.component i).value p)=
      ∑ j, slabIntegral (fun p => stress a b p.1.1 p.1.2 p.2 i j*w.derivative i j p) := by
  have h (j : Fin 3) := green_component a b w i j
  have hsplit (j : Fin 3) :
      slabIntegral (fun p => stressDerivative a b p.1.1 p.1.2 p.2 i j j*(w.component i).value p)+
      slabIntegral (fun p => stress a b p.1.1 p.1.2 p.2 i j*w.derivative i j p)=0 := by
    rw [←slabIntegral_add
      (f:=fun p => stressDerivative a b p.1.1 p.1.2 p.2 i j j*(w.component i).value p)
      (g:=fun p => stress a b p.1.1 p.1.2 p.2 i j*w.derivative i j p)
      ((stressDerivative_continuous a b i j j).mul (w.component i).continuous_value)
      ((stress_continuous a b i j).mul (w.derivative_continuous i j))]
    exact h j
  have total := Finset.sum_eq_zero (s:=Finset.univ) (fun j _ => hsplit j)
  rw [Finset.sum_add_distrib] at total
  have derived : (∑ j,slabIntegral (fun p =>
      stressDerivative a b p.1.1 p.1.2 p.2 i j j*(w.component i).value p))=
      -slabIntegral (fun p => acceleration a b p.1.1 p.1.2 p.2 i*(w.component i).value p) := by
    rw [←slabIntegral_sum (fun j p =>
      stressDerivative a b p.1.1 p.1.2 p.2 i j j*(w.component i).value p) (fun j =>
      (stressDerivative_continuous a b i j j).mul (w.component i).continuous_value),←slabIntegral_neg]
    congr 1
    funext p
    rw [←Finset.sum_mul,stress_divergence]
    ring
  rw [derived] at total
  linarith

def strain (D : Tensor) (i j : Fin 3) : ℝ := (D i j+D j i)/2

theorem symmetric_contraction (T D : Tensor) (symmetric : ∀ i j,T i j=T j i) :
    (∑ i,∑ j,T i j*strain D i j)=∑ i,∑ j,T i j*D i j := by
  have swap : (∑ i,∑ j,T i j*D j i)=∑ i,∑ j,T i j*D i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [symmetric j i]
  simp only [strain,mul_div,mul_add,add_div,Finset.sum_add_distrib,←Finset.sum_div]
  rw [swap]
  ring

/-- Physical acceleration plus the actual viscous action. This is defined before
and independently of its stress representation. The normalization is work per
unit horizontal physical area, with rho=mu=height=1. -/
def physicalWorkC1 (a b : Coeff) (w : C1Field) : ℝ :=
  slabIntegral (fun p => ∑ i,acceleration a b p.1.1 p.1.2 p.2 i*(w.component i).value p)+
  slabIntegral (fun p => ∑ i,∑ j,
    (velocityGradient a p.1.1 p.1.2 p.2 i j+velocityGradient a p.1.1 p.1.2 p.2 j i)*
      strain (fun k l => w.derivative k l p) i j)

theorem physical_green (a b : Coeff) (w : C1Field) :
    physicalWorkC1 a b w=slabIntegral (fun p => ∑ i,∑ j,
      completeTensor a b p.1.1 p.1.2 p.2 i j*strain (fun k l => w.derivative k l p) i j) := by
  have accel : slabIntegral (fun p => ∑ i,acceleration a b p.1.1 p.1.2 p.2 i*(w.component i).value p)=
      slabIntegral (fun p => ∑ i,∑ j,stress a b p.1.1 p.1.2 p.2 i j*w.derivative i j p) := by
    rw [slabIntegral_sum (fun i p => acceleration a b p.1.1 p.1.2 p.2 i*(w.component i).value p)
      (fun i => (acceleration_continuous a b i).mul (w.component i).continuous_value)]
    simp_rw [acceleration_green a b w]
    rw [slabIntegral_sum (fun i p => ∑ j,stress a b p.1.1 p.1.2 p.2 i j*w.derivative i j p)
      (fun i => continuous_finsetSum _ (fun j _ =>
        (stress_continuous a b i j).mul (w.derivative_continuous i j)))]
    apply Finset.sum_congr rfl
    intro i _
    exact (slabIntegral_sum (fun j p => stress a b p.1.1 p.1.2 p.2 i j*w.derivative i j p)
      (fun j => (stress_continuous a b i j).mul (w.derivative_continuous i j))).symm
  have symm (p : Point) := symmetric_contraction (stress a b p.1.1 p.1.2 p.2)
    (fun i j => w.derivative i j p) (stress_symmetric a b p.1.1 p.1.2 p.2)
  unfold physicalWorkC1
  rw [accel]
  simp_rw [←symm]
  rw [←slabIntegral_add (f:=fun p => ∑ i,∑ j,stress a b p.1.1 p.1.2 p.2 i j*
      strain (fun k l => w.derivative k l p) i j)
    (g:=fun p => ∑ i,∑ j,
      (velocityGradient a p.1.1 p.1.2 p.2 i j+velocityGradient a p.1.1 p.1.2 p.2 j i)*
        strain (fun k l => w.derivative k l p) i j) (by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (stress_continuous a b i j).mul
      (((w.derivative_continuous i j).add (w.derivative_continuous j i)).div_const 2)) (by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact ((velocityGradient_continuous a i j).add (velocityGradient_continuous a j i)).mul
      (((w.derivative_continuous i j).add (w.derivative_continuous j i)).div_const 2))]
  congr 1
  funext p
  simp only [completeTensor,add_mul,Finset.sum_add_distrib]
  ring

theorem C1Field.top_trace_bound (w : C1Field) (i : Fin 3) :
    horizontalIntegral (fun p => ((w.component i).value (p,1))^2) ≤
      slabIntegral (fun p => ((w.component i).value p)^2+((w.component i).dr p)^2) := by
  let f := w.component i
  have identity := (f.mul f).integral_dr
  have top : horizontalIntegral (fun p => ((w.component i).value (p,1))^2)=
      slabIntegral (fun p => 2*f.value p*f.dr p) := by
    have hs : (fun p => (f.mul f).value (p,1)-(f.mul f).value (p,0))=
        fun p => ((w.component i).value (p,1))^2 := by
      funext p
      simp [f,ScalarC1.mul,w.bottom_zero,pow_two]
    rw [hs] at identity
    rw [←identity]
    congr 1
    funext p
    dsimp [ScalarC1.mul]
    ring
  rw [top]
  unfold slabIntegral
  apply mul_le_mul_of_nonneg_left _ (zpow_nonneg period_pos.le _)
  apply integral_mono (continuous_integrable ((continuous_const.mul f.continuous_value).mul f.continuous_dr)) (continuous_integrable (by
    exact (f.continuous_value.pow 2).add (f.continuous_dr.pow 2)))
  intro p
  change 2*f.value p*f.dr p ≤ f.value p^2+f.dr p^2
  nlinarith [sq_nonneg (f.value p-f.dr p)]

end
end Navier.Semantics.FreeSurfaceTriadGreen
