import Navier.Semantics.FreeSurfacePairedWorkTime
import Navier.Semantics.FreeSurfaceWeakSmoothEmbedding

/-! The actual fixed six-wave transverse/poloidal tests. The poloidal normal
velocity and its top trace are part of the field, never dropped. These C1
fields embed into the existing intrinsic-bottom weak realization. -/
namespace Navier.CompleteWorkWitness.TestFields
open Set MeasureTheory
open Navier.Semantics FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen
open FreeSurfaceTriadTestClosure FreeSurfaceWeakPeriodic FreeSurfaceWeakPhysicalWork
open FreeSurfaceWeakIntrinsicTrace FreeSurfaceWeakSmoothEmbedding
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def transverse (m : Fin 6) : Fin 2 → ℝ := ![-(wave m 1:ℝ),(wave m 0:ℝ)]
def frequencySquared (m : Fin 6) : ℝ := (wave m 0:ℝ)^2+(wave m 1:ℝ)^2

theorem phase_dx (m : Fin 6) (x y : ℝ) :
    HasDerivAt (fun v => phase m v y) (wave m 0:ℝ) x := by
  simpa [phase] using ((hasDerivAt_id x).const_mul (wave m 0:ℝ)).add_const ((wave m 1:ℝ)*y)

theorem phase_dy (m : Fin 6) (x y : ℝ) :
    HasDerivAt (fun v => phase m x v) (wave m 1:ℝ) y := by
  simpa [phase,add_comm] using ((hasDerivAt_id y).const_mul (wave m 1:ℝ)).add_const ((wave m 0:ℝ)*x)

def sineLinear (m : Fin 6) (c : ℝ) : ScalarC1 where
  value p := c*p.2*Real.sin (phase m p.1.1 p.1.2)
  dx p := c*p.2*(wave m 0:ℝ)*Real.cos (phase m p.1.1 p.1.2)
  dy p := c*p.2*(wave m 1:ℝ)*Real.cos (phase m p.1.1 p.1.2)
  dr p := c*Real.sin (phase m p.1.1 p.1.2)
  continuous_value := by dsimp [phase]; fun_prop
  continuous_dx := by dsimp [phase]; fun_prop
  continuous_dy := by dsimp [phase]; fun_prop
  continuous_dr := by dsimp [phase]; fun_prop
  derivative_x x y r := by
    simpa only [Function.comp_def,mul_assoc,mul_left_comm,mul_comm] using
      (((Real.hasDerivAt_sin _).comp x (phase_dx m x y)).const_mul (c*r))
  derivative_y x y r := by
    simpa only [Function.comp_def,mul_assoc,mul_left_comm,mul_comm] using
      (((Real.hasDerivAt_sin _).comp y (phase_dy m x y)).const_mul (c*r))
  derivative_r x y r := by
    simpa using (((hasDerivAt_id r).const_mul c).mul_const (Real.sin (phase m x y)))

def cosineQuadratic (m : Fin 6) (c : ℝ) : ScalarC1 where
  value p := c*p.2^2*Real.cos (phase m p.1.1 p.1.2)
  dx p := -c*p.2^2*(wave m 0:ℝ)*Real.sin (phase m p.1.1 p.1.2)
  dy p := -c*p.2^2*(wave m 1:ℝ)*Real.sin (phase m p.1.1 p.1.2)
  dr p := 2*c*p.2*Real.cos (phase m p.1.1 p.1.2)
  continuous_value := by dsimp [phase]; fun_prop
  continuous_dx := by dsimp [phase]; fun_prop
  continuous_dy := by dsimp [phase]; fun_prop
  continuous_dr := by dsimp [phase]; fun_prop
  derivative_x x y r := by
    have h := (((Real.hasDerivAt_cos (phase m x y)).comp x (phase_dx m x y)).const_mul (c*r^2))
    convert h using 1 <;> first | rfl | ring
  derivative_y x y r := by
    have h := (((Real.hasDerivAt_cos (phase m x y)).comp y (phase_dy m x y)).const_mul (c*r^2))
    convert h using 1 <;> first | rfl | ring
  derivative_r x y r := by
    have h := ((((hasDerivAt_id r).pow 2).const_mul c).mul_const (Real.cos (phase m x y)))
    simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at h
    convert h using 1 <;> first | rfl | ring

def modeScalar (m : Fin 6) (a b : ℝ) (i : Fin 3) : ScalarC1 :=
  if h : i.val<2 then sineLinear m (a*transverse m ⟨i.val,h⟩-2*b*(wave m ⟨i.val,h⟩:ℝ))
  else cosineQuadratic m (frequencySquared m*b)

def sumScalar (f : Fin 6 → ScalarC1) : ScalarC1 where
  value p := ∑ m,(f m).value p
  dx p := ∑ m,(f m).dx p
  dy p := ∑ m,(f m).dy p
  dr p := ∑ m,(f m).dr p
  continuous_value := continuous_finsetSum _ (fun m _ => (f m).continuous_value)
  continuous_dx := continuous_finsetSum _ (fun m _ => (f m).continuous_dx)
  continuous_dy := continuous_finsetSum _ (fun m _ => (f m).continuous_dy)
  continuous_dr := continuous_finsetSum _ (fun m _ => (f m).continuous_dr)
  derivative_x x y r := by
    exact HasDerivAt.fun_sum (u:=Finset.univ) (fun m _ => (f m).derivative_x x y r)
  derivative_y x y r := by
    exact HasDerivAt.fun_sum (u:=Finset.univ) (fun m _ => (f m).derivative_y x y r)
  derivative_r x y r := by
    exact HasDerivAt.fun_sum (u:=Finset.univ) (fun m _ => (f m).derivative_r x y r)

def field (a b : Fin 6 → ℝ) : C1Field where
  component i := sumScalar (fun m => modeScalar m (a m) (b m) i)
  periodic_x i x y r := by
    change (∑ m,(modeScalar m (a m) (b m) i).value ((x+period,y),r))=
      ∑ m,(modeScalar m (a m) (b m) i).value ((x,y),r)
    apply Finset.sum_congr rfl
    intro m _
    simp only [modeScalar]
    split <;> simp only [sineLinear,cosineQuadratic,sine_period_x,cosine_period_x]
  periodic_y i x y r := by
    change (∑ m,(modeScalar m (a m) (b m) i).value ((x,y+period),r))=
      ∑ m,(modeScalar m (a m) (b m) i).value ((x,y),r)
    apply Finset.sum_congr rfl
    intro m _
    simp only [modeScalar]
    split <;> simp only [sineLinear,cosineQuadratic,sine_period_y,cosine_period_y]
  bottom_zero p i := by
    change (∑ m,(modeScalar m (a m) (b m) i).value (p,0))=0
    apply Finset.sum_eq_zero
    intro m _
    simp only [modeScalar]
    split <;> simp [sineLinear,cosineQuadratic]

theorem mode_divergence (m : Fin 6) (a b : ℝ) (p : Point) :
    (modeScalar m a b 0).dx p+(modeScalar m a b 1).dy p+(modeScalar m a b 2).dr p=0 := by
  simp [modeScalar,sineLinear,cosineQuadratic,transverse,frequencySquared]
  ring

theorem field_compatible (a b : Fin 6 → ℝ) : embedC1 (field a b)∈CompatibleWeakFields := by
  refine ⟨embedC1_intrinsic_zero_bottom _,?_⟩
  rw [weakJet_embedC1]
  apply c1Jet_solenoidal
  intro p
  rw [show (∑ i,(field a b).derivative i i p)=
    (field a b).derivative 0 0 p+(field a b).derivative 1 1 p+(field a b).derivative 2 2 p by
      rw [Fin.sum_univ_three]]
  change (∑ m,(modeScalar m (a m) (b m) 0).dx p)+
    (∑ m,(modeScalar m (a m) (b m) 1).dy p)+
    (∑ m,(modeScalar m (a m) (b m) 2).dr p)=0
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun m _ => mode_divergence m (a m) (b m) p)

theorem top_normal (a b : Fin 6 → ℝ) (p : ℝ×ℝ) :
    ((field a b).component 2).value (p,1)=
      ∑ m,frequencySquared m*b m*Real.cos (phase m p.1 p.2) := by
  simp [field,sumScalar,modeScalar,cosineQuadratic]

theorem intrinsic_top_normal (a b : Fin 6 → ℝ) :
    FreeSurfaceWeakSlabMoments.topTrace ((embedC1 (field a b)).value 2)
      ((embedC1 (field a b)).derivative 2 2) =ᵐ[horizontalMeasure]
      fun p => ∑ m,frequencySquared m*b m*Real.cos (phase m p.1 p.2) := by
  filter_upwards [c1_topTrace_ae (field a b) 2] with p hp
  rw [hp,top_normal]

end
end Navier.CompleteWorkWitness.TestFields
