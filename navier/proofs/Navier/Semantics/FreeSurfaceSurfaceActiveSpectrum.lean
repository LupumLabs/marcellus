import Navier.Semantics.FreeSurfaceSurfaceActiveMoments

/-! Exact pair-product support of the three primary waves. The doubled third
wave is retained in the product algebra until its actual convection coefficient
is shown to vanish. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum
open FreeSurfaceSurfaceActiveAlgebra
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def wave (m : Fin 9) : Fin 2 → ℤ :=
  match m.val with
  | 0 => ![1,0]
  | 1 => ![0,2]
  | 2 => ![1,2]
  | 3 => ![1,-2]
  | 4 => ![2,2]
  | 5 => ![1,4]
  | 6 => ![2,0]
  | 7 => ![0,4]
  | _ => ![2,4]
def phase (m : Fin 9) (x y : ℝ) : ℝ := (wave m 0:ℝ)*x+(wave m 1:ℝ)*y
def primary (p : Fin 3) (x y : ℝ) : ℝ := ![x,2*y,x+2*y] p
def plus (p q : Fin 3) : Fin 9 := ![![6,2,4],![2,7,5],![4,5,8]] p q
def minus (p q : Fin 3) : Fin 9 := ![![0,3,1],![3,0,0],![1,0,0]] p q
def minusSign (p q : Fin 3) : ℝ := ![![0,1,-1],![-1,0,-1],![1,1,0]] p q

theorem phase_plus (p q : Fin 3) (x y : ℝ) :
    phase (plus p q) x y=primary p x y+primary q x y := by
  fin_cases p <;> fin_cases q <;> norm_num [phase,wave,plus,primary] <;> ring

theorem phase_minus (p q : Fin 3) (x y : ℝ) :
    primary p x y-primary q x y=minusSign p q*phase (minus p q) x y := by
  fin_cases p <;> fin_cases q <;> norm_num [phase,wave,minus,minusSign,primary] <;> ring

theorem sin_minus (p q : Fin 3) (x y : ℝ) :
    Real.sin (primary p x y-primary q x y)=
      if p=q then 0 else minusSign p q*Real.sin (phase (minus p q) x y) := by
  rw [phase_minus]
  fin_cases p <;> fin_cases q <;> norm_num [minusSign,Real.sin_neg]

theorem cos_minus (p q : Fin 3) (x y : ℝ) :
    Real.cos (primary p x y-primary q x y)=
      if p=q then 1 else Real.cos (phase (minus p q) x y) := by
  rw [phase_minus]
  fin_cases p <;> fin_cases q <;> norm_num [minusSign,Real.cos_neg]

def sineCosine (p q : Fin 3) (m : Fin 9) : ℝ :=
  (if m.val=(plus p q).val then 1/2 else 0)+
    if p.val=q.val then 0 else if m.val=(minus p q).val then minusSign p q/2 else 0
def sineSine (p q : Fin 3) (m : Fin 9) : ℝ :=
  (if m.val=(plus p q).val then -1/2 else 0)+
    if p.val=q.val then 0 else if m.val=(minus p q).val then 1/2 else 0
def cosineCosine (p q : Fin 3) (m : Fin 9) : ℝ :=
  (if m.val=(plus p q).val then 1/2 else 0)+
    if p.val=q.val then 0 else if m.val=(minus p q).val then 1/2 else 0
def productMean (p q : Fin 3) : ℝ := if p=q then 1/2 else 0

theorem sineCosine_delta (p q : Fin 3) (m : Fin 9) : sineCosine p q m=
    (if m=plus p q then 1/2 else 0)+(if p=q then 0 else if m=minus p q then minusSign p q/2 else 0) := by
  simp only [sineCosine,←Fin.ext_iff]
theorem sineSine_delta (p q : Fin 3) (m : Fin 9) : sineSine p q m=
    (if m=plus p q then -1/2 else 0)+(if p=q then 0 else if m=minus p q then 1/2 else 0) := by
  simp only [sineSine,←Fin.ext_iff]
theorem cosineCosine_delta (p q : Fin 3) (m : Fin 9) : cosineCosine p q m=
    (if m=plus p q then 1/2 else 0)+(if p=q then 0 else if m=minus p q then 1/2 else 0) := by
  simp only [cosineCosine,←Fin.ext_iff]

theorem sin_cos (p q : Fin 3) (x y : ℝ) :
    Real.sin (primary p x y)*Real.cos (primary q x y)=
      ∑ m,sineCosine p q m*Real.sin (phase m x y) := by
  have elementary (u v : ℝ) : Real.sin u*Real.cos v=
      (Real.sin (u+v)+Real.sin (u-v))/2 := by
    rw [Real.sin_add,Real.sin_sub]
    ring
  rw [elementary,←phase_plus,sin_minus]
  by_cases h : p=q
  · simp [sineCosine_delta,h]
    ring
  · simp [sineCosine_delta,h,add_mul,ite_mul,Finset.sum_add_distrib]
    ring

theorem sin_sin (p q : Fin 3) (x y : ℝ) :
    Real.sin (primary p x y)*Real.sin (primary q x y)=
      productMean p q+∑ m,sineSine p q m*Real.cos (phase m x y) := by
  have elementary (u v : ℝ) : Real.sin u*Real.sin v=
      (Real.cos (u-v)-Real.cos (u+v))/2 := by
    rw [Real.cos_sub,Real.cos_add]
    ring
  rw [elementary,←phase_plus,cos_minus]
  by_cases h : p=q
  · simp [sineSine_delta,productMean,h]
    ring
  · simp [sineSine_delta,productMean,h,add_mul,ite_mul,Finset.sum_add_distrib]
    ring

theorem cos_cos (p q : Fin 3) (x y : ℝ) :
    Real.cos (primary p x y)*Real.cos (primary q x y)=
      productMean p q+∑ m,cosineCosine p q m*Real.cos (phase m x y) := by
  have elementary (u v : ℝ) : Real.cos u*Real.cos v=
      (Real.cos (u-v)+Real.cos (u+v))/2 := by
    rw [Real.cos_sub,Real.cos_add]
    ring
  rw [elementary,←phase_plus,cos_minus]
  by_cases h : p=q
  · simp [cosineCosine_delta,productMean,h]
    ring
  · simp [cosineCosine_delta,productMean,h,add_mul,ite_mul,Finset.sum_add_distrib]
    ring

end
end Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum
