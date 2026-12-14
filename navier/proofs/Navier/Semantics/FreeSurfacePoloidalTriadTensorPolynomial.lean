import Navier.Semantics.FreeSurfacePoloidalTriadUpperFixture

/-! Finite normalized-time/depth arithmetic for the complete physical tensor.
The 21 coefficients and all 441 ordered square products remain explicit. -/
namespace Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial
open Set MeasureTheory FreeSurfacePoloidalTriadStress
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

abbrev Affine := Fin 2 → ℝ
abbrev Quadratic := Fin 3 → ℝ
abbrev Polynomial := Fin 3 → Fin 7 → ℝ
abbrev AccelerationProfile := Fin 3 → Fin 5 → ℝ
abbrev Index := Fin 3 × Fin 7

def timeEvaluate (q : Quadratic) (t : ℝ) : ℝ := ∑ k,q k*t^k.val
def constant (x : ℝ) : Quadratic := ![x,0,0]
def linear (a : Affine) : Quadratic := ![a 0,a 1,0]
def product (a b : Affine) : Quadratic := ![a 0*b 0,a 0*b 1+a 1*b 0,a 1*b 1]
def affineEvaluate (a : Affine) (t : ℝ) : ℝ := a 0+t*a 1
def evaluate {n : ℕ} (p : Fin 3 → Fin n → ℝ) (t r : ℝ) : ℝ :=
  ∑ k,∑ j,p k j*t^k.val*r^j.val
def atTime {n : ℕ} (p : Fin 3 → Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun j => ∑ k,p k j*t^k.val
def monomial (q : Quadratic) (n : Fin 7) : Polynomial :=
  fun k j => if j=n then q k else 0
def primitive (p : AccelerationProfile) : Polynomial := fun k => primitiveCoefficients (p k)
def doublePrimitive (p : AccelerationProfile) : Polynomial := fun k => doublePrimitiveCoefficients (p k)

@[simp] theorem timeEvaluate_constant (x t : ℝ) : timeEvaluate (constant x) t=x := by
  simp [timeEvaluate,constant,Fin.sum_univ_succ]
@[simp] theorem timeEvaluate_linear (a : Affine) (t : ℝ) : timeEvaluate (linear a) t=affineEvaluate a t := by
  simp [timeEvaluate,linear,affineEvaluate,Fin.sum_univ_succ,mul_comm]
@[simp] theorem timeEvaluate_product (a b : Affine) (t : ℝ) :
    timeEvaluate (product a b) t=affineEvaluate a t*affineEvaluate b t := by
  simp [timeEvaluate,product,affineEvaluate,Fin.sum_univ_succ]
  ring
@[simp] theorem timeEvaluate_add (a b : Quadratic) (t : ℝ) :
    timeEvaluate (a+b) t=timeEvaluate a t+timeEvaluate b t := by
  simp [timeEvaluate,add_mul,Finset.sum_add_distrib]
@[simp] theorem timeEvaluate_smul (s : ℝ) (a : Quadratic) (t : ℝ) :
    timeEvaluate (s • a) t=s*timeEvaluate a t := by
  simp [timeEvaluate,Finset.mul_sum,mul_assoc]
@[simp] theorem timeEvaluate_zero (t : ℝ) : timeEvaluate 0 t=0 := by
  simp [timeEvaluate]
@[simp] theorem timeEvaluate_neg (a : Quadratic) (t : ℝ) :
    timeEvaluate (-a) t= -timeEvaluate a t := by
  simp [timeEvaluate,Finset.sum_neg_distrib]
@[simp] theorem evaluate_add {n : ℕ} (a b : Fin 3 → Fin n → ℝ) (t r : ℝ) :
    evaluate (a+b) t r=evaluate a t r+evaluate b t r := by
  simp [evaluate,add_mul,Finset.sum_add_distrib]
@[simp] theorem evaluate_smul {n : ℕ} (s : ℝ) (a : Fin 3 → Fin n → ℝ) (t r : ℝ) :
    evaluate (s • a) t r=s*evaluate a t r := by
  simp [evaluate,Finset.mul_sum,mul_assoc]
@[simp] theorem evaluate_zero {n : ℕ} (t r : ℝ) : evaluate (0 : Fin 3 → Fin n → ℝ) t r=0 := by
  simp [evaluate]
@[simp] theorem evaluate_monomial (q : Quadratic) (n : Fin 7) (t r : ℝ) :
    evaluate (monomial q n) t r=timeEvaluate q t*r^n.val := by
  simp [evaluate,monomial,timeEvaluate,Finset.sum_mul]

theorem evaluate_atTime {n : ℕ} (p : Fin 3 → Fin n → ℝ) (t r : ℝ) :
    evaluate p t r=∑ j,atTime p t j*r^j.val := by
  simp only [evaluate,atTime,Finset.sum_mul]
  exact Finset.sum_comm

theorem evaluate_primitive (p : AccelerationProfile) (t r : ℝ) :
    evaluate (primitive p) t r=FreeSurfacePoloidalTriadStress.primitive (atTime p t) r := by
  simp [evaluate,primitive,primitiveCoefficients,atTime,
    FreeSurfacePoloidalTriadStress.primitive,first,Fin.sum_univ_succ]
  ring

theorem evaluate_doublePrimitive (p : AccelerationProfile) (t r : ℝ) :
    evaluate (doublePrimitive p) t r=FreeSurfacePoloidalTriadStress.doublePrimitive (atTime p t) r := by
  simp [evaluate,doublePrimitive,doublePrimitiveCoefficients,atTime,
    FreeSurfacePoloidalTriadStress.doublePrimitive,second,Fin.sum_univ_succ]
  ring

theorem evaluate_continuous {n : ℕ} (p : Fin 3 → Fin n → ℝ) :
    Continuous (fun z : ℝ×ℝ => evaluate p z.1 z.2) := by
  unfold evaluate
  fun_prop

def flatIndex : Fin 21 ≃ Index := (@finProdFinEquiv 3 7).symm
def flatten (p : Polynomial) (k : Fin 21) : ℝ := p (flatIndex k).1 (flatIndex k).2

theorem flatIndex_coordinates (k : Fin 21) :
    (flatIndex k).1.val=k.val/7 ∧ (flatIndex k).2.val=k.val%7 := by
  exact ⟨rfl,rfl⟩

theorem coefficient_count : Fintype.card Index=21 := by decide
theorem ordered_square_product_count : Fintype.card (Index×Index)=441 := by decide

def squareMoment (p : Polynomial) : ℝ :=
  ∑ u : Index,∑ v : Index,
    p u.1 u.2*p v.1 v.2/((u.1.val+v.1.val+1:ℝ)*(u.2.val+v.2.val+1:ℝ))

theorem square_expansion (p : Polynomial) (t r : ℝ) :
    evaluate p t r^2=∑ u : Index,∑ v : Index,
      p u.1 u.2*p v.1 v.2*t^(u.1.val+v.1.val)*r^(u.2.val+v.2.val) := by
  have flat : evaluate p t r=∑ u : Index,p u.1 u.2*t^u.1.val*r^u.2.val := by
    simp [evaluate,Fintype.sum_prod_type]
  rw [flat,pow_two,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  simp only [pow_add]
  ring

theorem depth_square_integral (p : Polynomial) (t : ℝ) :
    (∫ r in Icc (0:ℝ) 1,evaluate p t r^2)=
      ∑ u : Index,∑ v : Index,
        p u.1 u.2*p v.1 v.2*t^(u.1.val+v.1.val)/(u.2.val+v.2.val+1:ℝ) := by
  simp_rw [square_expansion]
  rw [integral_finsetSum _ (by
    intro u _
    exact (show Continuous (fun r : ℝ => ∑ v : Index,
      p u.1 u.2*p v.1 v.2*t^(u.1.val+v.1.val)*r^(u.2.val+v.2.val)) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc)]
  apply Finset.sum_congr rfl
  intro u _
  rw [integral_finsetSum _ (by intro v _; exact (show Continuous (fun r : ℝ =>
    p u.1 u.2*p v.1 v.2*t^(u.1.val+v.1.val)*r^(u.2.val+v.2.val)) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc)]
  apply Finset.sum_congr rfl
  intro v _
  rw [integral_const_mul,FreeSurfaceTriadPolynomial.unit_power_integral]
  push_cast
  ring

theorem spacetime_square_integral (p : Polynomial) :
    (∫ t in Icc (0:ℝ) 1,∫ r in Icc (0:ℝ) 1,evaluate p t r^2)=squareMoment p := by
  simp_rw [depth_square_integral]
  rw [integral_finsetSum _ (by
    intro u _
    exact (show Continuous (fun t : ℝ => ∑ v : Index,
      p u.1 u.2*p v.1 v.2*t^(u.1.val+v.1.val)/(u.2.val+v.2.val+1:ℝ)) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc)]
  unfold squareMoment
  apply Finset.sum_congr rfl
  intro u _
  rw [integral_finsetSum _ (by intro v _; exact (show Continuous (fun t : ℝ =>
    p u.1 u.2*p v.1 v.2*t^(u.1.val+v.1.val)/(u.2.val+v.2.val+1:ℝ)) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc)]
  apply Finset.sum_congr rfl
  intro v _
  rw [integral_div,integral_const_mul,FreeSurfaceTriadPolynomial.unit_power_integral]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def momentLCM : ℕ := 21621600
def momentDivisor (u v : Index) : ℕ := (u.1.val+v.1.val+1)*(u.2.val+v.2.val+1)
def momentWeight (u v : Index) : ℕ := momentLCM/momentDivisor u v

theorem momentDivisor_dvd (u v : Index) : momentDivisor u v∣momentLCM := by
  have time : u.1.val+v.1.val+1∣60 := by
    have lower : 1≤u.1.val+v.1.val+1 := by omega
    have upper : u.1.val+v.1.val+1≤5 := by omega
    interval_cases value : u.1.val+v.1.val+1 <;> norm_num
  have depth : u.2.val+v.2.val+1∣360360 := by
    have lower : 1≤u.2.val+v.2.val+1 := by omega
    have upper : u.2.val+v.2.val+1≤13 := by omega
    interval_cases value : u.2.val+v.2.val+1 <;> norm_num
  exact Nat.mul_dvd_mul time depth

theorem momentWeight_exact (u v : Index) :
    (momentWeight u v:ℝ)=(momentLCM:ℝ)/((u.1.val+v.1.val+1:ℝ)*(u.2.val+v.2.val+1:ℝ)) := by
  have product : momentWeight u v*momentDivisor u v=momentLCM := Nat.div_mul_cancel (momentDivisor_dvd u v)
  have positive : (0:ℝ)<(u.1.val+v.1.val+1:ℝ)*(u.2.val+v.2.val+1:ℝ) := by positivity
  apply (eq_div_iff (ne_of_gt positive)).mpr
  exact_mod_cast product

def scaledSquareMoment (p : Polynomial) : ℝ :=
  ∑ u : Index,∑ v : Index,p u.1 u.2*p v.1 v.2*(momentWeight u v:ℝ)

theorem scaledSquareMoment_eq (p : Polynomial) :
    scaledSquareMoment p=(momentLCM:ℝ)*squareMoment p := by
  simp only [scaledSquareMoment,squareMoment,momentWeight_exact,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

end
end Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial
