import Navier.Semantics.FreeSurfaceTriadMoments

/-! Complete finite time/depth support of the actual tensor. Time is
`t=start+duration*s`, 0<=s<=1; the physical depth coordinate is r=z+1.
The absolute start is retained independently by the source input/result. -/
namespace Navier.Semantics.FreeSurfaceTriadPolynomial
open Set MeasureTheory FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen FreeSurfaceTriadMoments
open scoped BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
noncomputable section

abbrev Polynomial := Fin 3 → Fin 5 → ℝ

def evaluate (p : Polynomial) (s r : ℝ) : ℝ := ∑ t,∑ d,p t d*s^t.val*r^d.val

def affine (a b : Coeff) (duration s : ℝ) : Coeff := fun i => a i+duration*s*b i

def affineCoefficient (a b : Coeff) (duration : ℝ) (t : Fin 3) : Coeff :=
  if t=0 then a else if t=1 then fun i => duration*b i else 0

def nonlinearCoefficient (a b : Coeff) (duration : ℝ) (t : Fin 3) (m : Fin 6) (i : Fin 3) : ℝ :=
  if t=0 then nonlinear a m i else if t=1 then
    nonlinear (fun k => a k+duration*b k) m i-nonlinear a m i-
      nonlinear (fun k => duration*b k) m i
  else nonlinear (fun k => duration*b k) m i

theorem affine_amplitude (a b : Coeff) (duration s : ℝ) (m : Fin 6) (i : Fin 3) :
    amplitude (affine a b duration s) m i=
      ∑ t,amplitude (affineCoefficient a b duration t) m i*s^t.val := by
  fin_cases m <;> fin_cases i <;>
    simp [affine,affineCoefficient,amplitude,Fin.sum_univ_succ] <;> ring

theorem affine_nonlinear (a b : Coeff) (duration s : ℝ) (m : Fin 6) (i : Fin 3) :
    nonlinear (affine a b duration s) m i=
      ∑ t,nonlinearCoefficient a b duration t m i*s^t.val := by
  fin_cases m <;> fin_cases i <;>
    simp [affine,nonlinearCoefficient,nonlinear,Fin.sum_univ_succ] <;> ring

def cosinePolynomial (a b : Coeff) (duration : ℝ) (i j : Fin 3) (m : Fin 6) : Polynomial :=
  fun t d => if i=2 ∧ j=2 then
    let n := (wave m 0:ℝ)*nonlinearCoefficient a b duration t m 0+
      (wave m 1:ℝ)*nonlinearCoefficient a b duration t m 1
    if d=0 then n/8 else if d=1 then -n/6 else if d=4 then n/24 else 0
  else if i=2 ∨ j=2 then 0 else
    if d=1 then horizontalWave m j*amplitude (affineCoefficient a b duration t) m i+
      horizontalWave m i*amplitude (affineCoefficient a b duration t) m j else 0

def sinePolynomial (a b : Coeff) (duration : ℝ) (i j : Fin 3) (m : Fin 6) : Polynomial :=
  fun t d => if i=2 ∧ j=2 then 0 else if i=2 ∨ j=2 then
    let k := if j=2 then i else j
    let n := nonlinearCoefficient a b duration t m k
    if d=0 then amplitude (affineCoefficient a b duration t) m k+
      (if t=0 then amplitude b m k/2 else 0)+n/6
    else if d=2 ∧ t=0 then -amplitude b m k/2 else if d=3 then -n/6 else 0
  else 0

theorem cosinePolynomial_evaluate (a b : Coeff) (duration s r : ℝ) (i j : Fin 3) (m : Fin 6) :
    evaluate (cosinePolynomial a b duration i j m) s r=
      tensorCos (affine a b duration s) b r i j m := by
  fin_cases i <;> fin_cases j <;>
    simp only [evaluate,cosinePolynomial,tensorCos,Fin.sum_univ_succ]
  all_goals simp [primitiveThree,affine_amplitude,affine_nonlinear,Fin.sum_univ_succ]
  all_goals ring

theorem sinePolynomial_evaluate (a b : Coeff) (duration s r : ℝ) (i j : Fin 3) (m : Fin 6) :
    evaluate (sinePolynomial a b duration i j m) s r=
      tensorSin (affine a b duration s) b r i j m := by
  fin_cases i <;> fin_cases j <;>
    simp only [evaluate,sinePolynomial,tensorSin,Fin.sum_univ_succ]
  all_goals simp [primitiveOne,primitiveTwo,affine_amplitude,affine_nonlinear,Fin.sum_univ_succ]
  all_goals ring

/-- Exact integral of the squared time/depth polynomial. Every ordered pair
of the3x5 coefficients is included. No tolerance-based zeroing is permitted. -/
def squareMoment (p : Polynomial) : ℝ :=
  ∑ t,∑ d,∑ u,∑ e,p t d*p u e/((t.val+u.val+1:ℕ)*(d.val+e.val+1:ℕ):ℝ)

theorem unit_power_integral (n : ℕ) : (∫ x in Icc (0:ℝ) 1,x^n)=1/(n+1:ℝ) := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_pow]
  simp

def unitIntegral (f : ℝ×ℝ → ℝ) : ℝ := ∫ s in Icc (0:ℝ) 1,∫ r in Icc (0:ℝ) 1,f (s,r)

theorem inner_integral_continuous {f : ℝ×ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun s => ∫ r in Icc (0:ℝ) 1,f (s,r)) := by
  have same : (fun s => ∫ r in Icc (0:ℝ) 1,f (s,r))=
      fun s => ∫ r in (0:ℝ)..1,f (s,r) := by
    funext s
    rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  rw [same]
  have hf' : Continuous (Function.uncurry (fun s r => f (s,r))) := by
    change Continuous (fun p : ℝ×ℝ => f (p.1,p.2))
    exact hf.comp (continuous_fst.prodMk continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf' 0 1

theorem unitIntegral_sum {ι : Type} [Fintype ι] (f : ι → ℝ×ℝ → ℝ)
    (hf : ∀ i,Continuous (f i)) : unitIntegral (fun p => ∑ i,f i p)=∑ i,unitIntegral (f i) := by
  classical
  unfold unitIntegral
  have slices (s : ℝ) : (∫ r in Icc (0:ℝ) 1,∑ i,f i (s,r))=
      ∑ i,∫ r in Icc (0:ℝ) 1,f i (s,r) :=
    integral_finsetSum _ (fun i _ => ((hf i).comp (by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc)
  simp_rw [slices]
  exact integral_finsetSum _ (fun i _ =>
    (inner_integral_continuous (hf i)).continuousOn.integrableOn_compact isCompact_Icc)

theorem unitIntegral_const_mul (c : ℝ) (f : ℝ×ℝ → ℝ) :
    unitIntegral (fun p => c*f p)=c*unitIntegral f := by
  simp only [unitIntegral,integral_const_mul]

theorem unitIntegral_monomial (t d : ℕ) :
    unitIntegral (fun p => p.1^t*p.2^d)=1/((t+1:ℝ)*(d+1:ℝ)) := by
  simp only [unitIntegral,integral_const_mul,unit_power_integral,integral_mul_const]
  simp only [one_div,mul_inv_rev]
  rw [mul_comm]

theorem unitIntegral_pair (a b : ℝ) (t d u e : ℕ) :
    unitIntegral (fun p => (a*p.1^t*p.2^d)*(b*p.1^u*p.2^e))=
      a*b/((t+u+1:ℕ)*(d+e+1:ℕ):ℝ) := by
  have same : (fun p : ℝ×ℝ => (a*p.1^t*p.2^d)*(b*p.1^u*p.2^e))=
      fun p => (a*b)*(p.1^(t+u)*p.2^(d+e)) := by
    funext p
    rw [pow_add,pow_add]
    ring
  rw [same,unitIntegral_const_mul,unitIntegral_monomial]
  push_cast
  ring

theorem unitIntegral_evaluate_square (p : Polynomial) :
    unitIntegral (fun z => (evaluate p z.1 z.2)^2)=squareMoment p := by
  let basis : (Fin 3 × Fin 5) → ℝ×ℝ → ℝ := fun td z => p td.1 td.2*z.1^td.1.val*z.2^td.2.val
  have basis_cont (td : Fin 3 × Fin 5) : Continuous (basis td) := by dsimp [basis]; fun_prop
  have expand : (fun z : ℝ×ℝ => (evaluate p z.1 z.2)^2)=
      fun z => ∑ td,∑ ue,basis td z*basis ue z := by
    funext z
    have base : evaluate p z.1 z.2=∑ td,basis td z := by
      rw [Fintype.sum_prod_type]
      rfl
    rw [base,pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [expand,unitIntegral_sum (fun td z => ∑ ue,basis td z*basis ue z) (fun td =>
    continuous_finsetSum _ (fun ue _ => (basis_cont td).mul (basis_cont ue)))]
  have row (td : Fin 3 × Fin 5) := unitIntegral_sum
    (fun ue z => basis td z*basis ue z) (fun ue => (basis_cont td).mul (basis_cont ue))
  simp_rw [row]
  simp only [basis,unitIntegral_pair]
  simp only [Fintype.sum_prod_type,squareMoment]

theorem evaluate_continuous (p : Polynomial) : Continuous (fun z : ℝ×ℝ => evaluate p z.1 z.2) := by
  unfold evaluate
  fun_prop

theorem unitIntegral_add (f g : ℝ×ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    unitIntegral (fun z => f z+g z)=unitIntegral f+unitIntegral g := by
  unfold unitIntegral
  have slices (s : ℝ) : (∫ r in Icc (0:ℝ) 1,f (s,r)+g (s,r))=
      (∫ r in Icc (0:ℝ) 1,f (s,r))+∫ r in Icc (0:ℝ) 1,g (s,r) :=
    integral_add ((hf.comp (by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc)
      ((hg.comp (by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc)
  simp_rw [slices]
  exact integral_add ((inner_integral_continuous hf).continuousOn.integrableOn_compact isCompact_Icc)
    ((inner_integral_continuous hg).continuousOn.integrableOn_compact isCompact_Icc)

def polynomialSquares (a b : Coeff) (duration : ℝ) (i j : Fin 3) (m : Fin 6) (z : ℝ×ℝ) : ℝ :=
  evaluate (cosinePolynomial a b duration i j m) z.1 z.2^2+
    evaluate (sinePolynomial a b duration i j m) z.1 z.2^2

theorem polynomialSquares_continuous (a b : Coeff) (duration : ℝ) (i j : Fin 3) (m : Fin 6) :
    Continuous (polynomialSquares a b duration i j m) :=
  ((evaluate_continuous _).pow 2).add ((evaluate_continuous _).pow 2)

theorem polynomialSquares_integral (a b : Coeff) (duration : ℝ) (i j : Fin 3) :
    unitIntegral (fun z => ∑ m,polynomialSquares a b duration i j m z)=
      ∑ m,(squareMoment (cosinePolynomial a b duration i j m)+
        squareMoment (sinePolynomial a b duration i j m)) := by
  rw [unitIntegral_sum _ (polynomialSquares_continuous a b duration i j)]
  apply Finset.sum_congr rfl
  intro m _
  unfold polynomialSquares
  rw [unitIntegral_add _ _ ((evaluate_continuous _).pow 2) ((evaluate_continuous _).pow 2)]
  rw [unitIntegral_evaluate_square,unitIntegral_evaluate_square]

/-- Exact integrated squared work majorant, in J/m², for the entire affine
physical time cell. All generated modes and all multiplication powers remain. -/
def cellBudget (a b : Coeff) (duration : ℝ) : ℝ := duration/4*
  ∑ i,∑ j,∑ m,(squareMoment (cosinePolynomial a b duration i j m)+
    squareMoment (sinePolynomial a b duration i j m))

theorem cellBudget_eq_integrated_majorant (a b : Coeff) (duration : ℝ) :
    duration*(∫ s in Icc (0:ℝ) 1,squaredWorkMajorant (affine a b duration s) b)=
      cellBudget a b duration := by
  let F : Fin 3 → Fin 3 → ℝ → ℝ := fun i j s =>
    ∫ r in Icc (0:ℝ) 1,∑ m,polynomialSquares a b duration i j m (s,r)
  have hF (i j : Fin 3) : Continuous (F i j) := inner_integral_continuous
    (continuous_finsetSum _ (fun m _ => polynomialSquares_continuous a b duration i j m))
  have outer_i : (∫ s in Icc (0:ℝ) 1,∑ i,∑ j,F i j s)=
      ∑ i,∫ s in Icc (0:ℝ) 1,∑ j,F i j s :=
    integral_finsetSum _ (fun i _ => (continuous_finsetSum _ (fun j _ => hF i j)).continuousOn.integrableOn_compact isCompact_Icc)
  have outer_j (i : Fin 3) : (∫ s in Icc (0:ℝ) 1,∑ j,F i j s)=
      ∑ j,∫ s in Icc (0:ℝ) 1,F i j s :=
    integral_finsetSum _ (fun j _ => (hF i j).continuousOn.integrableOn_compact isCompact_Icc)
  simp_rw [squaredWorkMajorant_eq_horizontal_modes,←cosinePolynomial_evaluate,←sinePolynomial_evaluate]
  rw [integral_const_mul]
  change duration*((1/4)*(∫ s in Icc (0:ℝ) 1,∑ i,∑ j,F i j s))=_
  rw [outer_i]
  simp_rw [outer_j]
  have entries (i j : Fin 3) : (∫ s in Icc (0:ℝ) 1,F i j s)=
      ∑ m,(squareMoment (cosinePolynomial a b duration i j m)+
        squareMoment (sinePolynomial a b duration i j m)) := polynomialSquares_integral a b duration i j
  simp_rw [entries]
  unfold cellBudget
  ring

end
end Navier.Semantics.FreeSurfaceTriadPolynomial
