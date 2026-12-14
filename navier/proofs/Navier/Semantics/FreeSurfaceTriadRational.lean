import Navier.Semantics.FreeSurfaceTriadPolynomial

/-! A computable rational presentation of the same complete tensor moment.
The coercion theorems bind every coefficient to the actual real polynomial;
finite rational evaluation is preparation-free kernel arithmetic. -/
namespace Navier.Semantics.FreeSurfaceTriadRational

open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

abbrev Coeff := Fin 3 → ℚ
abbrev Polynomial := Fin 3 → Fin 5 → ℚ

def sumFin : {n : ℕ} → (Fin n → ℚ) → ℚ
  | 0,_ => 0
  | _+1,f => f 0+sumFin (fun i => f i.succ)

theorem sumFin_eq_sum {n : ℕ} (f : Fin n → ℚ) : sumFin f=∑ i,f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin,Fin.sum_univ_succ,ih]

def castCoeff (a : Coeff) : FreeSurfaceTriadAlgebra.Coeff := fun i => a i

def rate (a : Coeff) : Coeff :=
  ![-4*a 0-3*a 1*a 2/4,-7*a 1+3*a 0*a 2/4,-8*a 2-9*a 0*a 1/20]

def amplitude (a : Coeff) (m : Fin 6) : Fin 3 → ℚ :=
  ![![0,a 0,0],![-2*a 1,0,0],![-2*a 2,a 2,0],![0,0,0],![0,0,0],![0,0,0]] m

def nonlinear (a : Coeff) (m : Fin 6) : Fin 3 → ℚ :=
  ![![-8*a 1*a 2,2*a 1*a 2,0],![4*a 0*a 2,-4*a 0*a 2,0],
    ![-4*a 0*a 1,-2*a 0*a 1,0],![-4*a 0*a 1,2*a 0*a 1,0],
    ![-4*a 0*a 2,0,0],![0,-2*a 1*a 2,0]] m

def horizontalWave (m : Fin 6) (j : Fin 3) : ℚ :=
  if j=0 then (FreeSurfaceTriadAlgebra.wave m 0:ℚ) else (FreeSurfaceTriadAlgebra.wave m 1:ℚ)

def affineCoefficient (a b : Coeff) (duration : ℚ) (t : Fin 3) : Coeff :=
  if t=0 then a else if t=1 then fun i => duration*b i else 0

def nonlinearCoefficient (a b : Coeff) (duration : ℚ) (t : Fin 3) (m : Fin 6) (i : Fin 3) : ℚ :=
  if t=0 then nonlinear a m i else if t=1 then
    nonlinear (fun k => a k+duration*b k) m i-nonlinear a m i-
      nonlinear (fun k => duration*b k) m i
  else nonlinear (fun k => duration*b k) m i

def cosinePolynomial (a b : Coeff) (duration : ℚ) (i j : Fin 3) (m : Fin 6) : Polynomial :=
  fun t d => if i=2 ∧ j=2 then
    let n := (FreeSurfaceTriadAlgebra.wave m 0:ℚ)*nonlinearCoefficient a b duration t m 0+
      (FreeSurfaceTriadAlgebra.wave m 1:ℚ)*nonlinearCoefficient a b duration t m 1
    if d=0 then n/8 else if d=1 then -n/6 else if d=4 then n/24 else 0
  else if i=2 ∨ j=2 then 0 else
    if d=1 then horizontalWave m j*amplitude (affineCoefficient a b duration t) m i+
      horizontalWave m i*amplitude (affineCoefficient a b duration t) m j else 0

def sinePolynomial (a b : Coeff) (duration : ℚ) (i j : Fin 3) (m : Fin 6) : Polynomial :=
  fun t d => if i=2 ∧ j=2 then 0 else if i=2 ∨ j=2 then
    let k := if j=2 then i else j
    let n := nonlinearCoefficient a b duration t m k
    if d=0 then amplitude (affineCoefficient a b duration t) m k+
      (if t=0 then amplitude b m k/2 else 0)+n/6
    else if d=2 ∧ t=0 then -amplitude b m k/2 else if d=3 then -n/6 else 0
  else 0

def squareMoment (p : Polynomial) : ℚ :=
  sumFin (fun t => sumFin (fun d => sumFin (fun u => sumFin (fun e =>
    p t d*p u e/((t.val+u.val+1:ℕ)*(d.val+e.val+1:ℕ):ℚ)))))

def cellBudget (a b : Coeff) (duration : ℚ) : ℚ :=
  duration/4*sumFin (fun i => sumFin (fun j => sumFin (fun m =>
    (squareMoment (cosinePolynomial a b duration i j m)+
      squareMoment (sinePolynomial a b duration i j m)))))

theorem rate_cast (a : Coeff) :
    castCoeff (rate a)=FreeSurfaceTriadAlgebra.rate (castCoeff a) := by
  funext i
  fin_cases i <;> simp [castCoeff,rate,FreeSurfaceTriadAlgebra.rate]

theorem amplitude_cast (a : Coeff) (m : Fin 6) (i : Fin 3) :
    (amplitude a m i:ℝ)=FreeSurfaceTriadAlgebra.amplitude (castCoeff a) m i := by
  fin_cases m <;> fin_cases i <;>
    simp [amplitude,FreeSurfaceTriadAlgebra.amplitude,castCoeff]

theorem nonlinear_cast (a : Coeff) (m : Fin 6) (i : Fin 3) :
    (nonlinear a m i:ℝ)=FreeSurfaceTriadAlgebra.nonlinear (castCoeff a) m i := by
  fin_cases m <;> fin_cases i <;>
    simp [nonlinear,FreeSurfaceTriadAlgebra.nonlinear,castCoeff]

theorem horizontalWave_cast (m : Fin 6) (j : Fin 3) :
    (horizontalWave m j:ℝ)=FreeSurfaceTriadAlgebra.horizontalWave m j := by
  by_cases h : j=0 <;> simp [horizontalWave,FreeSurfaceTriadAlgebra.horizontalWave,h]

theorem affineCoefficient_cast (a b : Coeff) (duration : ℚ) (t : Fin 3) :
    castCoeff (affineCoefficient a b duration t)=
      FreeSurfaceTriadPolynomial.affineCoefficient (castCoeff a) (castCoeff b) duration t := by
  funext i
  fin_cases t <;> simp [affineCoefficient,FreeSurfaceTriadPolynomial.affineCoefficient,castCoeff]

theorem nonlinearCoefficient_cast (a b : Coeff) (duration : ℚ) (t : Fin 3) (m : Fin 6) (i : Fin 3) :
    (nonlinearCoefficient a b duration t m i:ℝ)=
      FreeSurfaceTriadPolynomial.nonlinearCoefficient (castCoeff a) (castCoeff b) duration t m i := by
  have sum_cast : castCoeff (fun k => a k+duration*b k)=
      (fun k => (a k:ℝ)+(duration:ℝ)*(b k:ℝ)) := by
    funext k
    simp [castCoeff]
  have product_cast : castCoeff (fun k => duration*b k)=
      (fun k => (duration:ℝ)*(b k:ℝ)) := by
    funext k
    simp [castCoeff]
  fin_cases t <;>
    simp [nonlinearCoefficient,FreeSurfaceTriadPolynomial.nonlinearCoefficient,
      nonlinear_cast,sum_cast,product_cast]
  all_goals rfl

theorem cosinePolynomial_cast (a b : Coeff) (duration : ℚ) (i j : Fin 3) (m : Fin 6) (t : Fin 3) (d : Fin 5) :
    (cosinePolynomial a b duration i j m t d:ℝ)=
      FreeSurfaceTriadPolynomial.cosinePolynomial (castCoeff a) (castCoeff b) duration i j m t d := by
  simp only [cosinePolynomial,FreeSurfaceTriadPolynomial.cosinePolynomial]
  split_ifs <;>
    simp [amplitude_cast,affineCoefficient_cast,nonlinearCoefficient_cast,horizontalWave_cast]

theorem sinePolynomial_cast (a b : Coeff) (duration : ℚ) (i j : Fin 3) (m : Fin 6) (t : Fin 3) (d : Fin 5) :
    (sinePolynomial a b duration i j m t d:ℝ)=
      FreeSurfaceTriadPolynomial.sinePolynomial (castCoeff a) (castCoeff b) duration i j m t d := by
  simp only [sinePolynomial,FreeSurfaceTriadPolynomial.sinePolynomial]
  split_ifs <;>
    simp [amplitude_cast,affineCoefficient_cast,nonlinearCoefficient_cast]

theorem squareMoment_cast (p : Polynomial) :
    (squareMoment p:ℝ)=FreeSurfaceTriadPolynomial.squareMoment (fun t d => (p t d:ℝ)) := by
  unfold squareMoment FreeSurfaceTriadPolynomial.squareMoment
  simp only [sumFin_eq_sum]
  push_cast
  rfl

theorem cellBudget_cast (a b : Coeff) (duration : ℚ) :
    (cellBudget a b duration:ℝ)=
      FreeSurfaceTriadPolynomial.cellBudget (castCoeff a) (castCoeff b) duration := by
  unfold cellBudget FreeSurfaceTriadPolynomial.cellBudget
  simp only [sumFin_eq_sum]
  push_cast
  simp_rw [squareMoment_cast,cosinePolynomial_cast,sinePolynomial_cast]

end Navier.Semantics.FreeSurfaceTriadRational
