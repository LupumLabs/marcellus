import Navier.Semantics.FreeSurfaceTriadRational

/-! Exact integer arithmetic boundary for the producing fixed-triad constructors.
The source correspondence and its checked-capacity refusals are separate.
Time has all three coefficients and depth has all five coefficients. -/
namespace Navier.Semantics.FreeSurfaceTriadScaling

open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

abbrev Coeff := Fin 3 → ℤ
abbrev Affine := Fin 2 → ℤ
abbrev Polynomial := Fin 3 → Fin 5 → ℤ

def rateDen (D : ℕ) : ℕ := 20*D^2
def affineDen (D dtDen : ℕ) : ℕ := rateDen D*dtDen
def tensorDen (D dtDen : ℕ) : ℕ := 24*rateDen D*(affineDen D dtDen)^2

/-- Component 1 retains the cyclic product order used by euler_rate_component. -/
def rateNum (a : Coeff) (D : ℕ) : Coeff :=
  ![-80*a 0*(D:ℤ)-15*a 1*a 2,
    -140*a 1*(D:ℤ)+15*a 2*a 0,
    -160*a 2*(D:ℤ)-9*a 0*a 1]

def initial (a : Coeff) (D : ℕ) : FreeSurfaceTriadRational.Coeff :=
  fun i => (a i:ℚ)/(D:ℚ)
def derivative (a : Coeff) (D : ℕ) : FreeSurfaceTriadRational.Coeff :=
  fun i => (rateNum a D i:ℚ)/(rateDen D:ℚ)
def duration (dtNum dtDen : ℕ) : ℚ := (dtNum:ℚ)/(dtDen:ℚ)

def affineNum (a : Coeff) (D dtNum dtDen : ℕ) (t : Fin 3) : Coeff :=
  if t=0 then fun i => 20*a i*(D:ℤ)*(dtDen:ℤ)
  else if t=1 then fun i => (dtNum:ℤ)*rateNum a D i else 0

def amplitude (a : Coeff) (m : Fin 6) : Fin 3 → ℤ :=
  ![![0,a 0,0],![-2*a 1,0,0],![-2*a 2,a 2,0],![0,0,0],![0,0,0],![0,0,0]] m

/-- The complete affine product, including its quadratic time coefficient. -/
def linearProduct (x y : Affine) : Fin 3 → ℤ :=
  ![x 0*y 0,x 0*y 1+x 1*y 0,x 1*y 1]

def convection (a : Fin 3 → Affine) (m : Fin 6) : Fin 3 → Fin 3 → ℤ :=
  let ab := linearProduct (a 0) (a 1)
  let ac := linearProduct (a 0) (a 2)
  let bc := linearProduct (a 1) (a 2)
  ![![fun t => -8*bc t,fun t => 2*bc t,fun _ => 0],
    ![fun t => 4*ac t,fun t => -4*ac t,fun _ => 0],
    ![fun t => -4*ab t,fun t => -2*ab t,fun _ => 0],
    ![fun t => -4*ab t,fun t => 2*ab t,fun _ => 0],
    ![fun t => -4*ac t,fun _ => 0,fun _ => 0],
    ![fun _ => 0,fun t => -2*bc t,fun _ => 0]] m

def nonlinearNum (a : Coeff) (D dtNum dtDen : ℕ)
    (m : Fin 6) (i : Fin 3) (t : Fin 3) : ℤ :=
  convection (fun i t => affineNum a D dtNum dtDen t.castSucc i) m i t

def horizontalWave (m : Fin 6) (j : Fin 3) : ℤ :=
  if j=0 then FreeSurfaceTriadAlgebra.wave m 0 else FreeSurfaceTriadAlgebra.wave m 1

def cosineNum (a : Coeff) (D dtNum dtDen : ℕ)
    (i j : Fin 3) (m : Fin 6) : Polynomial := fun t d =>
  if i=2 ∧ j=2 then
    let n := FreeSurfaceTriadAlgebra.wave m 0*nonlinearNum a D dtNum dtDen m 0 t+
      FreeSurfaceTriadAlgebra.wave m 1*nonlinearNum a D dtNum dtDen m 1 t
    if d=0 then 3*(rateDen D:ℤ)*n
    else if d=1 then -4*(rateDen D:ℤ)*n
    else if d=4 then (rateDen D:ℤ)*n else 0
  else if i=2 ∨ j=2 then 0 else
    if d=1 then 24*(rateDen D:ℤ)*(affineDen D dtDen:ℤ)*
      (horizontalWave m j*amplitude (affineNum a D dtNum dtDen t) m i+
        horizontalWave m i*amplitude (affineNum a D dtNum dtDen t) m j) else 0

def sineNum (a : Coeff) (D dtNum dtDen : ℕ)
    (i j : Fin 3) (m : Fin 6) : Polynomial := fun t d =>
  if i=2 ∧ j=2 then 0 else if i=2 ∨ j=2 then
    let k := if j=2 then i else j
    let n := nonlinearNum a D dtNum dtDen m k t
    if d=0 then
      24*(rateDen D:ℤ)*(affineDen D dtDen:ℤ)*amplitude (affineNum a D dtNum dtDen t) m k+
      (if t=0 then 12*(affineDen D dtDen:ℤ)^2*amplitude (rateNum a D) m k else 0)+
      4*(rateDen D:ℤ)*n
    else if d=2 ∧ t=0 then -12*(affineDen D dtDen:ℤ)^2*amplitude (rateNum a D) m k
    else if d=3 then -4*(rateDen D:ℤ)*n else 0
  else 0

theorem rateDen_pos (D : ℕ) (hD : 0<D) : 0<rateDen D := by
  unfold rateDen
  positivity

theorem affineDen_pos (D dtDen : ℕ) (hD : 0<D) (hdt : 0<dtDen) :
    0<affineDen D dtDen := Nat.mul_pos (rateDen_pos D hD) hdt

theorem tensorDen_pos (D dtDen : ℕ) (hD : 0<D) (hdt : 0<dtDen) :
    0<tensorDen D dtDen := by
  unfold tensorDen
  have := rateDen_pos D hD
  have := affineDen_pos D dtDen hD hdt
  positivity

theorem rateNum_div (a : Coeff) (D : ℕ) (hD : 0<D) :
    derivative a D=FreeSurfaceTriadRational.rate (initial a D) := by
  have h : (D:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hD
  funext i
  fin_cases i <;>
    simp [derivative,initial,rateNum,rateDen,FreeSurfaceTriadRational.rate] <;>
    field_simp [h] <;> ring

theorem affineNum_div (a : Coeff) (D dtNum dtDen : ℕ) (hD : 0<D) (hdt : 0<dtDen)
    (t : Fin 3) (i : Fin 3) :
    (affineNum a D dtNum dtDen t i:ℚ)/(affineDen D dtDen:ℚ)=
      FreeSurfaceTriadRational.affineCoefficient (initial a D) (derivative a D)
        (duration dtNum dtDen) t i := by
  have h : (D:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hD
  have hd : (dtDen:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hdt
  fin_cases t <;>
    simp [affineNum,FreeSurfaceTriadRational.affineCoefficient,initial,derivative,
      duration,affineDen,rateDen] <;>
    field_simp [h,hd]

theorem amplitude_div (a : Coeff) (q : ℚ) (m : Fin 6) (i : Fin 3) :
    (amplitude a m i:ℚ)/q=
      FreeSurfaceTriadRational.amplitude (fun k => (a k:ℚ)/q) m i := by
  fin_cases m <;> fin_cases i <;>
    simp [amplitude,FreeSurfaceTriadRational.amplitude] <;> ring

theorem affineAmplitude_div (a : Coeff) (D dtNum dtDen : ℕ)
    (hD : 0<D) (hdt : 0<dtDen) (t : Fin 3) (m : Fin 6) (i : Fin 3) :
    (amplitude (affineNum a D dtNum dtDen t) m i:ℚ)/(affineDen D dtDen:ℚ)=
      FreeSurfaceTriadRational.amplitude
        (FreeSurfaceTriadRational.affineCoefficient (initial a D) (derivative a D)
          (duration dtNum dtDen) t) m i := by
  rw [amplitude_div]
  congr 1
  funext k
  exact affineNum_div a D dtNum dtDen hD hdt t k

theorem rateAmplitude_div (a : Coeff) (D : ℕ) (m : Fin 6) (i : Fin 3) :
    (amplitude (rateNum a D) m i:ℚ)/(rateDen D:ℚ)=
      FreeSurfaceTriadRational.amplitude (derivative a D) m i := amplitude_div _ _ _ _

theorem horizontalWave_cast (m : Fin 6) (i : Fin 3) :
    (horizontalWave m i:ℚ)=FreeSurfaceTriadRational.horizontalWave m i := by
  unfold horizontalWave FreeSurfaceTriadRational.horizontalWave
  split_ifs <;> rfl

theorem convection_div (x : Fin 3 → Affine) (q : ℚ) (hq : q≠0)
    (m : Fin 6) (i : Fin 3) (t : Fin 3) :
    (convection x m i t:ℚ)/q^2=
      FreeSurfaceTriadRational.nonlinearCoefficient (fun k => (x k 0:ℚ)/q)
        (fun k => (x k 1:ℚ)/q) 1 t m i := by
  fin_cases m <;> fin_cases i <;> fin_cases t <;>
    simp [convection,linearProduct,FreeSurfaceTriadRational.nonlinearCoefficient,
      FreeSurfaceTriadRational.nonlinear] <;>
    field_simp [hq] <;> ring

theorem nonlinearCoefficient_increment (a b : FreeSurfaceTriadRational.Coeff) (delta : ℚ)
    (t : Fin 3) (m : Fin 6) (i : Fin 3) :
    FreeSurfaceTriadRational.nonlinearCoefficient a (fun k => delta*b k) 1 t m i=
      FreeSurfaceTriadRational.nonlinearCoefficient a b delta t m i := by
  simp [FreeSurfaceTriadRational.nonlinearCoefficient]

theorem nonlinearNum_div (a : Coeff) (D dtNum dtDen : ℕ)
    (hD : 0<D) (hdt : 0<dtDen) (m : Fin 6) (i : Fin 3) (t : Fin 3) :
    (nonlinearNum a D dtNum dtDen m i t:ℚ)/(affineDen D dtDen:ℚ)^2=
      FreeSurfaceTriadRational.nonlinearCoefficient (initial a D) (derivative a D)
        (duration dtNum dtDen) t m i := by
  have hq : (affineDen D dtDen:ℚ)≠0 := by
    exact_mod_cast Nat.ne_of_gt (affineDen_pos D dtDen hD hdt)
  unfold nonlinearNum
  rw [convection_div _ _ hq]
  have h0 : (fun k => (affineNum a D dtNum dtDen (Fin.castSucc 0) k:ℚ)/
      (affineDen D dtDen:ℚ))=initial a D := by
    funext k
    simpa [FreeSurfaceTriadRational.affineCoefficient] using
      affineNum_div a D dtNum dtDen hD hdt 0 k
  have h1 : (fun k => (affineNum a D dtNum dtDen (Fin.castSucc 1) k:ℚ)/
      (affineDen D dtDen:ℚ))=(fun k => duration dtNum dtDen*derivative a D k) := by
    funext k
    simpa [FreeSurfaceTriadRational.affineCoefficient] using
      affineNum_div a D dtNum dtDen hD hdt 1 k
  rw [h0,h1,nonlinearCoefficient_increment]

theorem cosineNum_div (a : Coeff) (D dtNum dtDen : ℕ)
    (hD : 0<D) (hdt : 0<dtDen) (i j : Fin 3) (m : Fin 6) (t : Fin 3) (d : Fin 5) :
    (cosineNum a D dtNum dtDen i j m t d:ℚ)/(tensorDen D dtDen:ℚ)=
      FreeSurfaceTriadRational.cosinePolynomial (initial a D) (derivative a D)
        (duration dtNum dtDen) i j m t d := by
  have hr : (rateDen D:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt (rateDen_pos D hD)
  have hq : (affineDen D dtDen:ℚ)≠0 := by
    exact_mod_cast Nat.ne_of_gt (affineDen_pos D dtDen hD hdt)
  simp only [cosineNum,FreeSurfaceTriadRational.cosinePolynomial]
  split_ifs <;> simp [tensorDen]
  all_goals simp only [← nonlinearNum_div a D dtNum dtDen hD hdt,
    ← affineAmplitude_div a D dtNum dtDen hD hdt,← horizontalWave_cast]
  all_goals field_simp [hr,hq]
  all_goals ring

theorem sineNum_div (a : Coeff) (D dtNum dtDen : ℕ)
    (hD : 0<D) (hdt : 0<dtDen) (i j : Fin 3) (m : Fin 6) (t : Fin 3) (d : Fin 5) :
    (sineNum a D dtNum dtDen i j m t d:ℚ)/(tensorDen D dtDen:ℚ)=
      FreeSurfaceTriadRational.sinePolynomial (initial a D) (derivative a D)
        (duration dtNum dtDen) i j m t d := by
  have hr : (rateDen D:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt (rateDen_pos D hD)
  have hq : (affineDen D dtDen:ℚ)≠0 := by
    exact_mod_cast Nat.ne_of_gt (affineDen_pos D dtDen hD hdt)
  simp only [sineNum,FreeSurfaceTriadRational.sinePolynomial]
  split_ifs <;> simp [tensorDen]
  all_goals simp only [← nonlinearNum_div a D dtNum dtDen hD hdt,
    ← affineAmplitude_div a D dtNum dtDen hD hdt,← rateAmplitude_div]
  all_goals field_simp [hr,hq]
  all_goals ring

end Navier.Semantics.FreeSurfaceTriadScaling
