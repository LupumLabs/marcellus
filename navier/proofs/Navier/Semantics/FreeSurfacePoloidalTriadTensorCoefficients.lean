import Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial

/-! Explicit common-scale producer coefficient model and the actual physical
tensor. Integer machine success and extracted calls are separate boundaries. -/
namespace Navier.Semantics.FreeSurfacePoloidalTriadTensorCoefficients
open FreeSurfacePoloidalTriadAlgebra FreeSurfacePoloidalTriadConvection
open FreeSurfacePoloidalTriadMoments FreeSurfacePoloidalTriadWeak
open FreeSurfacePoloidalTriadStress FreeSurfacePoloidalTriadUpper
open FreeSurfacePoloidalTriadTensorPolynomial
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

abbrev AffineNumerators := Fin 4 → Affine
def tensorDenominator (R Q : ℝ) : ℝ := 120*R*Q^2
def amplitude (U : AffineNumerators) (Q t : ℝ) : Coeff :=
  fun i => affineEvaluate (U i) t/Q
def temporal (V : Coeff) (R : ℝ) : Coeff := fun i => V i/R
def scaledProduct (R : ℝ) (U : AffineNumerators) (i j : Fin 4) : Quadratic :=
  R • product (U i) (U j)
def scaledRate (Q : ℝ) (V : Coeff) (i : Fin 4) : Quadratic := constant (Q^2*V i)

/-- Doubled acceleration numerators over 2*R*Q^2. The third component
is the vertical cosine profile; the first two are horizontal sine profiles. -/
def accelerationTable (R Q : ℝ) (U : AffineNumerators) (V : Coeff)
    (m : Fin 7) (i : Fin 3) : Fin 5 → Quadratic :=
  let ab := scaledProduct R U 0 1
  let ac := scaledProduct R U 0 2
  let bc := scaledProduct R U 1 2
  let ad := scaledProduct R U 0 3
  let bd := scaledProduct R U 1 3
  let cd := scaledProduct R U 2 3
  let dd := scaledProduct R U 3 3
  let va := scaledRate Q V 0
  let vb := scaledRate Q V 1
  let vc := scaledRate Q V 2
  let vd := scaledRate Q V 3
  ![![![0,(4:ℝ) • vd,(-6:ℝ) • vd+(-8:ℝ) • bc,0,0],
       ![0,(2:ℝ) • va,(2:ℝ) • bc,0,0],![0,0,(-2:ℝ) • vd,(2:ℝ) • vd,0]],
    ![![0,(-4:ℝ) • vb,(4:ℝ) • ac+(2:ℝ) • cd,(-2:ℝ) • cd,0],
       ![0,0,(-4:ℝ) • ac+(-3:ℝ) • cd,(4:ℝ) • cd,0],![0,0,0,(-2:ℝ) • cd,(2:ℝ) • cd]],
    ![![0,(-4:ℝ) • vc,(-4:ℝ) • ab+(-2:ℝ) • bd,(4:ℝ) • bd,0],
       ![0,(2:ℝ) • vc,(-2:ℝ) • ab,0,0],![0,0,0,(2:ℝ) • bd,(-2:ℝ) • bd]],
    ![![0,0,(-4:ℝ) • ab+(2:ℝ) • bd,(-4:ℝ) • bd,0],
       ![0,0,(2:ℝ) • ab,0,0],![0,0,0,(-2:ℝ) • bd,(2:ℝ) • bd]],
    ![![0,0,(-4:ℝ) • ac+(-6:ℝ) • cd,(10:ℝ) • cd,0],
       ![0,0,cd,(-2:ℝ) • cd,0],![0,0,0,(2:ℝ) • cd,(-2:ℝ) • cd]],
    ![0,![0,0,(-2:ℝ) • bc,0,0],0],
    ![![0,0,(2:ℝ) • dd,(-4:ℝ) • dd,(3:ℝ) • dd],![0,0,ad,(-2:ℝ) • ad,0],0]] m i

def accelerationProfile (R Q : ℝ) (U : AffineNumerators) (V : Coeff)
    (m : Fin 7) (i : Fin 3) : AccelerationProfile :=
  fun t r => accelerationTable R Q U V m i r t

def physicalProfile (a b : Coeff) (m : Fin 7) (i : Fin 3) : Profile :=
  if i=2 then verticalCoefficients a b m else horizontalCoefficients a b m i

theorem accelerationProfile_meaning (R Q : ℝ) (hR : R≠0) (hQ : Q≠0)
    (U : AffineNumerators) (V : Coeff) (m : Fin 7) (i : Fin 3) (t : ℝ) :
    atTime (accelerationProfile R Q U V m i) t=
      (2*R*Q^2) • physicalProfile (amplitude U Q t) (temporal V R) m i := by
  funext r
  change timeEvaluate (accelerationTable R Q U V m i r) t=2*R*Q^2*_
  fin_cases m <;> fin_cases i <;> fin_cases r <;>
    simp [accelerationTable,scaledProduct,scaledRate,physicalProfile,
      horizontalCoefficients,verticalCoefficients,amplitude,temporal,affineEvaluate] <;>
    (try field_simp) <;> ring

def baseAmplitude (U : AffineNumerators) (m : Fin 7) (i : Fin 3) : Affine :=
  if m=0 ∧ i=1 then U 0 else if m=1 ∧ i=0 then (-2:ℝ) • U 1
  else if m=2 ∧ i=0 then (-2:ℝ) • U 2 else if m=2 ∧ i=1 then U 2 else 0

def viscousPolynomial (U : AffineNumerators) (m : Fin 7) (i j : Fin 3) : Polynomial :=
  if i≠2 ∧ j≠2 then
    monomial (horizontalWave m j • linear (baseAmplitude U m i)+
      horizontalWave m i • linear (baseAmplitude U m j)) 1+
      (if m=0 ∧ i=0 ∧ j=0 then
        monomial ((4:ℝ) • linear (U 3)) 1+monomial ((-6:ℝ) • linear (U 3)) 2 else 0)
  else if i=2 ∧ j=2 then
    if m=0 then monomial ((-4:ℝ) • linear (U 3)) 1+monomial ((6:ℝ) • linear (U 3)) 2 else 0
  else
    let h := if i≠2 then i else j
    monomial (linear (baseAmplitude U m h)) 0+
      (if m=0 ∧ h=0 then
        monomial ((2:ℝ) • linear (U 3)) 0+monomial ((-6:ℝ) • linear (U 3)) 1+
        monomial (linear (U 3)) 2+monomial ((-1:ℝ) • linear (U 3)) 3 else 0)

def cosineEntry (i j : Fin 3) : Prop := (i≠2 ∧ j≠2) ∨ (i=2 ∧ j=2)
instance (i j : Fin 3) : Decidable (cosineEntry i j) := by unfold cosineEntry; infer_instance
def viscousProfile (a : Coeff) (m : Fin 7) (i j : Fin 3) (r : ℝ) : ℝ :=
  if cosineEntry i j then 2*strainCos a r i j m else 2*strainSin a r i j m

theorem viscousPolynomial_meaning (Q : ℝ) (hQ : Q≠0) (U : AffineNumerators)
    (m : Fin 7) (i j : Fin 3) (t r : ℝ) :
    evaluate (viscousPolynomial U m i j) t r=Q*viscousProfile (amplitude U Q t) m i j r := by
  fin_cases m <;> fin_cases i <;> fin_cases j <;>
    simp [viscousPolynomial,baseAmplitude,viscousProfile,cosineEntry,
      strainCos,strainSin,gradientCos,gradientSin,depthCos,depthSin,
      velocityCos,velocitySin,wave,horizontalWave,amplitude,affineEvaluate,f,fp,fpp] <;>
    (try field_simp) <;> ring

def auxiliaryPolynomial (R Q : ℝ) (U : AffineNumerators) (V : Coeff)
    (m : Fin 7) (i j : Fin 3) : Polynomial :=
  if i=2 ∧ j=2 then
    (60:ℝ) • FreeSurfacePoloidalTriadTensorPolynomial.primitive (accelerationProfile R Q U V m 2)+
      (60*(wave m 0:ℝ)) • FreeSurfacePoloidalTriadTensorPolynomial.doublePrimitive (accelerationProfile R Q U V m 0)+
      (60*(wave m 1:ℝ)) • FreeSurfacePoloidalTriadTensorPolynomial.doublePrimitive (accelerationProfile R Q U V m 1)
  else if j=2 then (60:ℝ) • FreeSurfacePoloidalTriadTensorPolynomial.primitive (accelerationProfile R Q U V m i)
  else if i=2 then (60:ℝ) • FreeSurfacePoloidalTriadTensorPolynomial.primitive (accelerationProfile R Q U V m j) else 0

theorem primitive_smul (c : ℝ) (p : Profile) (r : ℝ) :
    FreeSurfacePoloidalTriadStress.primitive (c • p) r=c*FreeSurfacePoloidalTriadStress.primitive p r := by
  simp [FreeSurfacePoloidalTriadStress.primitive,Finset.mul_sum,mul_assoc]
theorem doublePrimitive_smul (c : ℝ) (p : Profile) (r : ℝ) :
    FreeSurfacePoloidalTriadStress.doublePrimitive (c • p) r=c*FreeSurfacePoloidalTriadStress.doublePrimitive p r := by
  simp [FreeSurfacePoloidalTriadStress.doublePrimitive,Finset.mul_sum,mul_assoc]

theorem auxiliaryPolynomial_meaning (R Q : ℝ) (hR : R≠0) (hQ : Q≠0)
    (U : AffineNumerators) (V : Coeff) (m : Fin 7) (i j : Fin 3) (t r : ℝ) :
    evaluate (auxiliaryPolynomial R Q U V m i j) t r=
      tensorDenominator R Q*profile (amplitude U Q t) (temporal V R) i j (some m) r := by
  fin_cases i <;> fin_cases j <;>
    simp [auxiliaryPolynomial,evaluate_primitive,evaluate_doublePrimitive,
      accelerationProfile_meaning R Q hR hQ,primitive_smul,doublePrimitive_smul,
      physicalProfile,profile,verticalProfile,tensorDenominator,Fin.sum_univ_succ] <;> ring

def tensorComponent (R Q : ℝ) (U : AffineNumerators) (V : Coeff)
    (m : Fin 7) (i j : Fin 3) : Polynomial :=
  (120*R*Q) • viscousPolynomial U m i j+auxiliaryPolynomial R Q U V m i j
def meanComponent (R : ℝ) (U : AffineNumerators) : Polynomial :=
  monomial ((-60*R) • product (U 3) (U 3)) 4+
    monomial ((120*R) • product (U 3) (U 3)) 5+
    monomial ((-60*R) • product (U 3) (U 3)) 6
def coefficients (R Q : ℝ) (U : AffineNumerators) (V : Coeff)
    (m : Mode) (i j : Fin 3) : Polynomial :=
  match m with
  | none => if i=2 ∧ j=2 then meanComponent R U else 0
  | some m => tensorComponent R Q U V m i j

theorem tensorComponent_meaning (R Q : ℝ) (hR : R≠0) (hQ : Q≠0)
    (U : AffineNumerators) (V : Coeff) (m : Fin 7) (i j : Fin 3) (t r : ℝ) :
    evaluate (tensorComponent R Q U V m i j) t r=tensorDenominator R Q*
      (viscousProfile (amplitude U Q t) m i j r+
        profile (amplitude U Q t) (temporal V R) i j (some m) r) := by
  simp [tensorComponent,viscousPolynomial_meaning Q hQ,auxiliaryPolynomial_meaning R Q hR hQ,tensorDenominator]
  ring

theorem meanComponent_meaning (R Q : ℝ) (hQ : Q≠0)
    (U : AffineNumerators) (t r : ℝ) :
    evaluate (meanComponent R U) t r=tensorDenominator R Q*
      (-(amplitude U Q t 3)^2*f r^2/2) := by
  simp [meanComponent,amplitude,tensorDenominator,f]
  field_simp
  ring

end
end Navier.Semantics.FreeSurfacePoloidalTriadTensorCoefficients
