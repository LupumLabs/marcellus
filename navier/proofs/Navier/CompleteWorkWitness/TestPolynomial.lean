import Navier.CompleteWorkWitness.TestFields
import Navier.CompleteWorkWitness.Moments

/-! Complete integer coefficients of twice the strain of the admitted test.
Time coefficients mean constant+slope*s for normalized time s, divided by
2^48. There are no wave indices or duplicate/zero modes to decode. -/
namespace Navier.CompleteWorkWitness.TestPolynomial
open Navier.Semantics FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen
open FreeSurfaceTriadTestClosure
open FreeSurfaceWeakIntrinsicTrace
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

structure AffineCoefficients where
  constant : ℤ
  slope : ℤ

structure SectorCoefficients where
  transverse : AffineCoefficients
  poloidal : AffineCoefficients

abbrev Test := Fin 6 → SectorCoefficients

def affineCoefficient (a : AffineCoefficients) (t : Fin 3) : ℤ :=
  if t=0 then a.constant else if t=1 then a.slope else 0

def horizontalWave (m : Fin 6) (i : Fin 3) : ℤ :=
  if i=0 then wave m 0 else wave m 1

def transverseWave (m : Fin 6) (i : Fin 3) : ℤ :=
  if i=0 then -wave m 1 else wave m 0

def frequencySquared (m : Fin 6) : ℤ := (wave m 0)^2+(wave m 1)^2

def transverseFactor (m : Fin 6) (i j : Fin 3) (d : Fin 5) : ℤ :=
  if i=2 ∧ j=2 then 0
  else if i=2 ∨ j=2 then
    if d=0 then transverseWave m (if i=2 then j else i) else 0
  else if d=1 then transverseWave m i*horizontalWave m j+
    transverseWave m j*horizontalWave m i else 0

def poloidalFactor (m : Fin 6) (i j : Fin 3) (d : Fin 5) : ℤ :=
  if i=2 ∧ j=2 then if d=1 then 4*frequencySquared m else 0
  else if i=2 ∨ j=2 then
    let k:=horizontalWave m (if i=2 then j else i)
    if d=0 then -2*k else if d=2 then -frequencySquared m*k else 0
  else if d=1 then -4*horizontalWave m i*horizontalWave m j else 0

def polynomial (test : Test) (m : Fin 6) (i j : Fin 3) : Moments.Polynomial :=
  fun t d => affineCoefficient (test m).transverse t*transverseFactor m i j d+
    affineCoefficient (test m).poloidal t*poloidalFactor m i j d

def amplitude (a : AffineCoefficients) (s : ℝ) : ℝ :=
  ((a.constant:ℝ)+(a.slope:ℝ)*s)/(2^48:ℝ)

def field (test : Test) (s : ℝ) : C1Field :=
  TestFields.field (fun m => amplitude (test m).transverse s)
    (fun m => amplitude (test m).poloidal s)

theorem field_compatible (test : Test) (s : ℝ) :
    FreeSurfaceWeakSmoothEmbedding.embedC1 (field test s)∈CompatibleWeakFields :=
  TestFields.field_compatible _ _

theorem factor_bound (m : Fin 6) (i j : Fin 3) (d : Fin 5) :
    (transverseFactor m i j d).natAbs+(poloidalFactor m i j d).natAbs≤72 := by
  have bound : ∀ (m : Fin 6) (i j : Fin 3) (d : Fin 5),
      (transverseFactor m i j d).natAbs+(poloidalFactor m i j d).natAbs≤72 := by
    decide +kernel
  exact bound m i j d

theorem coefficient_bound (test : Test)
    (bounded : ∀ m, (test m).transverse.constant.natAbs≤2^63 ∧
      (test m).transverse.slope.natAbs≤2^63 ∧
      (test m).poloidal.constant.natAbs≤2^63 ∧
      (test m).poloidal.slope.natAbs≤2^63)
    (m : Fin 6) (i j : Fin 3) (t : Fin 3) (d : Fin 5) :
    (polynomial test m i j t d).natAbs<2^70 := by
  have ta : (affineCoefficient (test m).transverse t).natAbs≤2^63 := by
    fin_cases t <;> simp [affineCoefficient]
    · exact (bounded m).1
    · exact (bounded m).2.1
  have pa : (affineCoefficient (test m).poloidal t).natAbs≤2^63 := by
    fin_cases t <;> simp [affineCoefficient]
    · exact (bounded m).2.2.1
    · exact (bounded m).2.2.2
  calc
    _≤(affineCoefficient (test m).transverse t*transverseFactor m i j d).natAbs+
      (affineCoefficient (test m).poloidal t*poloidalFactor m i j d).natAbs := Int.natAbs_add_le _ _
    _≤2^63*(transverseFactor m i j d).natAbs+2^63*(poloidalFactor m i j d).natAbs := by
      rw [Int.natAbs_mul,Int.natAbs_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ ta) (Nat.mul_le_mul_right _ pa)
    _=2^63*((transverseFactor m i j d).natAbs+(poloidalFactor m i j d).natAbs) := by ring
    _≤2^63*72 := Nat.mul_le_mul_left _ (factor_bound m i j d)
    _<2^70 := by norm_num

theorem high_time_zero (test : Test) (m : Fin 6) (i j : Fin 3) (d : Fin 5) :
    polynomial test m i j 2 d=0 := by simp [polynomial,affineCoefficient]

theorem high_depth_zero (test : Test) (m : Fin 6) (i j : Fin 3) (t : Fin 3) :
    polynomial test m i j t 3=0 ∧ polynomial test m i j t 4=0 := by
  fin_cases i <;> fin_cases j <;>
    simp [polynomial,transverseFactor,poloidalFactor]

theorem trace_zero (test : Test) (m : Fin 6) (t : Fin 3) (d : Fin 5) :
    polynomial test m 0 0 t d+polynomial test m 1 1 t d+polynomial test m 2 2 t d=0 := by
  fin_cases d <;> simp [polynomial,transverseFactor,poloidalFactor,
    transverseWave,horizontalWave,frequencySquared]
  ring

end
end Navier.CompleteWorkWitness.TestPolynomial
