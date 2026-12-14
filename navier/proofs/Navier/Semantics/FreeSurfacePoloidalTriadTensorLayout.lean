import Navier.Semantics.FreeSurfacePoloidalTriadTensorMoments

/-! Exact finite array coordinates, integer primitive weights and common input
scales. These are mathematical identities, not extracted-call assumptions. -/
namespace Navier.Semantics.FreeSurfacePoloidalTriadTensorLayout
open FreeSurfacePoloidalTriadAlgebra FreeSurfacePoloidalTriadStress
open FreeSurfacePoloidalTriadTensorPolynomial FreeSurfacePoloidalTriadTensorCoefficients
open FreeSurfacePoloidalTriadTensorMoments
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def orderedPairIndex : Fin 441 ≃ Index×Index :=
  (@finProdFinEquiv 21 21).symm.trans (Equiv.prodCongr flatIndex flatIndex)

theorem orderedPair_coordinates (p : Fin 441) :
    (orderedPairIndex p).1.1.val=(p.val/21)/7 ∧
    (orderedPairIndex p).1.2.val=(p.val/21)%7 ∧
    (orderedPairIndex p).2.1.val=(p.val%21)/7 ∧
    (orderedPairIndex p).2.2.val=(p.val%21)%7 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem scaledSquareMoment_flat (p : FreeSurfacePoloidalTriadTensorPolynomial.Polynomial) :
    scaledSquareMoment p=∑ k : Fin 441,
      p (orderedPairIndex k).1.1 (orderedPairIndex k).1.2*
      p (orderedPairIndex k).2.1 (orderedPairIndex k).2.2*
      (momentWeight (orderedPairIndex k).1 (orderedPairIndex k).2:ℝ) := by
  have same := orderedPairIndex.sum_comp (fun k : Index×Index =>
    p k.1.1 k.1.2*p k.2.1 k.2.2*(momentWeight k.1 k.2:ℝ))
  rw [Fintype.sum_prod_type] at same
  exact same.symm

def primitiveInsertion (n : Fin 5) (j : Fin 7) : ℤ :=
  (if j.val=0 then (60/(n.val+1):ℕ) else 0)-
    (if j.val=n.val+1 then (60/(n.val+1):ℕ) else 0)
def doublePrimitiveInsertion (n : Fin 5) (j : Fin 7) : ℤ :=
  (if j.val=0 then (60/(n.val+2):ℕ) else 0)-
    (if j.val=1 then (60/(n.val+1):ℕ) else 0)+
    (if j.val=n.val+2 then (60/((n.val+1)*(n.val+2)):ℕ) else 0)

theorem primitive_divisors (n : Fin 5) :
    n.val+1∣60 ∧ n.val+2∣60 ∧ (n.val+1)*(n.val+2)∣60 := by
  fin_cases n <;> norm_num

theorem primitive_integer_row (p : Profile) (j : Fin 7) :
    (60:ℝ)*primitiveCoefficients p j=∑ n : Fin 5,p n*(primitiveInsertion n j:ℝ) := by
  have succTwo : (Fin.succ (2:Fin 4))=(3:Fin 5) := rfl
  have succThree : (Fin.succ (Fin.succ (2:Fin 3)))=(4:Fin 5) := rfl
  fin_cases j <;> norm_num [primitiveCoefficients,primitiveInsertion,Fin.sum_univ_succ,succTwo,succThree] <;> ring

theorem doublePrimitive_integer_row (p : Profile) (j : Fin 7) :
    (60:ℝ)*doublePrimitiveCoefficients p j=∑ n : Fin 5,p n*(doublePrimitiveInsertion n j:ℝ) := by
  have succTwo : (Fin.succ (2:Fin 4))=(3:Fin 5) := rfl
  have succThree : (Fin.succ (Fin.succ (2:Fin 3)))=(4:Fin 5) := rfl
  fin_cases j <;> norm_num [doublePrimitiveCoefficients,doublePrimitiveInsertion,Fin.sum_univ_succ,succTwo,succThree] <;> ring

def integerAffine (U : Fin 4 → Fin 2 → ℤ) : AffineNumerators := fun i t => U i t
def integerRate (V : Fin 4 → ℤ) : Coeff := fun i => V i
def integerPolynomial (p : Fin 3 → Fin 7 → ℤ) : FreeSurfacePoloidalTriadTensorPolynomial.Polynomial :=
  fun t r => p t r

def rateDenominator (M : ℝ) : ℝ := 600*M^2
def affineDenominator (M durationDen : ℝ) : ℝ := rateDenominator M*durationDen
def producerAffine (I V : Coeff) (M durationNum durationDen : ℝ) : AffineNumerators :=
  fun i => ![I i*(600*M*durationDen),V i*durationNum]

theorem rateDenominator_ne_zero (M : ℝ) (hM : M≠0) : rateDenominator M≠0 :=
  mul_ne_zero (by norm_num) (pow_ne_zero 2 hM)
theorem affineDenominator_ne_zero (M durationDen : ℝ) (hM : M≠0) (hd : durationDen≠0) :
    affineDenominator M durationDen≠0 := mul_ne_zero (rateDenominator_ne_zero M hM) hd

theorem producerAffine_eq_history (I V : Coeff) (M durationNum durationDen : ℝ)
    (hM : M≠0) (hd : durationDen≠0) :
    producerAffine I V M durationNum durationDen=
      historyNumerators (fun i => I i/M) (temporal V (rateDenominator M))
        (durationNum/durationDen) (affineDenominator M durationDen) := by
  funext i t
  fin_cases t <;> simp [producerAffine,historyNumerators,temporal,affineDenominator,rateDenominator]
  all_goals field_simp

theorem rateNumerators_temporal (V : Coeff) (R : ℝ) (hR : R≠0) :
    rateNumerators (temporal V R) R=V := by
  funext i
  simp only [rateNumerators,temporal,Pi.smul_apply,smul_eq_mul]
  exact mul_div_cancel₀ _ hR

/-- Exact producer common-scale layout, retaining the full general moment.
Future source-call proofs must derive these arrays from the captured calls. -/
theorem producer_layout_budget (I V : Coeff) (M start : ℝ) (durationNum durationDen : ℕ)
    (hM : M≠0) (hd : durationDen≠0) :
    (∫ t in Set.Icc start (start+(durationNum:ℝ)/durationDen),
      FreeSurfacePoloidalTriadUpper.squaredWorkMajorant
        ((fun i => I i/M)+(t-start) • temporal V (rateDenominator M)) (temporal V (rateDenominator M)))=
      (durationNum:ℝ)*completeMoment (rateDenominator M) (affineDenominator M durationDen)
        (producerAffine I V M durationNum durationDen) V/
        (4*(momentLCM:ℝ)*(tensorDenominator (rateDenominator M) (affineDenominator M durationDen))^2*(durationDen:ℝ)) := by
  have hdReal : (durationDen:ℝ)≠0 := by exact_mod_cast hd
  rw [raw_ratio_budget _ _ start (rateDenominator M) (affineDenominator M durationDen)
    durationNum durationDen hd (rateDenominator_ne_zero M hM) (affineDenominator_ne_zero M durationDen hM hdReal)]
  rw [←producerAffine_eq_history I V M durationNum durationDen hM hdReal,
    rateNumerators_temporal V _ (rateDenominator_ne_zero M hM)]

end
end Navier.Semantics.FreeSurfacePoloidalTriadTensorLayout
