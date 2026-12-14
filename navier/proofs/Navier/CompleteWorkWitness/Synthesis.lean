import Navier.CompleteWorkWitness.TestPolynomial

/-! Identification of the finite numerator tensor with twice the actual
strain of the admitted smooth field. Both horizontal phases and the complete
poloidal normal component are included in this identity. -/
namespace Navier.CompleteWorkWitness.Synthesis
open Navier.Semantics FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen
open FreeSurfaceTriadTestClosure FreeSurfaceWeakPhysicalWork FreeSurfaceWeakSmoothEmbedding
open FreeSurfacePairedWork TestPolynomial
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
noncomputable section

def realPolynomial (test : Test) (m : Fin 6) (i j : Fin 3) : FreeSurfaceTriadPolynomial.Polynomial :=
  fun t d => (polynomial test m i j t d:ℝ)/(2^48:ℝ)

def modePartial (m : Fin 6) (a b : ℝ) (i j : Fin 3) (p : Point) : ℝ :=
  if j=0 then (TestFields.modeScalar m a b i).dx p
  else if j=1 then (TestFields.modeScalar m a b i).dy p
  else (TestFields.modeScalar m a b i).dr p

def component (test : Test) (s : ℝ) (i j : Fin 3) (m : Fin 6) (p : Point) : ℝ :=
  FreeSurfaceTriadPolynomial.evaluate (realPolynomial test m i j) s p.2*
    (if (i=2 ∨ j=2) ∧ ¬(i=2 ∧ j=2) then Real.sin (phase m p.1.1 p.1.2)
     else Real.cos (phase m p.1.1 p.1.2))

def tensor (test : Test) (s : ℝ) (i j : Fin 3) (p : Point) : ℝ :=
  ∑ m,component test s i j m p

theorem component_exact (test : Test) (s : ℝ) (m : Fin 6) (i j : Fin 3) (p : Point) :
    modePartial m (amplitude (test m).transverse s) (amplitude (test m).poloidal s) i j p+
      modePartial m (amplitude (test m).transverse s) (amplitude (test m).poloidal s) j i p=
      component test s i j m p := by
  fin_cases i <;> fin_cases j <;>
    simp [modePartial,TestFields.modeScalar,TestFields.sineLinear,TestFields.cosineQuadratic,
      TestFields.transverse,TestFields.frequencySquared,component,realPolynomial,
      FreeSurfaceTriadPolynomial.evaluate,polynomial,affineCoefficient,transverseFactor,poloidalFactor,
      transverseWave,TestPolynomial.horizontalWave,frequencySquared,TestPolynomial.amplitude,Fin.sum_univ_succ] <;> ring

theorem field_partial (test : Test) (s : ℝ) (i j : Fin 3) (p : Point) :
    (field test s).derivative i j p=
      ∑ m,modePartial m (amplitude (test m).transverse s) (amplitude (test m).poloidal s) i j p := by
  fin_cases j <;> rfl

theorem tensor_is_twice_strain (test : Test) (s : ℝ) (i j : Fin 3) (p : Point) :
    2*strain (fun k l => (field test s).derivative k l p) i j=tensor test s i j p := by
  have doubled : 2*strain (fun k l => (field test s).derivative k l p) i j=
      (field test s).derivative i j p+(field test s).derivative j i p := by
    unfold strain
    ring
  rw [doubled,field_partial,field_partial,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun m _ => component_exact test s m i j p)

theorem tensor_continuous (test : Test) (s : ℝ) (i j : Fin 3) : Continuous (tensor test s i j) := by
  have same : tensor test s i j=fun p => 2*strain (fun k l => (field test s).derivative k l p) i j := by
    funext p
    exact (tensor_is_twice_strain test s i j p).symm
  rw [same]
  unfold strain
  exact continuous_const.mul ((((field test s).derivative_continuous i j).add
    ((field test s).derivative_continuous j i)).div_const 2)

theorem tensorL2_is_twice_strain (test : Test) (s : ℝ) :
    tensorL2 (tensor test s) (tensor_continuous test s)=
      (2:ℝ) • strainTensor (embedC1 (field test s)) := by
  rw [strainTensor,weakJet_embedC1,c1_strain_tensor]
  apply (WithLp.equiv 2 (Fin 3×Fin 3 → SlabL2)).injective
  funext ij
  let f:=fun p : Point => strain (fun k l => (field test s).derivative k l p) ij.1 ij.2
  have hf : Continuous f := (((field test s).derivative_continuous ij.1 ij.2).add
    ((field test s).derivative_continuous ij.2 ij.1)).div_const 2
  change slabL2 (tensor test s ij.1 ij.2) (tensor_continuous test s ij.1 ij.2)=
    (2:ℝ) • slabL2 f hf
  rw [←slabL2_smul]
  congr 1
  funext p
  exact (tensor_is_twice_strain test s ij.1 ij.2 p).symm

end
end Navier.CompleteWorkWitness.Synthesis
