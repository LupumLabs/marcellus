import Navier.Semantics.FreeSurfacePairedWork

/-! Linear operations on the existing distributional weak fields. Bottom
compatibility is inherited through the proved intrinsic/moment trace identity;
no new trace, Green law, finite-support restriction, or completion is assumed. -/
namespace Navier.Semantics.FreeSurfaceWeakLinear
open Set MeasureTheory FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceWeakPeriodic FreeSurfaceWeakPhysicalWork FreeSurfaceWeakIntrinsicTrace
open FreeSurfaceWeakSmoothEmbedding FreeSurfaceWeakSlabLift FreeSurfaceWeakPrimitive
open FreeSurfacePairedWork
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

theorem test_pairing (u : SlabL2) (f : Point → ℝ) (hf : Continuous f) :
    (∫ p, u p*f p ∂slabMeasure)=inner ℝ (slabL2 f hf) u := by
  rw [coefficient_inner]
  exact integral_congr_ae (ae_of_all _ (fun p => mul_comm (u p) (f p)))

theorem hasWeakPartial_zero (j : Fin 3) : HasWeakPartial 0 0 j := by
  intro φ test
  rw [test_pairing _ _ (testPartial_continuous φ test.1 j),
    test_pairing _ _ test.1.continuous]
  simp

theorem hasWeakPartial_combine {u du v dv : SlabL2} {j : Fin 3}
    (hu : HasWeakPartial u du j) (hv : HasWeakPartial v dv j) (c d : ℝ) :
    HasWeakPartial (c • u+d • v) (c • du+d • dv) j := by
  intro φ test
  have first := hu φ test
  have second := hv φ test
  rw [test_pairing _ _ (testPartial_continuous φ test.1 j),
    test_pairing _ _ test.1.continuous] at first second ⊢
  simp only [inner_add_right,inner_smul_right]
  rw [first,second]
  ring

def zeroField : WeakField where
  value _ := 0
  derivative _ _ := 0
  weak _ j := hasWeakPartial_zero j

def combine (c d : ℝ) (u v : WeakField) : WeakField where
  value i := c • u.value i+d • v.value i
  derivative i j := c • u.derivative i j+d • v.derivative i j
  weak i j := hasWeakPartial_combine (u.weak i j) (v.weak i j) c d

def smulField (c : ℝ) (w : WeakField) : WeakField := combine c 0 w zeroField

def subField (u v : WeakField) : WeakField := combine 1 (-1) u v

theorem zeroField_compatible : zeroField∈CompatibleWeakFields := by
  refine ⟨(intrinsic_zero_bottom_iff _).mpr ?_, ?_⟩
  · intro i
    simp [zeroField,FreeSurfaceWeakSlabMoments.bottomTrace]
  · change (∑ _ : Fin 3,(0:SlabL2))=0
    simp

theorem combine_compatible (c d : ℝ) (u v : WeakField)
    (hu : u∈CompatibleWeakFields) (hv : v∈CompatibleWeakFields) :
    combine c d u v∈CompatibleWeakFields := by
  refine ⟨(intrinsic_zero_bottom_iff _).mpr ?_, ?_⟩
  · have ub := (intrinsic_zero_bottom_iff u).mp hu.1
    have vb := (intrinsic_zero_bottom_iff v).mp hv.1
    intro i
    change FreeSurfaceWeakSlabMoments.bottomTrace
      (c • u.value i+d • v.value i)
      (c • u.derivative i 2+d • v.derivative i 2)=0
    have linear : FreeSurfaceWeakSlabMoments.bottomTrace
        (c • u.value i+d • v.value i)
        (c • u.derivative i 2+d • v.derivative i 2)=
        c • FreeSurfaceWeakSlabMoments.bottomTrace (u.value i) (u.derivative i 2)+
        d • FreeSurfaceWeakSlabMoments.bottomTrace (v.value i) (v.derivative i 2) := by
      simp only [FreeSurfaceWeakSlabMoments.bottomTrace,map_add,map_smul]
      module
    rw [linear,ub i,vb i]
    simp
  · change (∑ i, (c • u.derivative i i+d • v.derivative i i))=0
    have ud : (∑ i,u.derivative i i)=0 := hu.2
    have vd : (∑ i,v.derivative i i)=0 := hv.2
    rw [Finset.sum_add_distrib,←Finset.smul_sum,←Finset.smul_sum,ud,vd]
    simp

theorem smulField_compatible (c : ℝ) (w : WeakField)
    (hw : w∈CompatibleWeakFields) : smulField c w∈CompatibleWeakFields :=
  combine_compatible c 0 w zeroField hw zeroField_compatible

theorem subField_compatible (u v : WeakField)
    (hu : u∈CompatibleWeakFields) (hv : v∈CompatibleWeakFields) :
    subField u v∈CompatibleWeakFields := combine_compatible 1 (-1) u v hu hv

theorem strain_zeroField : strainTensor zeroField=0 := by
  apply (WithLp.equiv 2 (Fin 3×Fin 3 → SlabL2)).injective
  funext ij
  change (1/2:ℝ) • ((0:SlabL2)+0)=0
  simp

theorem strain_combine (c d : ℝ) (u v : WeakField) :
    strainTensor (combine c d u v)=c • strainTensor u+d • strainTensor v := by
  apply (WithLp.equiv 2 (Fin 3×Fin 3 → SlabL2)).injective
  funext ij
  change (1/2:ℝ) • ((c • u.derivative ij.1 ij.2+d • v.derivative ij.1 ij.2)+
      (c • u.derivative ij.2 ij.1+d • v.derivative ij.2 ij.1))=
    c • ((1/2:ℝ) • (u.derivative ij.1 ij.2+u.derivative ij.2 ij.1))+
    d • ((1/2:ℝ) • (v.derivative ij.1 ij.2+v.derivative ij.2 ij.1))
  module

theorem strain_smulField (c : ℝ) (w : WeakField) :
    strainTensor (smulField c w)=c • strainTensor w := by
  simp [smulField,strain_combine,strain_zeroField]

theorem strain_subField (u v : WeakField) :
    strainTensor (subField u v)=strainTensor u-strainTensor v := by
  simp [subField,strain_combine,sub_eq_add_neg]

theorem tensorAction_combine (T : TensorL2) (c d : ℝ) (u v : WeakField) :
    tensorAction T (combine c d u v)=c*tensorAction T u+d*tensorAction T v := by
  simp only [tensorAction,strain_combine,inner_add_right,inner_smul_right]
  ring

theorem action_zeroField (a b : FreeSurfaceTriadAlgebra.Coeff) :
    action a b zeroField=0 := by
  rw [←signedTensor_represents a b zeroField zeroField_compatible.1]
  simp [tensorAction,strain_zeroField]

theorem action_combine (a b : FreeSurfaceTriadAlgebra.Coeff) (c d : ℝ)
    (u v : WeakField) (hu : u∈CompatibleWeakFields) (hv : v∈CompatibleWeakFields) :
    action a b (combine c d u v)=c*action a b u+d*action a b v := by
  rw [←signedTensor_represents a b _ (combine_compatible c d u v hu hv).1,
    tensorAction_combine,signedTensor_represents a b u hu.1,
    signedTensor_represents a b v hv.1]

theorem action_smulField (a b : FreeSurfaceTriadAlgebra.Coeff) (c : ℝ)
    (w : WeakField) (hw : w∈CompatibleWeakFields) :
    action a b (smulField c w)=c*action a b w := by
  rw [smulField,action_combine a b c 0 w zeroField hw zeroField_compatible]
  ring

theorem action_subField (a b : FreeSurfaceTriadAlgebra.Coeff) (u v : WeakField)
    (hu : u∈CompatibleWeakFields) (hv : v∈CompatibleWeakFields) :
    action a b (subField u v)=action a b u-action a b v := by
  rw [subField,action_combine a b 1 (-1) u v hu hv]
  ring

theorem dissipation_zeroField : dissipation zeroField=0 := by
  simp [dissipation,strain_zeroField]

theorem dissipation_smulField (c : ℝ) (w : WeakField) :
    dissipation (smulField c w)=c^2*dissipation w := by
  simp only [dissipation,strain_smulField,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

end
end Navier.Semantics.FreeSurfaceWeakLinear
