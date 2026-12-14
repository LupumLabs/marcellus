import Navier.Semantics.FreeSurfaceWeakIntrinsicTrace

/-! An entire raw bottom face may be changed without changing the L2 value,
the independent weak derivatives, the intrinsic trace, or physical work.
This guards against substituting raw endpoint evaluation for a weak trace.
The genuine non-C1 scalar ramp remains in the accepted FTC regressions.
-/
namespace Navier.Semantics.FreeSurfaceWeakIntrinsicRegressions
open Set MeasureTheory FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceWeakPrimitive FreeSurfaceWeakPeriodic FreeSurfaceWeakSlabMoments
open FreeSurfaceWeakPhysicalWork FreeSurfaceWeakSmoothEmbedding FreeSurfaceWeakIntrinsicTrace
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section

def rawBottomChanged (w : C1Field) (i : Fin 3) (p : Point) : ℝ :=
  if p.2=0 then 7 else (w.component i).value p

theorem rawBottomChanged_ae (w : C1Field) (i : Fin 3) :
    rawBottomChanged w i =ᵐ[slabMeasure] (w.component i).value := by
  have depthNonzero : ∀ᵐ r ∂depthMeasure, r≠0 := by
    exact (volume.restrict (Icc (0:ℝ) 1)).ae_ne 0
  have bottomNull := (Measure.quasiMeasurePreserving_snd
    (μ := horizontalMeasure) (ν := depthMeasure)).ae depthNonzero
  filter_upwards [bottomNull] with p hp
  simp only [rawBottomChanged, if_neg hp]

theorem rawBottomChanged_memLp (w : C1Field) (i : Fin 3) :
    MemLp (rawBottomChanged w i) 2 slabMeasure :=
  (memLp_congr_ae (rawBottomChanged_ae w i)).mpr (continuous_memLp (w.component i).continuous_value)

def changedL2 (w : C1Field) (i : Fin 3) : SlabL2 :=
  (rawBottomChanged_memLp w i).toLp (rawBottomChanged w i)

theorem changedL2_eq (w : C1Field) (i : Fin 3) : changedL2 w i=(embedC1 w).value i := by
  apply Lp.ext
  filter_upwards [(rawBottomChanged_memLp w i).coeFn_toLp,
    (continuous_memLp (w.component i).continuous_value).coeFn_toLp,
    rawBottomChanged_ae w i] with p changed original same
  exact changed.trans (same.trans original.symm)

def changedEmbedding (w : C1Field) : WeakField where
  value i := changedL2 w i
  derivative := (embedC1 w).derivative
  weak i j := by
    rw [changedL2_eq]
    exact (embedC1 w).weak i j

theorem raw_bottom_is_seven (w : C1Field) (i : Fin 3) (x : ℝ×ℝ) :
    rawBottomChanged w i (x,0)=7 := by simp [rawBottomChanged]

theorem changed_intrinsic_zero_bottom (w : C1Field) : HasIntrinsicZeroBottom (changedEmbedding w) := by
  intro i
  change IsBottomTrace (changedL2 w i) 0
  rw [changedL2_eq]
  exact embedC1_intrinsic_zero_bottom w i

theorem changed_moment_bottom_zero (w : C1Field) (i : Fin 3) :
    bottomTrace ((changedEmbedding w).value i) ((changedEmbedding w).derivative i 2)=0 :=
  (intrinsic_zero_bottom_iff (changedEmbedding w)).mp (changed_intrinsic_zero_bottom w) i

theorem raw_bottom_is_not_intrinsic_zero (w : C1Field) (i : Fin 3) (x : ℝ×ℝ) :
    rawBottomChanged w i (x,0)≠0 := by rw [raw_bottom_is_seven]; norm_num

theorem changed_jet_agreement (w : C1Field) : weakJet (changedEmbedding w)=c1Jet w := by
  have values : (changedEmbedding w).value=(embedC1 w).value := funext (changedL2_eq w)
  have derivatives : (changedEmbedding w).derivative=(embedC1 w).derivative := rfl
  unfold weakJet
  rw [values, derivatives]
  exact weakJet_embedC1 w

theorem changed_physicalWork_agreement (a b : Coeff) (w : C1Field) :
    physicalWork a b (weakJet (changedEmbedding w))=physicalWorkC1 a b w := by
  rw [changed_jet_agreement, physicalWork_c1]

theorem changed_intrinsic_work_bound (a b : Coeff) (w : C1Field) :
    (physicalWork a b (weakJet (changedEmbedding w)))^2 ≤
      (period^(-2:ℤ)/2*‖completeTensorL2 a b‖^2)*
        (2*period^(-2:ℤ)*‖strainL2 (weakJet (changedEmbedding w)).derivative‖^2) :=
  FreeSurfaceWeakIntrinsicTrace.complete_work_bound a b (changedEmbedding w)
    (changed_intrinsic_zero_bottom w)

end
end Navier.Semantics.FreeSurfaceWeakIntrinsicRegressions
