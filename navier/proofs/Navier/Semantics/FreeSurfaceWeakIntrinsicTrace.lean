import Navier.Semantics.FreeSurfaceWeakSmoothEmbedding
import Navier.Semantics.FreeSurfaceWeakHorizontalSeparation

/-! Intrinsic endpoint traces of arbitrary periodic distributional H1 fields.
The definitions use actual continuous representatives of all smooth horizontal
value projections. They do not mention a derivative, a moment formula, or a
Green/work identity. Independent weak FTC proves existence; the full smooth
periodic test family proves uniqueness.
-/
namespace Navier.Semantics.FreeSurfaceWeakIntrinsicTrace
open Set MeasureTheory FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceWeakFTC FreeSurfaceWeakPrimitive FreeSurfaceWeakSlabLift
open FreeSurfaceWeakSlabMoments FreeSurfaceWeakPeriodic FreeSurfaceWeakSmoothEmbedding
open FreeSurfaceWeakPhysicalWork FreeSurfaceWeakHorizontalSeparation
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section

def IsBottomTrace (u : SlabL2) (b : TopL2) : Prop :=
  ∀ (χ : (ℝ×ℝ) → ℝ) (hχ : IsHorizontalTest χ),
    ∃ U : ℝ → ℝ, ContinuousOn U (Icc (0:ℝ) 1) ∧
      projection (horizontalL2 χ hχ.1.continuous) u =ᵐ[depthMeasure] U ∧
      U 0=inner ℝ (horizontalL2 χ hχ.1.continuous) b

def IsTopTrace (u : SlabL2) (t : TopL2) : Prop :=
  ∀ (χ : (ℝ×ℝ) → ℝ) (hχ : IsHorizontalTest χ),
    ∃ U : ℝ → ℝ, ContinuousOn U (Icc (0:ℝ) 1) ∧
      projection (horizontalL2 χ hχ.1.continuous) u =ᵐ[depthMeasure] U ∧
      U 1=inner ℝ (horizontalL2 χ hχ.1.continuous) t

theorem moment_bottom_is_trace {u dz : SlabL2} (weak : HasWeakPartial u dz 2) :
    IsBottomTrace u (bottomTrace u dz) := by
  intro χ hχ
  let h := horizontalL2 χ hχ.1.continuous
  have pair := projection_h1 hχ weak
  refine ⟨representative (projection h u) (projection h dz),
    representative_continuousOn pair, weak_ftc pair, ?_⟩
  rw [representative_bottom, projected_bottom_formula]

theorem moment_top_is_trace {u dz : SlabL2} (weak : HasWeakPartial u dz 2) :
    IsTopTrace u (topTrace u dz) := by
  intro χ hχ
  let h := horizontalL2 χ hχ.1.continuous
  have pair := projection_h1 hχ weak
  refine ⟨representative (projection h u) (projection h dz),
    representative_continuousOn pair, weak_ftc pair, ?_⟩
  rw [representative_top, projected_top_formula]

theorem bottom_trace_unique {u : SlabL2} {b c : TopL2}
    (first : IsBottomTrace u b) (second : IsBottomTrace u c) : b=c := by
  apply horizontalL2_ext
  intro χ hχ
  obtain ⟨U,hU,uAE,U0⟩ := first χ hχ
  obtain ⟨V,hV,vAE,V0⟩ := second χ hχ
  have same := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) (by norm_num : (0:ℝ) ≠ 1)
    (uAE.symm.trans vAE) hU hV
  exact U0.symm.trans ((same (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 1)).trans V0)

theorem top_trace_unique {u : SlabL2} {b c : TopL2}
    (first : IsTopTrace u b) (second : IsTopTrace u c) : b=c := by
  apply horizontalL2_ext
  intro χ hχ
  obtain ⟨U,hU,uAE,U1⟩ := first χ hχ
  obtain ⟨V,hV,vAE,V1⟩ := second χ hχ
  have same := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) (by norm_num : (0:ℝ) ≠ 1)
    (uAE.symm.trans vAE) hU hV
  exact U1.symm.trans ((same (by norm_num : (1:ℝ) ∈ Icc (0:ℝ) 1)).trans V1)

theorem bottom_trace_iff {u dz : SlabL2} (weak : HasWeakPartial u dz 2) (b : TopL2) :
    IsBottomTrace u b ↔ bottomTrace u dz=b := by
  constructor
  · exact bottom_trace_unique (moment_bottom_is_trace weak)
  · intro same
    rw [← same]
    exact moment_bottom_is_trace weak

theorem top_trace_iff {u dz : SlabL2} (weak : HasWeakPartial u dz 2) (t : TopL2) :
    IsTopTrace u t ↔ topTrace u dz=t := by
  constructor
  · exact top_trace_unique (moment_top_is_trace weak)
  · intro same
    rw [← same]
    exact moment_top_is_trace weak

def HasIntrinsicZeroBottom (w : WeakField) : Prop := ∀ i, IsBottomTrace (w.value i) 0

theorem intrinsic_zero_bottom_iff (w : WeakField) :
    HasIntrinsicZeroBottom w ↔ FreeSurfaceWeakPhysicalWork.HasZeroBottom w := by
  constructor
  · intro bottom i
    exact (bottom_trace_iff (w.weak i 2) 0).mp (bottom i)
  · intro bottom i
    exact (bottom_trace_iff (w.weak i 2) 0).mpr (bottom i)

theorem embedC1_intrinsic_zero_bottom (w : C1Field) : HasIntrinsicZeroBottom (embedC1 w) :=
  (intrinsic_zero_bottom_iff (embedC1 w)).mpr (embedC1_zero_bottom w)

theorem physical_green (a b : FreeSurfaceTriadAlgebra.Coeff) (w : WeakField)
    (bottom : HasIntrinsicZeroBottom w) :
    physicalWork a b (weakJet w)=stressWork a b (weakJet w) :=
  FreeSurfaceWeakPhysicalWork.physical_green a b w ((intrinsic_zero_bottom_iff w).mp bottom)

theorem complete_work_bound (a b : FreeSurfaceTriadAlgebra.Coeff) (w : WeakField)
    (bottom : HasIntrinsicZeroBottom w) :
    (physicalWork a b (weakJet w))^2 ≤
      (period^(-2:ℤ)/2*‖completeTensorL2 a b‖^2)*
        (2*period^(-2:ℤ)*‖strainL2 (weakJet w).derivative‖^2) :=
  FreeSurfaceWeakPhysicalWork.complete_work_bound a b w ((intrinsic_zero_bottom_iff w).mp bottom)

/-- Divergence is imposed on the actual weak derivative coordinates after
admission. The work estimate also holds without that additional restriction. -/
def CompatibleWeakFields : Set WeakField :=
  {w | HasIntrinsicZeroBottom w ∧ Solenoidal (weakJet w)}

theorem compatible_work_bound (a b : FreeSurfaceTriadAlgebra.Coeff) {w : WeakField}
    (compatible : w ∈ CompatibleWeakFields) :
    (physicalWork a b (weakJet w))^2 ≤
      (period^(-2:ℤ)/2*‖completeTensorL2 a b‖^2)*
        (2*period^(-2:ℤ)*‖strainL2 (weakJet w).derivative‖^2) :=
  complete_work_bound a b w compatible.1

end
end Navier.Semantics.FreeSurfaceWeakIntrinsicTrace
