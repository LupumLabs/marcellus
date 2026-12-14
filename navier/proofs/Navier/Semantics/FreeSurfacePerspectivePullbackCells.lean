import Navier.Semantics.FreeSurfaceOpticalHeight

/-! Finite full-cell coverage in physical Euclidean area. Cells are translated
whole half-open periodic cells; seams are not truncated or renormalized. -/

namespace Navier.Semantics.FreeSurfacePerspectivePullbackCells

open Set MeasureTheory TractionCapBoundary FreeSurfaceOpticalHeight
open scoped ENNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def translatedCell (L0 : ℝ) (c : Horizontal) : Set Horizontal :=
  (fun X => X-c) ⁻¹' physicalCell L0

def CellCover (L0 : ℝ) (centers : Finset Horizontal) (S : Set Horizontal) : Prop :=
  S ⊆ ⋃ c ∈ centers, translatedCell L0 c

theorem translatedCell_measurable (L0 : ℝ) (c : Horizontal) : MeasurableSet (translatedCell L0 c) :=
  (physicalCell_measurable L0).preimage (continuous_id.sub continuous_const).measurable

theorem translatedCell_norm_bound {L0 : ℝ} (hL : 0 < L0) (c X : Horizontal)
    (hX : X ∈ translatedCell L0 c) : ‖X-c‖ ≤ 2*Real.pi*L0 := by
  have coords := (physicalCell_coordinates hL (X-c)).mp hX
  have p : 0 ≤ Real.pi*L0 := by positivity
  have a0 : |(X-c) 0| ≤ Real.pi*L0 := abs_le.mpr ⟨by linarith [(coords 0).1],(coords 0).2⟩
  have a1 : |(X-c) 1| ≤ Real.pi*L0 := abs_le.mpr ⟨by linarith [(coords 1).1],(coords 1).2⟩
  have b0 := pow_le_pow_left₀ (abs_nonneg ((X-c) 0)) a0 2
  have b1 := pow_le_pow_left₀ (abs_nonneg ((X-c) 1)) a1 2
  rw [sq_abs] at b0 b1
  have sq : ‖X-c‖^2 = (X-c) 0^2+(X-c) 1^2 := by
    simp [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (X-c)]

theorem integrableOn_translatedCell {L0 : ℝ} (hL : 0 < L0) (c : Horizontal)
    {f : Horizontal → ℝ} (hf : Continuous f) : IntegrableOn f (translatedCell L0 c) := by
  apply (hf.continuousOn.integrableOn_compact (isCompact_closedBall c (2*Real.pi*L0))).mono_set
  intro X hX
  simpa only [Metric.mem_closedBall,dist_eq_norm] using translatedCell_norm_bound hL c X hX

theorem translatedCell_integral (L0 : ℝ) (c : Horizontal) (f : Horizontal → ℝ) :
    (∫ X in translatedCell L0 c, f X) = ∫ X in physicalCell L0, f (c+X) := by
  let F : Horizontal → ℝ := (translatedCell L0 c).indicator f
  have identity : (fun X => F (c+X)) = (physicalCell L0).indicator (fun X => f (c+X)) := by
    funext X
    have mem : c+X ∈ translatedCell L0 c ↔ X ∈ physicalCell L0 := by
      simp only [translatedCell,mem_preimage,show c+X-c=X by abel]
    by_cases hX : X ∈ physicalCell L0
    · simp [F,hX,mem.mpr hX]
    · simp [F,hX,mt mem.mp hX]
  have translated := integral_add_left_eq_self (μ := (volume : Measure Horizontal)) F c
  rw [identity,integral_indicator (physicalCell_measurable L0)] at translated
  simpa only [F,integral_indicator (translatedCell_measurable L0 c)] using translated.symm

theorem periodic_translatedCell_integral {L0 : ℝ} (hL : 0 < L0) (c : Horizontal)
    (f : Horizontal → ℝ) (hf : Continuous f) (periodic : PeriodicPhysical L0 f) :
    (∫ X in translatedCell L0 c, f X) = ∫ X in physicalCell L0, f X := by
  rw [translatedCell_integral]
  have angular := integral_translate (fun x => f (physicalPoint L0 x))
    (hf.comp (physicalPoint_continuous L0)) (periodicPhysical_angular periodic) (angularPoint L0 c)
  have identity : (fun x : TractionCapStationaryMoments.Point => f (physicalPoint L0 (x+angularPoint L0 c))) =
      fun x => f (c+physicalPoint L0 x) := by
    funext x
    rw [physicalPoint_add,physicalPoint_angularPoint hL.ne',add_comm]
  rw [identity] at angular
  have shift := normalized_integral_eq_physicalCell hL (fun X => f (c+X))
  have base := normalized_integral_eq_physicalCell hL f
  rw [shift,base] at angular
  exact mul_left_cancel₀ (inv_ne_zero (fundamentalArea_pos hL).ne') angular

theorem integrableOn_cover {L0 : ℝ} (hL : 0 < L0) (centers : Finset Horizontal)
    {S : Set Horizontal} (cover : CellCover L0 centers S) {f : Horizontal → ℝ} (hf : Continuous f) :
    IntegrableOn f S := by
  have union : IntegrableOn f (⋃ c ∈ centers, translatedCell L0 c) :=
    integrableOn_finset_iUnion.mpr (fun c _hc => integrableOn_translatedCell hL c hf)
  exact union.mono_set cover

theorem integral_cover_le_sum {L0 : ℝ} (hL : 0 < L0) (centers : Finset Horizontal)
    {S : Set Horizontal} (hS : MeasurableSet S) (cover : CellCover L0 centers S)
    (f : Horizontal → ℝ) (hf : Continuous f) (nonnegative : ∀ X, 0 ≤ f X) :
    (∫ X in S, f X) ≤ ∑ c ∈ centers, ∫ X in translatedCell L0 c, f X := by
  classical
  have intC (c : Horizontal) : Integrable ((translatedCell L0 c).indicator f) :=
    (integrable_indicator_iff (translatedCell_measurable L0 c)).mpr (integrableOn_translatedCell hL c hf)
  have intS : Integrable (S.indicator f) :=
    (integrable_indicator_iff hS).mpr (integrableOn_cover hL centers cover hf)
  have intSum : Integrable (fun X => ∑ c ∈ centers, (translatedCell L0 c).indicator f X) :=
    integrable_finsetSum centers (fun c _hc => intC c)
  have pointwise (X : Horizontal) : S.indicator f X ≤ ∑ c ∈ centers, (translatedCell L0 c).indicator f X := by
    have nonneg (c : Horizontal) : 0 ≤ (translatedCell L0 c).indicator f X := by
      by_cases mem : X ∈ translatedCell L0 c <;> simp [mem,nonnegative]
    by_cases hX : X ∈ S
    · obtain ⟨c,hc,hcell⟩ := mem_iUnion₂.mp (cover hX)
      have bound := Finset.single_le_sum (fun d _hd => nonneg d) hc
      simpa only [indicator_of_mem hX,indicator_of_mem hcell] using bound
    · simp only [indicator_of_notMem hX]
      exact Finset.sum_nonneg (fun c _hc => nonneg c)
  have bound := integral_mono intS intSum pointwise
  rw [integral_indicator hS,integral_finsetSum centers (fun c _hc => intC c)] at bound
  simpa only [integral_indicator (translatedCell_measurable _ _)] using bound

theorem integral_cover_le_normalized {L0 : ℝ} (hL : 0 < L0) (centers : Finset Horizontal)
    {S : Set Horizontal} (hS : MeasurableSet S) (cover : CellCover L0 centers S)
    (f : Horizontal → ℝ) (hf : Continuous f) (nonnegative : ∀ X, 0 ≤ f X)
    (periodic : PeriodicPhysical L0 f) :
    (∫ X in S, f X) ≤ (centers.card:ℝ)*fundamentalArea L0*
      (∫ x, f (physicalPoint L0 x) ∂TractionCapStationaryMoments.area) := by
  have bound := integral_cover_le_sum hL centers hS cover f hf nonnegative
  simp_rw [periodic_translatedCell_integral hL _ f hf periodic] at bound
  simp only [Finset.sum_const,nsmul_eq_mul] at bound
  rw [normalized_integral_eq_physicalCell hL]
  have ha := (fundamentalArea_pos hL).ne'
  convert bound using 1
  field_simp

end
end Navier.Semantics.FreeSurfacePerspectivePullbackCells

/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackCells.translatedCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackCells.translatedCell
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackCells.CellCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackCells.CellCover
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackCells.translatedCell_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackCells.translatedCell_measurable
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackCells.translatedCell_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackCells.translatedCell_norm_bound
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackCells.integrableOn_translatedCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackCells.integrableOn_translatedCell
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackCells.translatedCell_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackCells.translatedCell_integral
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackCells.periodic_translatedCell_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackCells.periodic_translatedCell_integral
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackCells.integrableOn_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackCells.integrableOn_cover
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackCells.integral_cover_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackCells.integral_cover_le_sum
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackCells.integral_cover_le_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackCells.integral_cover_le_normalized
