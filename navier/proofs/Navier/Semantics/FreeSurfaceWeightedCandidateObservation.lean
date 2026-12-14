import Navier.Semantics.FreeSurfaceWeightedCandidateHistory
import Navier.Semantics.FreeSurfaceWeightedTemporalObservation

/-! Receipt-derived candidate errors composed with the actual temporal slope modulus.
The fixed-hit observations retain the original mass denominator. -/

namespace Navier.Semantics.FreeSurfaceWeightedCandidateObservation

open Set Filter MeasureTheory FreeSurfaceModeFamily FreeSurfaceModeIndex FreeSurfaceWeightedStateSpace
  FreeSurfaceWeightedEvolution FreeSurfaceWeightedPointSlope FreeSurfaceWeightedPointSlopeEvolution
  FreeSurfaceWeightedTemporal FreeSurfaceWeightedObservation FreeSurfaceWeightedObservationMeasure
  FreeSurfaceWeightedCandidateComparison FreeSurfaceWeightedCandidateHistory
open scoped Topology ENNReal BigOperators BoundedContinuousFunction

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

def errorRadius (data : Accounting) (mix : Mixing) : ℝ :=
  Real.sqrt (∑' i, data.squaredBound mix i)

theorem errorRadius_nonneg (data : Accounting) (mix : Mixing) : 0 ≤ errorRadius data mix := Real.sqrt_nonneg _

theorem receipt_error_le {p : Point} {a b t : ℝ} (histories : Index → ReceiptHistory p a b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (summability : ReceiptSummability histories f initial) (mix : Mixing)
    (selection : CoveredSelection histories t) :
    ‖trace solution t - receiptState histories solution summability mix selection‖ ≤
      errorRadius (receiptAccounting histories f initial summability) mix := by
  exact (Real.le_sqrt (norm_nonneg _) (tsum_nonneg (fun i =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)))).mpr
      (receiptState_error_sq histories solution summability mix selection)

theorem completion_error_le {p : Point} {a b t : ℝ} (histories : Index → ReceiptHistory p a b)
    {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (poly0 poly1 : (i : Index) → Fin (histories i).receipts.length → Fin 2 → Polynomial ℝ)
    (summability : CompletionSummability histories f initial poly0 poly1) (mix : Mixing)
    (selection : CoveredSelection histories t) :
    ‖trace solution t - completionState histories solution poly0 poly1 summability mix selection‖ ≤
      errorRadius (completionAccounting histories f initial poly0 poly1 summability) mix := by
  exact (Real.le_sqrt (norm_nonneg _) (tsum_nonneg (fun i =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)))).mpr
      (completionState_error_sq histories solution poly0 poly1 summability mix selection)

theorem slope_error_le {p : Point} (reference candidate : State p) {error : ℝ}
    (bound : ‖reference - candidate‖ ≤ error) :
    ‖pointSlope p candidate - pointSlope p reference‖ ≤ Real.sqrt (tailFactor p 0) * error := by
  rw [← map_sub]
  have slopeBound := norm_tsum_term_le p (candidate - reference)
  change ‖pointSlope p (candidate - reference)‖ ≤ _ at slopeBound
  rw [norm_sub_rev] at slopeBound
  exact slopeBound.trans (mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg _))

/-- This transfer lemma is discharged by receipt_error_le in the source specialization below. -/
theorem two_time_slope_from_errors {p : Point} {a b : ℝ}
    {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (ordered : a < b) (R : ℕ) (positive : 1 ≤ R) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (candidateS candidateT : State p)
    {errorS errorT : ℝ} (boundS : ‖trace solution s - candidateS‖ ≤ errorS)
    (boundT : ‖trace solution t - candidateT‖ ≤ errorT) :
    ‖pointSlope p candidateT - pointSlope p candidateS‖ ≤
      Real.sqrt (tailFactor p 0) * errorT + radius solution R s t +
        Real.sqrt (tailFactor p 0) * errorS := by
  have identity : pointSlope p candidateT - pointSlope p candidateS =
      (pointSlope p candidateT - slopeTrace solution t) +
        (slopeTrace solution t - slopeTrace solution s) +
          (slopeTrace solution s - pointSlope p candidateS) := by abel
  rw [identity]
  apply ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
  have last := slope_error_le (trace solution s) candidateS boundS
  rw [norm_sub_rev] at last
  exact add_le_add (add_le_add (slope_error_le (trace solution t) candidateT boundT)
    (slope_increment_le solution ordered R positive hs ht)) last

def comparisonRadius {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (R : ℕ) (s t : ℝ)
    (dataS dataT : Accounting) (mix : Mixing) : ℝ :=
  Real.sqrt (tailFactor p 0) * errorRadius dataT mix + radius solution R s t +
    Real.sqrt (tailFactor p 0) * errorRadius dataS mix

theorem comparisonRadius_nonneg {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (R : ℕ) (s t : ℝ) (dataS dataT : Accounting) (mix : Mixing) :
    0 ≤ comparisonRadius solution R s t dataS dataT mix := by
  unfold comparisonRadius
  exact add_nonneg (add_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (errorRadius_nonneg dataT mix)) (radius_nonnegative solution R s t))
    (mul_nonneg (Real.sqrt_nonneg _) (errorRadius_nonneg dataS mix))

theorem comparisonRadius_symm {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (R : ℕ) (s t : ℝ) (dataS dataT : Accounting) (mix : Mixing) :
    comparisonRadius solution R s t dataS dataT mix = comparisonRadius solution R t s dataT dataS mix := by
  rw [comparisonRadius, comparisonRadius, radius_symm solution R s t]
  ring

section Receipts
variable {p : Point} {a b s t : ℝ} {f : Input p a b} {initial : State p}
  (solution : Solution f initial) (historiesS historiesT : Index → ReceiptHistory p a b)
  (summableS : ReceiptSummability historiesS f initial) (summableT : ReceiptSummability historiesT f initial)
  (mix : Mixing) (selectionS : CoveredSelection historiesS s) (selectionT : CoveredSelection historiesT t)

def candidateIncrement : FreeSurfaceWeightedPointSlope.SlopeField :=
  pointSlope p (receiptState historiesT solution summableT mix selectionT) -
    pointSlope p (receiptState historiesS solution summableS mix selectionS)

theorem receipt_two_time_slope (ordered : a < b) (R : ℕ) (positive : 1 ≤ R)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖candidateIncrement solution historiesS historiesT summableS summableT mix selectionS selectionT‖ ≤
      comparisonRadius solution R s t (receiptAccounting historiesS f initial summableS)
        (receiptAccounting historiesT f initial summableT) mix :=
  two_time_slope_from_errors solution ordered R positive hs ht _ _
    (receipt_error_le historiesS solution summableS mix selectionS)
    (receipt_error_le historiesT solution summableT mix selectionT)

variable {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b)

def fixedHitIncrement : Ω → FreeSurfacePhysicalFourier.SlopeVector :=
  fun z => candidateIncrement solution historiesS historiesT summableS summableT mix selectionS selectionT (o.hit z)

theorem fixedHitIncrement_memLp :
    MemLp (fixedHitIncrement solution historiesS historiesT summableS summableT mix selectionS selectionT o) 2 o.retained := by
  let field := candidateIncrement solution historiesS historiesT summableS summableT mix selectionS selectionT
  exact MemLp.of_bound ((field.continuous.measurable.comp o.hit_measurable).aestronglyMeasurable) ‖field‖
    (Eventually.of_forall (fun z => field.norm_coe_le_norm (o.hit z)))

theorem receipt_fixedHit_E1 (ordered : a < b) (R : ℕ) (positive : 1 ≤ R)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    E1 o (fixedHitIncrement solution historiesS historiesT summableS summableT mix selectionS selectionT o) ≤
      o.fraction * comparisonRadius solution R s t (receiptAccounting historiesS f initial summableS)
        (receiptAccounting historiesT f initial summableT) mix := by
  apply E1_le_cap o (fixedHitIncrement_memLp solution historiesS historiesT summableS summableT mix selectionS selectionT o)
  exact Eventually.of_forall (fun z =>
    ((candidateIncrement solution historiesS historiesT summableS summableT mix selectionS selectionT).norm_coe_le_norm
      (o.hit z)).trans (receipt_two_time_slope solution historiesS historiesT summableS summableT mix selectionS selectionT
        ordered R positive hs ht))

theorem receipt_fixedHit_E2 (ordered : a < b) (R : ℕ) (positive : 1 ≤ R)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    E2 o (fixedHitIncrement solution historiesS historiesT summableS summableT mix selectionS selectionT o) ≤
      o.fraction * comparisonRadius solution R s t (receiptAccounting historiesS f initial summableS)
        (receiptAccounting historiesT f initial summableT) mix ^ 2 := by
  apply E2_le_cap o (fixedHitIncrement_memLp solution historiesS historiesT summableS summableT mix selectionS selectionT o)
  exact Eventually.of_forall (fun z => pow_le_pow_left₀ (norm_nonneg _)
    (((candidateIncrement solution historiesS historiesT summableS summableT mix selectionS selectionT).norm_coe_le_norm
      (o.hit z)).trans (receipt_two_time_slope solution historiesS historiesT summableS summableT mix selectionS selectionT
        ordered R positive hs ht)) 2)

end Receipts

section Completion
variable {p : Point} {a b s t : ℝ} {f : Input p a b} {initial : State p}
  (solution : Solution f initial) (historiesS historiesT : Index → ReceiptHistory p a b)
  (polyS0 polyS1 : (i : Index) → Fin (historiesS i).receipts.length → Fin 2 → Polynomial ℝ)
  (polyT0 polyT1 : (i : Index) → Fin (historiesT i).receipts.length → Fin 2 → Polynomial ℝ)
  (summableS : CompletionSummability historiesS f initial polyS0 polyS1)
  (summableT : CompletionSummability historiesT f initial polyT0 polyT1)
  (mix : Mixing) (selectionS : CoveredSelection historiesS s) (selectionT : CoveredSelection historiesT t)

theorem completion_two_time_slope (ordered : a < b) (R : ℕ) (positive : 1 ≤ R)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖candidateIncrement solution historiesS historiesT summableS.toReceipt summableT.toReceipt mix selectionS selectionT‖ ≤
      comparisonRadius solution R s t (completionAccounting historiesS f initial polyS0 polyS1 summableS)
        (completionAccounting historiesT f initial polyT0 polyT1 summableT) mix := by
  have bound := two_time_slope_from_errors solution ordered R positive hs ht _ _
    (completion_error_le historiesS solution polyS0 polyS1 summableS mix selectionS)
    (completion_error_le historiesT solution polyT0 polyT1 summableT mix selectionT)
  simpa only [completionState_eq_receiptState, candidateIncrement, comparisonRadius] using bound

variable {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b)

theorem completion_fixedHit_E1 (ordered : a < b) (R : ℕ) (positive : 1 ≤ R)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    E1 o (fixedHitIncrement solution historiesS historiesT summableS.toReceipt summableT.toReceipt mix selectionS selectionT o) ≤
      o.fraction * comparisonRadius solution R s t (completionAccounting historiesS f initial polyS0 polyS1 summableS)
        (completionAccounting historiesT f initial polyT0 polyT1 summableT) mix := by
  apply E1_le_cap o (fixedHitIncrement_memLp solution historiesS historiesT summableS.toReceipt summableT.toReceipt
    mix selectionS selectionT o)
  exact Eventually.of_forall (fun z =>
    ((candidateIncrement solution historiesS historiesT summableS.toReceipt summableT.toReceipt mix selectionS selectionT).norm_coe_le_norm
      (o.hit z)).trans (completion_two_time_slope solution historiesS historiesT polyS0 polyS1 polyT0 polyT1 summableS summableT
        mix selectionS selectionT ordered R positive hs ht))

theorem completion_fixedHit_E2 (ordered : a < b) (R : ℕ) (positive : 1 ≤ R)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    E2 o (fixedHitIncrement solution historiesS historiesT summableS.toReceipt summableT.toReceipt mix selectionS selectionT o) ≤
      o.fraction * comparisonRadius solution R s t (completionAccounting historiesS f initial polyS0 polyS1 summableS)
        (completionAccounting historiesT f initial polyT0 polyT1 summableT) mix ^ 2 := by
  apply E2_le_cap o (fixedHitIncrement_memLp solution historiesS historiesT summableS.toReceipt summableT.toReceipt
    mix selectionS selectionT o)
  exact Eventually.of_forall (fun z => pow_le_pow_left₀ (norm_nonneg _)
    (((candidateIncrement solution historiesS historiesT summableS.toReceipt summableT.toReceipt mix selectionS selectionT).norm_coe_le_norm
      (o.hit z)).trans (completion_two_time_slope solution historiesS historiesT polyS0 polyS1 polyT0 polyT1 summableS summableT
        mix selectionS selectionT ordered R positive hs ht)) 2)

end Completion

end
end Navier.Semantics.FreeSurfaceWeightedCandidateObservation
