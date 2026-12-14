import Max.Frontiers.QuadraticHeightReplayGeometry
import Max.Frontiers.QuadraticHeightReplayNative

/-! The captured replay certifies the physical action of its submitted row. -/

namespace Max.QuadraticHeightReplay

open Aeneas Aeneas.Std Result MaxNearTangentSlabSource MeasureTheory Set Matrix
open Max.MixedPairing Max.MaskedPairing
open Max.IndependentSlabGeometry (Point currentHeight referenceCell)
open Max.NearTangentSlabGeometry (currentChart fieldChart fieldHeight intersection currentDomain
  fieldDomain current gap)
open Max.NearTangentSlabBounds (current_metric_physical)
open Max.QuadraticHeightMidpointMetrics (volume_metric_physical)
open Max.HeightDependentMidpoint (decodeRow)
open Max.QuadraticHeightMidpoint (split_work_moments)
open Max.QuadraticHeightMidpointGeometry (field splitWork fullWork jumpDensity)
open Max.QuadraticHeightReplayGeometry Max.QuadraticHeightReplayNative

set_option autoImplicit false

noncomputable section

def decodeHeight (chart : SlabHeight) (x : ℝ) : ℝ :=
  x^2 + ((chart.cubic.val : ℝ) * x^3 + (chart.offset.val : ℝ)) / 2^20

def owner (lower upper : I16) : Set Point :=
  intersection ∩ Prod.fst ⁻¹' Ioc ((lower.val : ℝ) / 256) ((upper.val : ℝ) / 256)

def decodedRow (row : QuadraticStoredRow) : Matrix (Fin 1) (Fin 2) ℝ :=
  decodeRow row.denominator row.a row.b

def debit (ticks : U64) : ℝ := (ticks.val : ℝ) / 2^41

/-- The chart roles and submitted owners fix the physical reference. The
formal row may include an excess fiber between the true crossing and the cut. -/
structure PhysicalReplay (currentMap fieldMap : SlabHeight) (partition : SlabPartition)
    (row : QuadraticStoredRow) (bracket : CrossingBracket) (limit : U64) : Prop where
  current_height : ∀ x, decodeHeight currentMap x = currentHeight x
  field_height : ∀ x, decodeHeight fieldMap x = fieldHeight x
  coverage : intersection = owner partition.left_lower partition.left_upper ∪
    owner partition.right_lower partition.right_upper
  disjoint : Disjoint (owner partition.left_lower partition.left_upper)
    (owner partition.right_lower partition.right_upper)
  inverses : ∀ p ∈ intersection,
    currentChart.symm p ∈ referenceCell ∧ fieldChart.symm p ∈ referenceCell ∧
      currentChart (currentChart.symm p) = p ∧ fieldChart (fieldChart.symm p) = p
  positive_scale : 0 < row.denominator.val
  crossing : ∃ root ∈ Ioo ((bracket.lower.val : ℝ) / 1024) ((bracket.upper.val : ℝ) / 1024),
    gap root = 0 ∧ (∀ x, gap x = 0 → x = root) ∧ ∀ i e,
    let cut := (row.cut.val : ℝ) / 256
    let work := mixed (decodedRow row) i e
    work = splitWork i e cut ∧ ((decodedRow row)ᵀ *ᵥ i) ⬝ᵥ e = work ∧
    work - fullWork i e = (∫ x in root..cut, 2 * gap x * jumpDensity i e x) ∧
    (work - fullWork i e)^2 ≤ (debit limit)^2 * volumeEnergy (volume.restrict currentDomain) (current i) *
      volumeEnergy (volume.restrict fieldDomain) (field e)

private theorem physical_replay_of_checked {currentMap fieldMap : SlabHeight}
    {partition : SlabPartition} {row : QuadraticStoredRow} {bracket : CrossingBracket}
    {ticks limit : U64} (facts : ReplayFacts currentMap fieldMap partition row bracket)
    (ticks_eq : ticks.val = debitNumerator row bracket) (fits : ticks.val ≤ limit.val) :
    PhysicalReplay currentMap fieldMap partition row bracket limit := by
  have left : owner partition.left_lower partition.left_upper = physicalLeft (row.cut.val : ℝ) := by
    norm_num [owner, physicalLeft, facts.left_lower, facts.left_upper]
  have right : owner partition.right_lower partition.right_upper = physicalRight (row.cut.val : ℝ) := by
    norm_num [owner, physicalRight, facts.right_lower, facts.right_upper]
  obtain ⟨coverage, disjoint⟩ := physical_partition (row.cut.val : ℝ)
  refine ⟨?_, ?_, by rwa [left, right], by rwa [left, right], fun _ hp => overlap_inverses hp, ?_, ?_⟩
  · intro x
    norm_num [decodeHeight, facts.current_offset, facts.current_cubic, currentHeight]
  · intro x
    norm_num [decodeHeight, facts.field_offset, facts.field_cubic, fieldHeight,
      Max.IndependentSlabGeometry.fieldHeight, Max.NearTangentSlabGeometry.delta]
    ring
  · rw [facts.denominator]
    norm_num
  have ticksReal : debit ticks =
      3 * (bracket.upper.val : ℝ)^2 *
        (max (4 * (row.cut.val : ℝ) - (bracket.lower.val : ℝ))
          ((bracket.upper.val : ℝ) - 4 * (row.cut.val : ℝ)))^2 / 2^41 := by
    rw [debit, ticks_eq]
    simp [debitNumerator, Nat.cast_sub facts.lower_le_cut, Nat.cast_sub facts.cut_le_upper]
  have limit_le : debit ticks ≤ debit limit :=
    div_le_div_of_nonneg_right (by exact_mod_cast fits) (by positivity)
  have limit_sq := pow_le_pow_left₀ (show 0 ≤ debit ticks by unfold debit; positivity) limit_le 2
  obtain ⟨root, bracketed, zero, unique, bound⟩ := split_work_certificate
    (bracket.lower.val : ℝ) (row.cut.val : ℝ) (bracket.upper.val : ℝ) (by positivity)
    (by exact_mod_cast facts.lower_le_cut) (by exact_mod_cast facts.cut_le_upper)
    (by exact_mod_cast facts.upper_le_limit) (by exact_mod_cast facts.lower_strict)
    (by exact_mod_cast facts.upper_strict)
  refine ⟨root, bracketed, zero, unique, fun i e => ?_⟩
  have work : mixed (decodedRow row) i e = splitWork i e ((row.cut.val : ℝ) / 256) := by
    rw [split_work_moments]
    simp [decodedRow, decodeRow, mixed, dotProduct, mulVec, Fin.sum_univ_two, facts.first, facts.second]
  obtain ⟨signed, squared⟩ := bound i e
  refine ⟨work, (mixed_transpose _ _ _).symm, by rwa [work], ?_⟩
  rw [work]
  rw [← ticksReal, current_metric_physical i, volume_metric_physical e] at squared
  exact squared.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right limit_sq (volumeEnergy_nonnegative _ _)) (volumeEnergy_nonnegative _ _))

/-- Certified native evidence binds both decoded action orders to the
physical residual and gives the requested work bound. -/
theorem certified_sound {currentMap fieldMap : SlabHeight} {partition : SlabPartition}
    {row : QuadraticStoredRow} {bracket : CrossingBracket} {ticks budget : U64}
    (ran : replay_quadratic_height currentMap fieldMap partition row bracket budget =
      ok (.Ok (.Certified ticks))) : PhysicalReplay currentMap fieldMap partition row bracket budget := by
  obtain ⟨facts, exactDebit, fits⟩ := replay_certified ran
  exact physical_replay_of_checked facts exactDebit fits

/-- The same physical evidence gives an upper bound above the requested
budget when the native comparison reports insufficient evidence. -/
theorem insufficient_sound {currentMap fieldMap : SlabHeight} {partition : SlabPartition}
    {row : QuadraticStoredRow} {bracket : CrossingBracket} {ticks budget : U64}
    (ran : replay_quadratic_height currentMap fieldMap partition row bracket budget =
      ok (.Ok (.Insufficient ticks))) :
    PhysicalReplay currentMap fieldMap partition row bracket ticks ∧ budget.val < ticks.val := by
  obtain ⟨facts, exactDebit, tooLarge⟩ := replay_insufficient ran
  exact ⟨physical_replay_of_checked facts exactDebit le_rfl, tooLarge⟩

end

end Max.QuadraticHeightReplay

/-- info: 'Max.QuadraticHeightReplay.certified_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.QuadraticHeightReplay.certified_sound

/-- info: 'Max.QuadraticHeightReplay.insufficient_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.QuadraticHeightReplay.insufficient_sound
