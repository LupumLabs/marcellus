import Max.Remeshing.NearTangentSlabBounds
import Max.Remeshing.NearTangentSlabMoments
import Max.Remeshing.NearTangentSlabNative

/-! The captured exterior row, physical strip ownership, and outward error
bounds for the fixed near-tangent pair. -/

namespace Max.NearTangentSlabCertificate

open Aeneas Aeneas.Std Result MaxNearTangentSlabSource
open Max.NearTangentSlabGeometry
open Max.IndependentSlabGeometry (Point)
open Max.NearTangentSlabBounds (currentMetric volumeMetric fieldMetric stripCurrentUpper
  stripFieldUpper omittedWork omittedA omittedB)
open Matrix Max.MixedPairing Max.MaskedPairing MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

def decodeRow (denominator aNumerator bNumerator : I64) : Matrix (Fin 1) (Fin 2) ℝ :=
  !![(aNumerator.val : ℝ) / (denominator.val : ℝ), (bNumerator.val : ℝ) / (denominator.val : ℝ)]

def bracketRegion (grid lower upper : I64) : Set Point :=
  intersection ∩ Prod.fst ⁻¹' Set.Ioc ((lower.val : ℝ) / (grid.val : ℝ))
    ((upper.val : ℝ) / (grid.val : ℝ))

def retainedWork (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) : ℝ :=
  ∫ p in retained, ⟪current i p, field e p⟫_ℝ

def fullWork (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) : ℝ :=
  ∫ p in intersection, ⟪current i p, field e p⟫_ℝ

/-- The coefficient words of the captured output decode to the exact
exterior integrals of the independently reconstructed fields. -/
theorem retained_row_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed (decodeRow 189151184349560832#i64 329536816388505600#i64 (-141862920114687000)#i64) i e =
      retainedWork i e := by
  unfold retainedWork
  rw [NearTangentSlabMoments.retained_action]
  have denominatorValue : (189151184349560832#i64 : I64).val = 189151184349560832 := rfl
  have aValue : (329536816388505600#i64 : I64).val = 329536816388505600 := rfl
  have bValue : ((-141862920114687000)#i64 : I64).val = -141862920114687000 := rfl
  rw [decodeRow, denominatorValue, aValue, bValue]
  norm_num [mixed, dotProduct, mulVec, Fin.sum_univ_two]

theorem retained_row_residual (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed (decodeRow 189151184349560832#i64 329536816388505600#i64 (-141862920114687000)#i64) i e -
      fullWork i e = -omittedWork i e := by
  rw [retained_row_action]
  exact NearTangentSlabMoments.retained_residual i e

theorem signed_omission_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    -omittedWork i e = ∫ p, NearTangentSlabGeometry.multiplicity p * ⟪current i p, field e p⟫_ℝ := by
  have integrand : (fun p => NearTangentSlabGeometry.multiplicity p * ⟪current i p, field e p⟫_ℝ) =
      omittedStrip.indicator (fun p => -⟪current i p, field e p⟫_ℝ) := by
    funext p
    by_cases inside : p ∈ omittedStrip <;> simp [NearTangentSlabGeometry.multiplicity, inside]
  simp only [omittedWork, integrand, integral_indicator omittedStrip_measurable, integral_neg]

/-- One certificate binds the emitted bracket and exterior row to their
physical support, signed work, parent norms, and restricted energy bounds. -/
theorem exterior_certificate :
    ∃ (grid lower upper denominator a b : I64),
      emit_row = ok ((grid, lower, upper), (denominator, a, b)) ∧
      0 < grid.val ∧ 0 < denominator.val ∧
      (lower.val : ℝ) / (grid.val : ℝ) = stripLower ∧
      (upper.val : ℝ) / (grid.val : ℝ) = stripUpper ∧
      lower.val^3 * 1048576 < 6 * grid.val^3 ∧ 6 * grid.val^3 < upper.val^3 * 1048576 ∧
      let strip := bracketRegion grid lower upper
      let decoded := decodeRow denominator a b
      let error := fun i e => mixed decoded i e - fullWork i e
      strip = omittedStrip ∧
      intersection = retained ∪ strip ∧ Disjoint retained strip ∧
      (∀ p, retained.indicator (fun _ => (1 : ℝ)) p - intersection.indicator (fun _ => (1 : ℝ)) p =
        NearTangentSlabGeometry.multiplicity p ∧
        (p ∉ strip → NearTangentSlabGeometry.multiplicity p = 0) ∧
        (p ∈ strip → NearTangentSlabGeometry.multiplicity p = -1)) ∧
      (∀ i e, mixed decoded i e = retainedWork i e ∧
        (decodedᵀ *ᵥ i) ⬝ᵥ e = retainedWork i e ∧
        error i e = ∫ p, NearTangentSlabGeometry.multiplicity p * ⟪current i p, field e p⟫_ℝ) ∧
      (-(1 / 128 : ℝ) ≤ error ![1] ![1, 0] ∧
        error ![1] ![1, 0] ≤ -(4194289 / 536870912 : ℝ)) ∧
      ((41619929747 / 9007199254740992 : ℝ) ≤ error ![1] ![0, 1] ∧
        error ![1] ![0, 1] ≤ 9923 / 2147483648) ∧
      (∀ i, energy currentMetric i = volumeEnergy (volume.restrict currentDomain) (current i) ∧
        (1 - gamma) * energy stripCurrentUpper i ≤ volumeEnergy (volume.restrict strip) (current i) ∧
        volumeEnergy (volume.restrict strip) (current i) ≤ energy stripCurrentUpper i) ∧
      (∀ e, energy volumeMetric e = volumeEnergy (volume.restrict fieldDomain) (field e) ∧
        energy fieldMetric e = graphEnergy (volume.restrict fieldDomain) 1 (field e) (curl e) ∧
        (1 - gamma) * energy stripFieldUpper e ≤ volumeEnergy (volume.restrict strip) (field e) ∧
        volumeEnergy (volume.restrict strip) (field e) ≤ energy stripFieldUpper e) ∧
      (∀ i e, (error i e)^2 ≤ (1 / 65536) * energy currentMetric i * energy volumeMetric e) := by
  have lowerTick : ((2#i64 : I64).val : ℝ) / ((128#i64 : I64).val : ℝ) = stripLower := by
    change ((2 : ℤ) : ℝ) / ((128 : ℤ) : ℝ) = stripLower
    norm_num [stripLower]
  have upperTick : ((3#i64 : I64).val : ℝ) / ((128#i64 : I64).val : ℝ) = stripUpper := by
    change ((3 : ℤ) : ℝ) / ((128 : ℤ) : ℝ) = stripUpper
    norm_num [stripUpper]
  have strip : bracketRegion 128#i64 2#i64 3#i64 = omittedStrip := by
    unfold bracketRegion omittedStrip
    rw [lowerTick, upperTick]
  refine ⟨128#i64, 2#i64, 3#i64, 189151184349560832#i64, 329536816388505600#i64,
    (-141862920114687000)#i64, NearTangentSlabNative.emit_row_exact, by decide,
    NearTangentSlabNative.denominator_positive, lowerTick, upperTick,
    NearTangentSlabNative.bracket_straddles.1, NearTangentSlabNative.bracket_straddles.2,
    strip, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [strip]
    exact intersection_partition.1
  · rw [strip]
    exact intersection_partition.2
  · rw [strip]
    exact fun p => ⟨signed_ownership p, multiplicity_supported, multiplicity_on_strip⟩
  · intro i e
    exact ⟨retained_row_action i e, (mixed_transpose _ _ _).symm.trans (retained_row_action i e),
      (retained_row_residual i e).trans (signed_omission_action i e)⟩
  · simpa only [retained_row_residual, omittedA] using And.intro
      (neg_le_neg NearTangentSlabBounds.omitted_a_bounds.2)
      (neg_le_neg NearTangentSlabBounds.omitted_a_bounds.1)
  · have lower := neg_le_neg NearTangentSlabBounds.omitted_b_bounds.2
    have upper := neg_le_neg NearTangentSlabBounds.omitted_b_bounds.1
    simpa only [retained_row_residual, omittedB, neg_div, neg_neg] using And.intro lower upper
  · rw [strip]
    exact fun i => ⟨NearTangentSlabBounds.current_metric_physical i,
      NearTangentSlabBounds.omitted_current_energy_bounds i⟩
  · rw [strip]
    exact fun e => ⟨NearTangentSlabBounds.volume_metric_physical e,
      NearTangentSlabBounds.field_metric_physical e, NearTangentSlabBounds.omitted_field_energy_bounds e⟩
  · intro i e
    simpa only [retained_row_residual, neg_sq] using NearTangentSlabBounds.omitted_work_squared i e

end

end Max.NearTangentSlabCertificate

/-- info: 'Max.NearTangentSlabCertificate.exterior_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabCertificate.exterior_certificate
