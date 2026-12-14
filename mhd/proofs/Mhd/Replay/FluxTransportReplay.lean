import Mhd.Replay.FluxTransportReplayArithmetic
import Mhd.NativeCt.NativeFluxTransport

/-!
# Word-level evidence for a native whole-cell flux-label receipt

The Rust wrapper admits one bounded axial ring and supplies each layer with
its selected departure and its native forward neighbor. The row premises bind
the extracted differences, the reused CT curl, and the wrapper's signed face
comparison to that ordering. The extrema and square runs give the two ledger
readouts in the common potential and unit-geometry energy units.
-/

namespace Mhd.FluxTransportReplay

open Aeneas Aeneas.Std Result
open Mhd.Generated.FluxTransport.flux_transport.kernel (difference squared_flux)
open Mhd.FluxTransportReplayArithmetic (difference_spec squared_flux_spec axial_curl_spec)
open Mhd.HallReplayRows (Row)
open Mhd.NativeCtReplay (wordRow decode64)
open Mhd.NativeFluxTransport
open scoped BigOperators

abbrev voltageRow (v : I32) : Row I64 := wordRow (0#i64) (IScalar.cast .I64 v) (0#i64)

abbrev axialCurl (v w : I32) : Result (Row I64) :=
  Mhd.Generated.NativeCt.native_ct_replay.kernel.curl (voltageRow v) (voltageRow v)
    (voltageRow v) (voltageRow w)

private theorem difference_value {x y : I16} {r : I32} (run : difference x y = ok r) :
    r.val = x.val - y.val ∧ |r.val| ≤ 65535 := by
  obtain ⟨out, exec, value, bound⟩ := difference_spec x y
  have same : r = out := Result.ok.inj (run.symm.trans exec)
  rw [same]
  exact ⟨value, bound⟩

private theorem axial_value {v w : I32} {r : Row I64} (run : axialCurl v w = ok r) :
    decode64 r = (v.val - w.val, 0, 0) := by
  obtain ⟨out, exec, value⟩ := axial_curl_spec v w
  have same : r = out := Result.ok.inj (run.symm.trans exec)
  rw [same]
  exact value

private theorem square_value {f : I32} {r : U64} (run : squared_flux f = ok r) :
    (r.val : ℤ) = f.val ^ 2 := by
  obtain ⟨out, exec, value⟩ := squared_flux_spec f
  have same : r = out := Result.ok.inj (run.symm.trans exec)
  rw [same]
  exact value

variable {Site : Type*}

/-- Successful comparisons at every traversed layer of an admitted strip. -/
structure RowChecks (s : Equiv.Perm Site) (positive : Bool)
    (before after : Site → I16) (voltage faces : Site → I32) (gauge : I32) : Prop where
  sweep : ∀ i, difference (before (departure s positive i)) (before i) = ok (voltage i)
  gaugeOffset : ∀ i, difference (after i) (before (departure s positive i)) = ok gauge
  face : ∀ i, ∃ (f : I32) (increment : Row I64),
    difference (before i) (before (s i)) = ok f ∧
    axialCurl (voltage i) (voltage (s i)) = ok increment ∧
    (faces i).val = f.val + (decode64 increment).1

/-- The checked face words are the signed native Faraday update and incidence
of the transported potential. The decoded endpoints have a common range and energy. -/
theorem accepted_transport [Fintype Site] {s : Equiv.Perm Site} {positive : Bool}
    {before after : Site → I16} {voltage faces : Site → I32} {gauge : I32}
    (checks : RowChecks s positive before after voltage faces gauge) :
    let a := fun i ↦ (before i).val
    Verified s positive a (fun i ↦ (after i).val) (signedFace s a)
      (fun i ↦ (faces i).val) (fun i ↦ (voltage i).val) := by
  refine verified_endpoints s positive _ _ _ _ _ gauge.val (fun _ ↦ rfl) ?_ ?_ ?_
  · intro i
    obtain ⟨f, inc, fRun, cRun, h⟩ := checks.face i
    rw [(difference_value fRun).1, axial_value cRun] at h
    exact h
  · intro i
    exact (difference_value (checks.sweep i)).1
  · intro i
    have h := (difference_value (checks.gaugeOffset i)).1
    omega

/-- The returned range fits its unsigned Rust word and measures both labels,
even when the submitted endpoint uses a different constant gauge. -/
theorem common_range [Fintype Site] {s : Equiv.Perm Site} {positive : Bool}
    {before after : Site → I16} {voltage faces : Site → I32} {gauge range : I32}
    (checks : RowChecks s positive before after voltage faces gauge)
    (lo hi : Site) (bounds : ∀ i, (after lo).val ≤ (after i).val ∧ (after i).val ≤ (after hi).val)
    (rangeRun : difference (after hi) (after lo) = ok range) :
    HasRange (fun i ↦ (before i).val) range.val ∧ HasRange (fun i ↦ (after i).val) range.val ∧
      0 ≤ range.val ∧ range.val ≤ 65535 := by
  obtain ⟨value, magnitude⟩ := difference_value rangeRun
  have afterRange : HasRange (fun i ↦ (after i).val) range.val := ⟨lo, hi, bounds, value.symm⟩
  refine ⟨((accepted_transport checks).range range.val).mp afterRange, afterRange, ?_, ?_⟩
  · rw [value]
    exact sub_nonneg.mpr (bounds lo).2
  · exact (le_abs_self _).trans magnitude

/-- Every partial sum of squared endpoint words fits in 44 bits at the layer
cap. The complete sum is the native energy numerator at either endpoint. -/
theorem common_energy [Fintype Site] {s : Equiv.Perm Site} {positive : Bool}
    {before after : Site → I16} {voltage faces : Site → I32} {gauge : I32}
    (checks : RowChecks s positive before after voltage faces gauge)
    (squares : Site → U64) (squareRuns : ∀ i, squared_flux (faces i) = ok (squares i))
    (cap : Fintype.card Site ≤ 4096) :
    (∀ layers : Finset Site, (∑ i ∈ layers, (squares i).val) < 2 ^ 44) ∧
      ((∑ i, (squares i).val : ℕ) : ℤ) = faceSquares (fun i ↦ (faces i).val) ∧
      ((∑ i, (squares i).val : ℕ) : ℝ) / 2 =
        magneticEnergy (signedFace s (fun i ↦ (before i).val)) := by
  have verified := accepted_transport checks
  have bound (i : Site) : |(faces i).val| ≤ 65535 := by
    let j := departure s positive i
    rw [verified.fluxShift i]
    obtain ⟨_, _, value, magnitude⟩ := difference_spec (before j) (before (s j))
    rw [value] at magnitude
    exact magnitude
  have squareBound (i : Site) : (squares i).val ≤ 65535 ^ 2 := by
    have h : (faces i).val ^ 2 ≤ (65535 : ℤ) ^ 2 := by
      rw [← sq_abs ((faces i).val)]
      exact pow_le_pow_left₀ (abs_nonneg _) (bound i) _
    have h := (square_value (squareRuns i)).trans_le h
    exact_mod_cast h
  have sumValue : ((∑ i, (squares i).val : ℕ) : ℤ) =
      faceSquares (fun i ↦ (faces i).val) := by
    simp only [Nat.cast_sum, faceSquares, square_value (squareRuns _)]
  refine ⟨?_, sumValue, ?_⟩
  · intro layers
    calc
      (∑ i ∈ layers, (squares i).val) ≤ ∑ _i ∈ layers, (65535 : ℕ) ^ 2 :=
        Finset.sum_le_sum (fun i _ ↦ squareBound i)
      _ = layers.card * 65535 ^ 2 := by simp
      _ ≤ 4096 * 65535 ^ 2 := Nat.mul_le_mul_right _ ((Finset.card_le_univ layers).trans cap)
      _ < 2 ^ 44 := by decide
  · have numerator := sumValue.trans verified.energy
    rw [magneticEnergy_eq]
    congr 1
    exact_mod_cast numerator

/-- At an admitted layer, the checked voltage word is the integral of the
native motional product for any smooth periodic realization of the samples. -/
theorem accepted_integrated_voltage {n : ℕ} {positive : Bool}
    {before after : Fin (n + 1) → I16} {voltage faces : Fin (n + 1) → I32} {gauge : I32}
    (checks : RowChecks (finRotate _) positive before after voltage faces gauge)
    (A B : ℝ → ℝ) (hA : ∀ z, HasDerivAt A (-B z) z) (hB : Continuous B)
    (periodic : ∀ z, A (z + (n + 1 : ℝ)) = A z)
    (samples : ∀ i, A i.val = ((before i).val : ℝ)) (i : Fin (n + 1)) :
    integratedVoltage (finRotate _) positive i i.val B = ((voltage i).val : ℝ) :=
  (accepted_transport checks).integrated_voltage A B hA hB periodic samples i

/-- info: 'Mhd.FluxTransportReplay.accepted_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_transport

/-- info: 'Mhd.FluxTransportReplay.common_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms common_range

/-- info: 'Mhd.FluxTransportReplay.common_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms common_energy

/-- info: 'Mhd.FluxTransportReplay.accepted_integrated_voltage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_integrated_voltage

end Mhd.FluxTransportReplay
