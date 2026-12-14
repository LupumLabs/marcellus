import Navier.Stokes3MixedAppendCapture.Scan

/-! Exact input and shifted-output records from the emitted bounded scan. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3MixedAppendCapture.cartesian.stokes3.certificate.observation.row

namespace NavierStokes3MixedAppendCapture

open NavierStokes3MixedScanCapture (word mode adjugate)
open Navier.Stokes3Analytic.Observation.MixedScan
open Navier.Stokes3Analytic.Reference.Supplier (Positive)

set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev InputRecord := (Fin 3 → Int) × Int
abbrev Catalogues := Bool × List InputRecord × List OutputRecord

def shiftedModes (j : Fin 3 → Int) (shifts : Shifts) : List (Fin 3 → Int) :=
  (List.finRange 6).map fun i a =>
    j a + shiftSign i.val * mode (word shifts ⟨i.val / 2, by omega⟩) a

theorem shiftList_eq (j : Frequency) (shifts : Shifts) :
    shiftList j shifts = shiftedModes (mode j) shifts := rfl

def waveNorm (frame : kernel.Frame) (j : Fin 3 → Int) : Int :=
  ∑ i, ((word frame.scale i).val * j i)^2

/-- The mathematical floor-root of the scaled squared frequency, on the original Q32 grid. -/
def rootWord (frame : kernel.Frame) (j : Fin 3 → Int) : Int :=
  ((waveNorm frame j * Navier.Stokes3Analytic.Observation.MixedScan.radiusUnit ^ 2).toNat.sqrt : Nat)

private theorem root_identity {r x : Int} (r0 : 0 ≤ r) (lo : r^2 ≤ x) (hi : x < (r + 1)^2) :
    r = (x.toNat.sqrt : Int) := by
  have x0 := (sq_nonneg r).trans lo
  have rn := Int.toNat_of_nonneg r0
  have xn := Int.toNat_of_nonneg x0
  have a : r.toNat ^ 2 ≤ x.toNat := by
    exact_mod_cast (show (r.toNat : Int)^2 ≤ (x.toNat : Int) by simpa only [rn, xn] using lo)
  have b : x.toNat < (r.toNat + 1)^2 := by
    exact_mod_cast (show (x.toNat : Int) < ((r.toNat : Int) + 1)^2 by simpa only [rn, xn] using hi)
  have sq := Nat.eq_sqrt'.mpr ⟨a, b⟩
  exact rn.symm.trans (congrArg Int.ofNat sq)

def selected (frame : kernel.Frame) (piLo : I128) (j : Fin 3 → Int) : Prop :=
  Positive j ∧
    (∀ a, frame.determinant.val ∣ (adjugate frame.adjugate).mulVec j a) ∧
    Navier.Stokes3Analytic.Observation.MixedScan.radiusLower frame.period.val piLo.val (rootWord frame j) < 20 * Navier.Stokes3Analytic.Observation.MixedScan.radiusUnit

private instance (frame : kernel.Frame) (piLo : I128) (j : Fin 3 → Int) :
    Decidable (selected frame piLo j) := by unfold selected; infer_instance

/-- The before-sort record denotation, including the exact failed prefix. -/
noncomputable def catalogueStep (frame : kernel.Frame) (piLo : I128) (shifts : Shifts)
    (j : Fin 3 → Int) (state : Catalogues) : Catalogues :=
  if selected frame piLo j then
    if state.2.1.length = 2048 then (false, state.2.1, state.2.2)
    else
      let accepted := applyShifts frame.half (shiftedModes j shifts)
      (accepted.1, state.2.1 ++
        [(j, NavierStokes3RowWeightProof.weightWord frame.period.val frame.decay.val (rootWord frame j))],
        state.2.2 ++ accepted.2)
  else state

private theorem output_count (half : Frequency) (shifts : List (Fin 3 → Int)) :
    (applyShifts half shifts).2.length ≤ shifts.length := by
  classical
  induction shifts with
  | nil => exact le_rfl
  | cons l rest ih =>
    unfold applyShifts
    split
    · simpa using ih.trans (Nat.le_succ _)
    · split
      · simpa using Nat.succ_le_succ ih
      · simp

private def valid (a : Inputs) (b : Outputs) : Prop :=
  a.val.length ≤ 2048 ∧ b.val.length ≤ 6 * a.val.length

/-- On the admitted frame, the emitted scan returns the exact ordered bounded
catalogue of the original scan, including partial vectors on refusal. -/
theorem scan_returns (frame : kernel.Frame) (piLo : I128) (shifts : Shifts)
    (inputs : Inputs) (outputs : Outputs)
    (initInputs : inputs.val.length ≤ 2048) (initOutputs : outputs.val.length ≤ 6 * inputs.val.length)
    (half0 : ∀ i, 0 ≤ mode frame.half i) (halfCap : ∀ i, mode frame.half i ≤ 2^12)
    (det0 : 0 < frame.determinant.val) (adjCap : ∀ r i, |adjugate frame.adjugate r i| ≤ 2^40)
    (scale0 : ∀ i, 0 < (word frame.scale i).val)
    (scaleCap : ∀ i, (word frame.scale i).val * mode frame.half i ≤ 2^20)
    (period0 : 0 < frame.period.val) (periodCap : frame.period.val ≤ 2^40)
    (pi0 : 0 ≤ piLo.val) (piCap : piLo.val ≤ 4 * Navier.Stokes3Analytic.Observation.MixedScan.piUnit)
    (decay0 : 0 ≤ frame.decay.val) (shiftCap : ∀ k i, |mode (word shifts k) i| ≤ 2^31) :
    mixed.scan_inputs frame piLo shifts inputs outputs ⦃ out =>
      (out.1, out.2.1.val.map inputRecord, out.2.2.val.map outputRecord) =
        traverseFold (catalogueStep frame piLo shifts)
          (Navier.Stokes3Analytic.Observation.MixedScan.traversal (fun i => (mode frame.half i).toNat))
          (true, inputs.val.map inputRecord, outputs.val.map outputRecord) ⦄ := by
  classical
  apply scan_inputs_equation frame piLo shifts inputs outputs (fun a => a.val.map inputRecord)
    (fun b => b.val.map outputRecord) half0 halfCap valid ⟨initInputs, initOutputs⟩
  intro j a b hvalid box _
  obtain ⟨inputCount, pairCount⟩ := hvalid
  have within : ∀ i, |mode j i| ≤ 2^12 := fun i => (box i).trans (halfCap i)
  have outputRoom : b.val.length ≤ 12288 :=
    pairCount.trans (by omega)
  obtain ⟨root, root0, rootCap, rootLo, rootHi, call⟩ :=
    prepared_root frame piLo j det0 adjCap within (mode frame.half)
      scale0 box scaleCap period0 periodCap pi0 piCap
  have identity : root.val = rootWord frame (mode j) := root_identity root0 rootLo rootHi
  have admitted :
      mixed.mixed_input_root frame piLo j = ok (if selected frame piLo (mode j) then some root else none) := by
    simpa only [selected, ← identity] using call
  by_cases keep : selected frame piLo (mode j)
  · have prefixCall : mixed.mixed_input_root frame piLo j = ok (some root) := by
      simpa only [if_pos keep] using admitted
    have written := append_input_returns frame piLo shifts j a b inputCount outputRoom half0 shiftCap
      within (some root) prefixCall (by intro r equal; cases equal; exact ⟨root0, rootCap⟩)
      period0 decay0
    apply spec_mono written
    intro out h
    by_cases full : a.val.length = 2048
    · simp only [if_pos full] at h
      subst out
      simp [catalogueStep, keep, full]
    · simp only [if_neg full] at h
      obtain ⟨flag, newInput, newOutputs⟩ := h
      refine ⟨?_, ?_⟩
      · simp only [catalogueStep, if_pos keep, List.length_map, if_neg full]
        rw [flag, newInput, newOutputs, shiftList_eq, identity]
      · intro _
        have countI := congrArg List.length newInput
        have countO := congrArg List.length newOutputs
        simp only [List.length_map, List.length_append, List.length_singleton] at countI countO
        have width := output_count frame.half (shiftList j shifts)
        have six : (shiftList j shifts).length = 6 := by simp [shiftList]
        rw [six] at width
        change out.2.1.val.length ≤ 2048 ∧ out.2.2.val.length ≤ 6 * out.2.1.val.length
        exact ⟨by omega, by omega⟩
  · have prefixCall : mixed.mixed_input_root frame piLo j = ok none := by
      simpa only [if_neg keep] using admitted
    have written := append_input_returns frame piLo shifts j a b inputCount outputRoom half0 shiftCap
      within none prefixCall (by simp) period0 decay0
    apply spec_mono written
    intro out h
    subst out
    simp [catalogueStep, keep, valid, inputCount, pairCount]

end NavierStokes3MixedAppendCapture

/-- info: 'NavierStokes3MixedAppendCapture.scan_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedAppendCapture.scan_returns
