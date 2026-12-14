import Navier.PoloidalCompleteWork.CompleteMoment
import Navier.PoloidalCompleteWork.SignedRatios
import Navier.PoloidalCompleteWork.Model

/-! Algebra composing the captured input, rate and history leaves. Every
premise is a postcondition of a named actual source call, not a producer axiom. -/
namespace Navier.PoloidalCompleteWork.CheckerModel
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning TensorScalars
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

structure ValidatedRatio (raw out : free_surface.complete_work.RawRatio) : Prop where
  raw_positive : 0 < raw.denominator.val
  normalized : out=Clock.normalizedRatio raw
  out_positive : 0 < out.denominator.val
  value : ratioValue out=ratioValue raw

theorem validate_spec (raw : free_surface.complete_work.RawRatio)
    (field : free_surface.complete_work.poloidal.PoloidalField) :
    free_surface.complete_work.poloidal.validate raw field ⦃ reply =>
      ReplyMeaning (ValidatedRatio raw) reply ⦄ := by
  rw [Clock.validate_ratio_exact]
  by_cases zero : raw.denominator=0#u64
  · simp only [if_pos zero,spec_ok,ReplyMeaning]
  · simp only [if_neg zero,spec_ok,ReplyMeaning]
    refine ⟨Input.word_positive _ zero,rfl,?_,Clock.normalized_ratio_value raw⟩
    unfold Clock.normalizedRatio
    split
    · decide
    · exact Input.word_positive _ zero

theorem duration_same (raw out : free_surface.complete_work.RawRatio)
    (meaning : ValidatedRatio raw out) (nonzero : out.numerator≠0#u64) :
    out=raw ∧ 0 < raw.numerator.val := by
  by_cases zero : raw.numerator=0#u64
  · have impossible : out.numerator=0#u64 := by simp [meaning.normalized,Clock.normalizedRatio,zero]
    exact False.elim (nonzero impossible)
  · exact ⟨by simpa [Clock.normalizedRatio,zero] using meaning.normalized,Input.word_positive _ zero⟩

theorem end_meaning (start duration out : free_surface.complete_work.RawRatio)
    (start_positive : 0 < start.denominator.val) (duration_positive : 0 < duration.denominator.val)
    (meaning : out.numerator.val=start.numerator.val*duration.denominator.val+
        duration.numerator.val*start.denominator.val ∧
      out.denominator.val=start.denominator.val*duration.denominator.val) :
    0 < out.denominator.val ∧ ratioValue out=ratioValue start+ratioValue duration := by
  refine ⟨by rw [meaning.2]; exact Nat.mul_pos start_positive duration_positive,?_⟩
  unfold ratioValue
  rw [meaning.1,meaning.2]
  push_cast
  have hs : (start.denominator.val:ℝ)≠0 := ne_of_gt (by exact_mod_cast start_positive)
  have hd : (duration.denominator.val:ℝ)≠0 := ne_of_gt (by exact_mod_cast duration_positive)
  field_simp

theorem rates_meaning (input : Meaning.Input) (initial rate : Array Signed 4#usize) (common : Natural)
    (common_meaning : natValue common=commonDenominator input)
    (initial_meaning : ∀ i : Fin 4,Canonical (arrayGet initial i) ∧ signedValue (arrayGet initial i)=scaledInitial input i)
    (rate_meaning : ∀ i : Fin 4,Canonical (arrayGet rate i) ∧ signedValue (arrayGet rate i)=
      Rates.numerators (signedArray initial) (natValue common) i) :
    ∀ i : Fin 4,Canonical (arrayGet rate i) ∧ signedValue (arrayGet rate i)=rateNumerator input i := by
  have initial_same : signedArray initial=scaledInitial input := funext (fun i => (initial_meaning i).2)
  intro i
  simpa only [initial_same,common_meaning,Rates.numerators_input] using rate_meaning i

theorem history_meaning (input : Meaning.Input) (initial rate : Array Signed 4#usize)
    (common : Natural) (affine : History.HistoryArray) (endpoints : Array Signed 4#usize)
    (common_meaning : natValue common=commonDenominator input)
    (initial_meaning : ∀ i : Fin 4,signedValue (arrayGet initial i)=scaledInitial input i)
    (rate_meaning : ∀ i : Fin 4,signedValue (arrayGet rate i)=rateNumerator input i)
    (history_meaning : ∀ i : Fin 4,History.ComponentMeaning (signedValue (arrayGet initial i))
      (signedValue (arrayGet rate i)) (natValue common*input.duration.denominator.val*600)
      input.duration.numerator.val (arrayGet affine i,arrayGet endpoints i)) :
    historyValue affine=(fun i t => (affineNumerator input i t:ℝ)) ∧
      ∀ i : Fin 4,Canonical (arrayGet endpoints i) ∧ signedValue (arrayGet endpoints i)=endpointNumerator input i := by
  constructor
  · funext i t
    have term := ((history_meaning i).1 t).2
    rw [initial_meaning i,rate_meaning i,common_meaning] at term
    change (signedValue (arrayGet (arrayGet affine i) t):ℝ)=_
    rw [term]
    fin_cases t
    · norm_num [affineNumerator]
      ring_nf
      simp
    · norm_num [affineNumerator]
  · intro i
    refine ⟨(history_meaning i).2.1,?_⟩
    rw [(history_meaning i).2.2,initial_meaning i,rate_meaning i,common_meaning]
    simp only [endpointNumerator,affineNumerator,Matrix.cons_val_zero,Matrix.cons_val_one]
    push_cast
    ring

theorem endpoint_fraction (input : Meaning.Input) (valid : ValidInput input) (i : Fin 4) :
    (endpointNumerator input i:ℝ)/(affineDenominator input:ℝ)=initial input i+
      ratioValue input.duration*Navier.Semantics.FreeSurfacePoloidalTriadAlgebra.rate (initial input) i := by
  rw [←Model.initial_scaled input valid i,←Model.rate_fraction input valid i]
  have common : (commonDenominator input:ℝ)≠0 := ne_of_gt (by exact_mod_cast Model.common_positive input valid)
  have duration : (input.duration.denominator.val:ℝ)≠0 := ne_of_gt (by exact_mod_cast valid.duration_den_positive)
  simp only [endpointNumerator,affineNumerator,Matrix.cons_val_zero,Matrix.cons_val_one,
    affineDenominator,rateDenominator,ratioValue]
  push_cast
  field_simp

end
end Navier.PoloidalCompleteWork.CheckerModel
