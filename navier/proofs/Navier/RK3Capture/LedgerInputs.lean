import Navier.RK3Capture.WallRates

/-! The two ways a scalar integral can enter a committed ledger,
including reuse of an earlier pooled result. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Finset Weighted
open Navier.ExactSumCapture.Report (Scratch scaled same_scaled)

namespace Report

variable {C : Type} [Fintype C]

/-- The initial mass is serial. Later steps carry the previous
`after` word, which may have been computed in the worker pool. -/
inductive Mass (volume : Sample) (c : C → ℝ) (word : U64) : Prop
  | initial (x : C → Sample) (words : ∀ i, (x i).value = c i)
      (visits : List C) (all : visits.Perm (univ : Finset C).toList)
      (size : visits.length < 2^64) (scratch : Scratch)
      (run : scaled (serial (visits.map fun i => (x i).bits)).run
        volume.bits one 1#u32 scratch = ok word)
  | final (x : C → Sample) (words : ∀ i, (x i).value = c i)
      {slabs workers : List (List C)} (d : Dispatch slabs workers)
      (all : slabs.flatten.Perm (univ : Finset C).toList) (size : slabs.flatten.length < 2^64)
      (scratch : Scratch)
      (run : scaled (batched (workers.map (List.map fun i => (x i).bits))).run
        volume.bits one 1#u32 scratch = ok word)

inductive Heating (dt volume : Sample) (q : C → ℝ) : U64 → Prop
  | absent (zero : ∀ i, q i = 0) : Heating dt volume q 0#u64
  | fixed (word : U64) (x : C → Sample) (words : ∀ i, (x i).value = q i)
      (visits : List C) (all : visits.Perm (univ : Finset C).toList)
      (size : visits.length < 2^64) (scratch : Scratch)
      (run : scaled (serial (visits.map fun i => (x i).bits)).run
        dt.bits volume.bits 1#u32 scratch = ok word) : Heating dt volume q word

variable {dt volume : Sample} {c q : C → ℝ} {word : U64}

theorem Mass.correct (h : Mass volume c word) :
    ∃ sign, Correct (volume.value * ∑ i, c i) sign word := by
  cases h with
  | initial x words visits all size scratch run =>
    obtain ⟨win, data, call, good, eq⟩ := cell_integral (fun i => (x i).bits)
      (fun i => (x i).finite) visits all size 1 1
    simp only [mul_one, one_mul] at eq
    obtain ⟨result, correct, runs⟩ := same_scaled call call good eq
      volume.bits one 1#u32 volume.finite one_finite (by decide)
    obtain rfl := Result.ok.inj ((runs scratch).1.symm.trans run)
    rw [one_value, mul_one, show (1#u32).val = 1 by rfl, Nat.cast_one, div_one, mul_comm] at correct
    simp only [← words, Sample.value]
    exact ⟨_, correct⟩
  | final x words d all size scratch run =>
    obtain ⟨result, correct, runs⟩ := d.after (fun i => (x i).bits) (fun i => (x i).finite)
      all size volume.bits volume.finite
    obtain rfl := Result.ok.inj ((runs scratch).2.symm.trans run)
    simp only [← words, Sample.value]
    exact ⟨_, correct⟩

theorem exact_zero : Correct 0 false 0#u64 := by
  obtain ⟨x, correct, _⟩ := same_total (left := Plan.zero.run) (right := Plan.zero.run)
    (acc := (empty, zeroWords)) rfl rfl initial
    (show Worker.amount (empty, zeroWords) / 2^4352 = 0 by
      simp [Worker.amount, empty_value initial.1])
  rw [decide_eq_false (lt_irrefl _)] at correct
  have zero := correct.zero.mpr (by simpa using (Navier.ExactRoundCapture.spacing_pos 0).le)
  have sign := correct.sign
  rw [negative, decide_eq_false_iff_not, not_not] at sign
  rw [Navier.ExactRoundCapture.raw] at zero
  have eq : x = 0#u64 := UScalar.eq_of_val_eq (by change x.val = 0; omega)
  rwa [eq] at correct

theorem Heating.correct (h : Heating dt volume q word) :
    ∃ sign, Correct (dt.value * volume.value * ∑ i, q i) sign word := by
  cases h with
  | absent zero => exact ⟨false, by simpa [zero] using exact_zero⟩
  | fixed word x words visits all size scratch run =>
    obtain ⟨result, correct, runs⟩ := source_report (fun i => (x i).bits) (fun i => (x i).finite)
      visits all size dt.bits volume.bits dt.finite volume.finite
    obtain rfl := Result.ok.inj ((runs scratch).symm.trans run)
    simp only [← words, Sample.value]
    exact ⟨_, correct⟩

end Report

/-- info: 'Navier.RK3Capture.Report.Mass.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.Mass.correct

/-- info: 'Navier.RK3Capture.Report.exact_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.exact_zero

/-- info: 'Navier.RK3Capture.Report.Heating.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.Heating.correct

end
end Navier.RK3Capture
