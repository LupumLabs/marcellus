import Navier.RK3Capture.CertifiedEnergy

/-! Zero viscosity in Equations::account and the signed EnergyLedger fields. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted
open Navier.ExactRoundCapture (signedBy spacing_pos)
open Navier.SourceProofs.Word (magnitude)
open NavierWideCapture
open Navier.WideCapture.Row (Form)

private theorem exact_zero : Correct 0 false 0#u64 := by
  have h := ExactRoundCapture.at_zero 0 false le_rfl (by simpa using spacing_pos 0)
  rw [show NavierExactRoundCapture.rounding.sign false = ok 0#u64 by rfl, spec_ok] at h
  exact h.correct

private theorem zero_word : realValue 0#u64 = 0 := by
  rw [ExactRoundCapture.value_eq, show magnitude 0#u64 = 0 by decide]
  simp [signedBy]

namespace Weighted.Wide

private theorem split_zero : normalize.split 0#u64 0#i64 = ok (zero.digits, zero.power) := by
  obtain ⟨p, call, h⟩ := spec_imp_exists (WideCapture.split_spec 0#u64 0#i64)
  rw [WideCapture.Split, if_neg (by decide), if_pos (by decide)] at h
  rw [call, h]
  rfl

/-- A positive zero survives both the hardware addition and the
captured split, including the power sentinel. -/
theorem added_zero {out : Wide} : Added zero zero out ↔ out = zero := by
  have z : realValue zero.digits = 0 := zero_word
  constructor
  · intro h
    cases h with
    | zeros _ _ run =>
      obtain ⟨x, correct, split⟩ := run
      rw [z, add_zero] at correct
      have bits := correct.unique exact_zero
      rw [bits, split_zero, Result.ok.injEq, Prod.mk.injEq] at split
      cases out with
      | mk digits power normal =>
        change zero.digits = digits ∧ zero.power = power at split
        obtain ⟨rfl, rfl⟩ := split
        rfl
    | left _ nz => exact absurd z nz
    | right nz _ => exact absurd z nz
    | aligned nz _ _ _ => exact absurd z nz
  · rintro rfl
    refine Added.zeros zero zero z z ⟨⟨0#u64, by decide⟩, ?_, split_zero⟩
    rw [z, add_zero]
    exact exact_zero

end Weighted.Wide

namespace Viscous

private theorem estimate_zero {out : Estimate} :
    Estimate.zero.Add Estimate.zero out ↔ out = Estimate.zero := by
  constructor
  · rintro ⟨run, cost⟩
    have eq := Wide.added_zero.mp run
    simp [Estimate.zero, Wide.zero_value, WideCapture.roundoff] at cost
    cases out
    exact congrArg₂ Estimate.mk eq cost
  · rintro rfl
    exact ⟨Wide.added_zero.mpr rfl, by simp [Estimate.zero, Wide.zero_value, WideCapture.roundoff]⟩

variable {nu volume : Sample}

/-- There is still one addition per layer. No row traversal, ghost
load or volume product is needed, regardless of the number of layers. -/
theorem ReducedStage.inviscid (zero : nu.value = 0) {layers : List Layer} {form : Form}
    {out : Estimate} : ReducedStage nu volume form layers out ↔
      (∀ l ∈ layers, l = []) ∧ out = Estimate.zero := by
  unfold ReducedStage Sum
  induction layers with
  | nil =>
    constructor
    · intro run
      cases run
      simp
    · rintro ⟨_, rfl⟩
      exact .done _
  | cons l ls ih =>
    simp only [List.forall_mem_cons]
    constructor
    · intro h
      cases h with
      | next head step rest =>
        rw [LayerRun, if_pos zero] at head
        obtain ⟨rfl, rfl⟩ := head
        obtain rfl := estimate_zero.mp step
        exact ⟨⟨rfl, (ih.mp rest).1⟩, (ih.mp rest).2⟩
    · rintro ⟨⟨rfl, tail⟩, last⟩
      exact .next (by rw [LayerRun, if_pos zero]; exact ⟨rfl, rfl⟩)
        (estimate_zero.mpr rfl) (ih.mpr ⟨tail, last⟩)

end Viscous

namespace Weighted.Wide

open ExactSumCapture.Stage (productSign totalSign total weighted rate)

private theorem positive_sign {dt : Sample} (pos : 0 < dt.value) : negative dt.bits = false := by
  rw [Sample.value, ExactRoundCapture.value_eq, signedBy] at pos
  split at pos
  · have lo := mul_nonneg (Nat.cast_nonneg (magnitude dt.bits) (α := ℝ)) (spacing_pos 0).le
    linarith
  · exact Bool.eq_false_iff.mpr (by assumption)

/-- The sign of the step matters even for an exactly zero weighted sum. -/
theorem read_zeros {dt : Sample} (time : 0 < dt.value) (buf : Report.Scratch) :
    read (fun _ => zero) dt buf = ok 0#u64 := by
  obtain ⟨word, correct, runs⟩ := report (fun _ => zero) dt
  have sg : sign (fun _ => zero) dt = false := by
    rw [sign, productSign, totalSign, positive_sign time, if_pos]
    · rfl
    · simp only [ExactSumCapture.Stage.total, weighted, rate, term, zero, zero_word, zero_mul,
        mul_zero, add_zero]
  rw [sg, show integrate dt.value (values fun _ => zero) = 0 by
    simp [integrate, values, zero_value]] at correct
  rw [runs, correct.unique exact_zero]

end Weighted.Wide

namespace EnergyWord

open Viscous Kinetic

variable {nu volume dt : Sample}

/-- Construct the stage traces from just the layer count. -/
def Reduction.inviscid (zero : nu.value = 0) (volume : Sample) (layers : ℕ) : Reduction nu volume where
  layers _ := List.replicate layers []
  loss _ := Estimate.zero
  wall _ := Estimate.zero
  squares _ := (ReducedStage.inviscid zero).mpr ⟨by simp, rfl⟩
  rises _ := (ReducedStage.inviscid zero).mpr ⟨by simp, rfl⟩

variable (t : Reduction nu volume)

theorem Reduction.skipped (zero : nu.value = 0) (s : Stage) :
    t.loss s = Estimate.zero ∧ t.wall s = Estimate.zero :=
  ⟨((ReducedStage.inviscid zero).mp (t.squares s)).2,
    ((ReducedStage.inviscid zero).mp (t.rises s)).2⟩

theorem Reduction.zero_rates (zero : nu.value = 0) :
    t.rates = ⟨fun _ => Wide.zero, fun _ => Wide.zero⟩ := by
  have sq := funext fun s => (t.skipped zero s).1
  have rise := funext fun s => (t.skipped zero s).2
  rw [rates, sq, rise]
  rfl

variable {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C}
  {w : Walls m} {ends : Ends A} {v : A → Step C} {f : Stage → A → C → ℝ}
  {t} {r : EnergyWord}

theorem Recorded.inviscid (h : Recorded v f dt volume t.rates r)
    (zero : nu.value = 0) (time : 0 < dt.value) :
    r.dissipated.bits = 0#u64 ∧ r.wall.bits = 0#u64 := by
  rw [t.zero_rates zero] at h
  obtain ⟨buf, loss⟩ := h.dissipated
  obtain ⟨other, power⟩ := h.wall
  exact ⟨Result.ok.inj (loss.symm.trans (Wide.read_zeros time buf)),
    Result.ok.inj (power.symm.trans (Wide.read_zeros time other))⟩

variable [DecidableEq A] (zero : nu.value = 0)
  (closed : ∀ s, w.Closed (velocity v s))

include zero closed in
theorem Reduction.observed_inviscid : t.Observed w ends v :=
  ⟨closed, fun live => absurd zero live⟩

include zero closed in
/-- Neither the rate reductions nor their final conversions contribute
any error. Only the two kinetic measurements, driven work and the final
residual conversion need rounding allowances. -/
theorem inviscid_error (p : Stage → C → ℝ) (time : 0 < dt.value)
    (h : Recorded v f dt volume t.rates r) {word : U64} {scratch : Storage}
    (actual : Ledger.read r.terms scratch = ok word) (finite : exponent word < 2047) :
    |realValue word - (defectEnergy v dt.value volume.value +
        perturbation w ends nu.value v p f dt.value volume.value)| ≤
      errorBound r.remainder + (kineticBounds v volume + errorBound (pushWork v f dt volume)) := by
  have obs : t.Observed w ends v := Reduction.observed_inviscid zero closed
  have gap := obs.integrated dt.value
  have clear : ∀ s, t.charge s = 0 := by
    intro s
    rw [Reduction.charge, (t.skipped zero s).1, (t.skipped zero s).2]
    exact add_zero 0
  rw [show integrate |dt.value| t.charge = 0 by simp [integrate, clear], abs_nonpos_iff] at gap
  have converted : |conversionGap v f dt volume t.rates r| ≤ errorBound (pushWork v f dt volume) := by
    obtain ⟨loss, wall⟩ := h.inviscid zero time
    have a : r.dissipated.value = 0 := by rw [Sample.value, loss, zero_word]
    have b : r.wall.value = 0 := by rw [Sample.value, wall, zero_word]
    rw [conversionGap, a, b, t.zero_rates zero]
    simp [Rates.loss, Rates.wall, integrate, Wide.values, Wide.zero_value]
    rw [abs_sub_comm]
    exact h.work.error r.driven.finite
  apply (abs_sub_le _ r.remainder _).trans
  apply add_le_add ((r.observed actual).correct.error finite)
  rw [decomposition w ends _ v p f dt volume t.rates r closed, gap, add_zero,
    show ∀ a b c : ℝ, a + b + c - a = b + c by intros; ring]
  exact (abs_add_le _ _).trans (add_le_add h.kinetic_bound converted)

end EnergyWord

/-- info: 'Navier.RK3Capture.Weighted.Wide.added_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.Wide.added_zero

/-- info: 'Navier.RK3Capture.Viscous.ReducedStage.inviscid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.ReducedStage.inviscid

/-- info: 'Navier.RK3Capture.Weighted.Wide.read_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.Wide.read_zeros

/-- info: 'Navier.RK3Capture.EnergyWord.Reduction.zero_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Reduction.zero_rates

/-- info: 'Navier.RK3Capture.EnergyWord.Recorded.inviscid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Recorded.inviscid

/-- info: 'Navier.RK3Capture.EnergyWord.inviscid_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.inviscid_error

end
end Navier.RK3Capture
