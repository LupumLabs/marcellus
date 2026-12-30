import Navier.RK3Capture.RateVisits
import Navier.WideCapture.SquareRows

/-! Jump sums including the discrepancy between stored and ideal ghosts. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted (Sample Wide)
open Navier.WideCapture (Jump)
open Navier.WideCapture.Row (Form term Ordinary Scan)
open scoped Classical

namespace Viscous

/-- One contiguous call to `jumps::squares` or `jumps::total`. -/
structure Segment where
  kind : Kind Sample
  inverse : Sample
  jumps : List Jump

namespace Segment

def visits (s : Segment) := s.jumps.map (visit s.kind s.inverse)

def ideal (s : Segment) (form : Form) :=
  (s.jumps.map (fun j => moment form (delta s.kind j))).sum

def ghosts (s : Segment) (form : Form) := (s.jumps.map (ghostTerm form s.kind)).sum

private theorem ghost_error (form : Form) {s : Segment}
    (valid : ∀ j ∈ s.jumps, Present s.kind j) :
    |WideCapture.Row.exact form s.jumps - s.ideal form| ≤ s.ghosts form := by
  obtain ⟨k, g, js⟩ := s
  simp only [ideal, ghosts, WideCapture.Row.exact] at *
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add ((valid j (by simp)).moment_error form)
      (ih (fun i hi => valid i (by simp [hi]))))

/-- Charge the observed ordinary scan only when the captured cutoff
accepts its result. The signed path never uses a hardware row sum. -/
inductive Reduced (s : Segment) : Form → Estimate → Prop
  | squares (word : U64) (buf : Storage) (cost : ℝ) (out : Wide)
      (hardware : Ordinary word → Scan 0 s.jumps (realValue word) cost)
      (call : WideCapture.Row.squares s.jumps word buf = ok (out.digits, out.power)) :
      Reduced s .squares ⟨out, s.ghosts .squares + if Ordinary word then
        cost + realValue word / 2^53 else |WideCapture.Row.exact .squares s.jumps| / 2^53⟩
  | rise (buf : Storage) (out : Wide)
      (call : WideCapture.Row.reduce .rise s.jumps buf = ok (out.digits, out.power)) :
      Reduced s .rise ⟨out, s.ghosts .rise + |WideCapture.Row.exact .rise s.jumps| / 2^53⟩

structure Read (form : Form) (s : Segment) (term : Estimate) : Prop where
  count : s.jumps.length ≤ 2^60
  present : ∀ j ∈ s.jumps, Present s.kind j
  reduced : s.Reduced form term

variable {s : Segment} {form : Form} {result : Estimate}

theorem Read.close (h : Read form s result) : result.Close (s.ideal form) := by
  have ghost := ghost_error form h.present
  cases h.reduced with
  | squares word buf cost out hardware call =>
    have spec := WideCapture.Row.squares_spec s.jumps word buf h.count cost hardware
    rw [call, spec_ok] at spec
    rw [Estimate.Close, abs_sub_comm]
    apply (abs_sub_le _ (WideCapture.Row.exact .squares s.jumps) _).trans
    rw [abs_sub_comm (WideCapture.Row.exact _ _), abs_sub_comm (s.ideal _)]
    exact add_le_add ghost spec.2.2
  | rise buf out call =>
    have spec := WideCapture.Row.reduce_spec .rise s.jumps buf h.count
    rw [call, spec_ok] at spec
    rw [Estimate.Close, abs_sub_comm]
    apply (abs_sub_le _ (WideCapture.Row.exact .rise s.jumps) _).trans
    rw [abs_sub_comm (WideCapture.Row.exact _ _), abs_sub_comm (s.ideal _)]
    exact add_le_add ghost spec.error

theorem Read.nonneg (h : Read .squares s result) : 0 ≤ result.out.value := by
  cases h.reduced with
  | squares word buf cost out hardware call =>
    have spec := WideCapture.Row.squares_spec s.jumps word buf h.count cost hardware
    rw [call, spec_ok] at spec
    exact spec.2.1

def amount (nu : ℝ) (form : Form) (s : Segment) : ℝ :=
  (s.visits.map (Visit.price nu form)).sum

theorem amount_eq (nu : ℝ) (form : Form) (s : Segment) :
    amount nu form s = nu * s.inverse.value^2 * s.kind.values.weight form * s.ideal form := by
  simp only [amount, visits, List.map_map, Function.comp_def, visit_price, ideal]
  induction s.jumps with
  | nil => simp
  | cons j js ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

end Segment
end Viscous

/-- info: 'Navier.RK3Capture.Viscous.Segment.Read.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.Segment.Read.close

/-- info: 'Navier.RK3Capture.Viscous.Segment.Read.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.Segment.Read.nonneg

/-- info: 'Navier.RK3Capture.Viscous.Segment.amount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.Segment.amount_eq

end
end Navier.RK3Capture
