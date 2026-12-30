import Navier.TraceCapture.Fold

/-! Linear interpolation preserves the range of the measured signal
and exactly integrates affine signals on any strictly increasing grid. -/

namespace Navier.TraceCapture

open Aeneas Aeneas.Std
open Navier.ExactSumCapture (realValue)

set_option autoImplicit false
noncomputable section

def finalTime (p : Reading) : List Reading → U64
  | [] => p.1
  | q :: qs => finalTime q qs

def span (p : Reading) (rest : List Reading) : ℝ :=
  realValue (finalTime p rest) - realValue p.1

def ordered (p : Reading) : List Reading → Prop
  | [] => True
  | q :: qs => 0 < width p q ∧ ordered q qs

def timeMean (p : Reading) (rest : List Reading) : ℝ :=
  twiceArea p rest / (2 * span p rest)

theorem span_cons (p q : Reading) (qs : List Reading) :
    span p (q :: qs) = width p q + span q qs := by
  rw [span, finalTime, width, span]
  ring

theorem positive {p : Reading} {rest : List Reading} (increasing : ordered p rest)
    (more : rest ≠ []) : 0 < span p rest := by
  induction rest generalizing p with
  | nil => contradiction
  | cons q qs ih =>
    rw [span_cons]
    obtain ⟨step, tail⟩ := increasing
    apply add_pos_of_pos_of_nonneg step
    rcases eq_or_ne qs [] with rfl | nonempty
    · simp [span, finalTime]
    · exact (ih tail nonempty).le

private theorem enclose {p : Reading} {rest : List Reading} (increasing : ordered p rest)
    {lo hi : ℝ} (values : ∀ x ∈ p :: rest, lo ≤ realValue x.2 ∧ realValue x.2 ≤ hi) :
    lo * (2 * span p rest) ≤ twiceArea p rest ∧ twiceArea p rest ≤ hi * (2 * span p rest) := by
  induction rest generalizing p with
  | nil => simp [span, finalTime, twiceArea]
  | cons q qs ih =>
    obtain ⟨step, tail⟩ := increasing
    obtain ⟨left, right⟩ := ih tail fun x hx => values x (List.mem_cons_of_mem _ hx)
    obtain ⟨a,b⟩ := values p (by simp)
    obtain ⟨c,d⟩ := values q (by simp)
    have low := mul_le_mul_of_nonneg_left (add_le_add a c) step.le
    have high := mul_le_mul_of_nonneg_left (add_le_add b d) step.le
    rw [span_cons, twiceArea]
    constructor <;> linarith

theorem between {p : Reading} {rest : List Reading} (increasing : ordered p rest)
    (more : rest ≠ []) {lo hi : ℝ}
    (values : ∀ x ∈ p :: rest, lo ≤ realValue x.2 ∧ realValue x.2 ≤ hi) :
    lo ≤ timeMean p rest ∧ timeMean p rest ≤ hi := by
  have pos : 0 < 2 * span p rest := mul_pos (by norm_num) (positive increasing more)
  rw [timeMean, le_div_iff₀ pos, div_le_iff₀ pos]
  exact enclose increasing values

theorem affine {p : Reading} {rest : List Reading} (a b : ℝ)
    (line : ∀ x ∈ p :: rest, realValue x.2 = a * realValue x.1 + b) :
    twiceArea p rest = span p rest * (a * (realValue p.1 + realValue (finalTime p rest)) + 2*b) := by
  induction rest generalizing p with
  | nil => simp [twiceArea, span, finalTime]
  | cons q qs ih =>
    rw [twiceArea, ih (p := q) (fun x hx => line x (List.mem_cons_of_mem _ hx)),
      line p (by simp), line q (by simp), span, span, finalTime, width]
    ring

theorem affine_mean {p : Reading} {rest : List Reading} (increasing : ordered p rest)
    (more : rest ≠ []) (a b : ℝ)
    (line : ∀ x ∈ p :: rest, realValue x.2 = a * realValue x.1 + b) :
    timeMean p rest = a * ((realValue p.1 + realValue (finalTime p rest))/2) + b := by
  rw [timeMean, affine a b line, div_eq_iff (mul_ne_zero (by norm_num) (positive increasing more).ne')]
  ring

end
/-- info: 'Navier.TraceCapture.between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms between

/-- info: 'Navier.TraceCapture.affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms affine

/-- info: 'Navier.TraceCapture.affine_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms affine_mean

end Navier.TraceCapture
