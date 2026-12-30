import Max.Generated.CavityFitSource
import Max.Field.Energy

/-! Second-difference fit on equally spaced observations of a single TM mode. -/

namespace Max.Experiment.Cavity

open Aeneas Aeneas.Std Result Max.Field

set_option autoImplicit false
noncomputable section

private def copyReal : core.marker.Copy ℝ := ⟨{ clone := ok }⟩
private def add : MaxCavityFitSource.core.ops.arith.Add ℝ ℝ ℝ := ⟨fun x y => ok (x+y)⟩
private def sub : MaxCavityFitSource.core.ops.arith.Sub ℝ ℝ ℝ := ⟨fun x y => ok (x-y)⟩
private def mul : MaxCavityFitSource.core.ops.arith.Mul ℝ ℝ ℝ := ⟨fun x y => ok (x*y)⟩
private def div : MaxCavityFitSource.core.ops.arith.Div ℝ ℝ ℝ := ⟨fun x y => ok (x/y)⟩

structure Triple where
  previous : ℝ
  now : ℝ
  next : ℝ

/-- For the standing wave each multiplier is c dt sin(k h / 2) / h.
The two magnetic amplitudes are oriented as -c By and c Bx. -/
def Mode (x y : ℝ) (s : Triple) : Prop :=
  ∃ bx by₀ ax ay,
    Energy.insulator s.previous (2 * (x*bx + y*by₀)) = ok (s.now, s.previous + s.now) ∧
    Energy.sweep bx (-2*x*s.now) = ok (ax, bx*ax) ∧
    Energy.sweep by₀ (-2*y*s.now) = ok (ay, by₀*ay) ∧
    Energy.insulator s.now (2 * (x*ax + y*ay)) = ok (s.next, s.now + s.next)

def defect (q : ℝ) (s : Triple) :=
  (s.now - s.previous) + (s.now - s.next) - 4*q*s.now

theorem recurrence {x y : ℝ} {s : Triple} (h : Mode x y s) :
    defect (x^2 + y^2) s = 0 := by
  obtain ⟨bx, by₀, ax, ay, old, first, second, new⟩ := h
  have previous : s.previous + 2 * (x*bx + y*by₀) = s.now :=
    congrArg Prod.fst (Result.ok.inj old)
  have u : bx + -2*x*s.now = ax := congrArg Prod.fst (Result.ok.inj first)
  have v : by₀ + -2*y*s.now = ay := congrArg Prod.fst (Result.ok.inj second)
  have future : s.now + 2 * (x*ax + y*ay) = s.next := congrArg Prod.fst (Result.ok.inj new)
  unfold defect
  rw [← future, ← u, ← v]
  linarith only [previous]

def collect : List Triple → ℝ × ℝ → Result (ℝ × ℝ)
  | [], sums => ok sums
  | s :: rest, sums => do
    let next ← MaxCavityFitSource.accumulate copyReal add sub mul sums s.previous s.now s.next
    collect rest next

def estimate (trace : List Triple) : Result ℝ := do
  let sums ← collect trace (0, 0)
  MaxCavityFitSource.coefficient div sums

def weight : List Triple → ℝ
  | [] => 0
  | s :: rest => 4 * s.now^2 + weight rest

def bias (q : ℝ) : List Triple → ℝ
  | [] => 0
  | s :: rest => s.now * defect q s + bias q rest

private theorem totals (q : ℝ) (trace : List Triple) (a b : ℝ) :
    collect trace (a,b) = ok (a + q * weight trace + bias q trace, b + weight trace) := by
  induction trace generalizing a b with
  | nil => simp [collect, weight, bias]
  | cons s rest ih =>
    have step : MaxCavityFitSource.accumulate copyReal add sub mul (a,b) s.previous s.now s.next =
        ok (a + s.now * ((s.now-s.previous) + (s.now-s.next)), b + (s.now+s.now)*(s.now+s.now)) :=
      rfl
    rw [collect, step, bind_tc_ok, ih, weight, bias]
    unfold defect
    congr 2 <;> ring

theorem weight_pos (trace : List Triple) (signal : ∃ s ∈ trace, s.now ≠ 0) :
    0 < weight trace := by
  have nonneg (t : List Triple) : 0 ≤ weight t := by
    induction t with
    | nil => simp [weight]
    | cons s rest ih => rw [weight]; positivity
  induction trace with
  | nil => simp at signal
  | cons s rest ih =>
    rw [weight]
    obtain ⟨r, member, nz⟩ := signal
    rcases List.mem_cons.mp member with eq | tail
    · subst r
      exact add_pos_of_pos_of_nonneg (by positivity) (nonneg rest)
    · exact add_pos_of_nonneg_of_pos (by positivity) (ih ⟨_, tail, nz⟩)

/-- Any departure from the exact recurrence contributes in proportion
to the central amplitude. The captured operations here are over the reals. -/
theorem measured (q : ℝ) (trace : List Triple) (signal : ∃ s ∈ trace, s.now ≠ 0) :
    estimate trace = ok (q + bias q trace / weight trace) := by
  have w := (weight_pos trace signal).ne'
  rw [estimate, totals q, bind_tc_ok]
  change ok ((0 + q * weight trace + bias q trace) / (0 + weight trace)) = _
  congr 1
  rw [zero_add, zero_add, add_div, mul_div_cancel_right₀ _ w]

theorem exact_mode (x y : ℝ) (trace : List Triple) (signal : ∃ s ∈ trace, s.now ≠ 0)
    (mode : ∀ s ∈ trace, Mode x y s) :
    estimate trace = ok (x^2 + y^2) := by
  have clean : bias (x^2 + y^2) trace = 0 := by
    clear signal
    induction trace with
    | nil => rfl
    | cons s rest ih =>
      rw [bias, recurrence (mode s List.mem_cons_self), ih (fun r hr => mode r (List.mem_cons_of_mem s hr))]
      ring
  rw [measured (x^2+y^2) trace signal, clean, zero_div, add_zero]

end
end Max.Experiment.Cavity

/-- info: 'Max.Experiment.Cavity.measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Experiment.Cavity.measured

/-- info: 'Max.Experiment.Cavity.exact_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Experiment.Cavity.exact_mode
