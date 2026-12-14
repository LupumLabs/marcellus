import Max.Fracture.CollectiveFractureEnvelope

/-! Exact root-path decomposition with the original reset values held fixed. -/

namespace Max.CollectiveFracture.FrozenPath

set_option autoImplicit false

/-- A path edge can retain by a positive spring or by identity. -/
inductive Retain where
  | identity
  | spring (k : ℚ) (positive : 0 < k)

namespace Retain

def run (retention : Retain) (child : Envelope) : Envelope :=
  match retention with
  | .identity => child
  | .spring k hk => child.retain k hk

theorem eval_congr (retention : Retain) {a b : Envelope}
    (same : ∀ x : ℝ, a.eval x = b.eval x) (x : ℝ) :
    (retention.run a).eval x = (retention.run b).eval x := by
  cases retention with
  | identity => exact same x
  | spring k hk => exact Envelope.retain_congr same k hk x

theorem eval_union (retention : Retain) (a b : Envelope) (x : ℝ) :
    (retention.run (a.union b)).eval x =
      min ((retention.run a).eval x) ((retention.run b).eval x) := by
  cases retention with
  | identity => exact Envelope.eval_union a b x
  | spring k hk => exact Envelope.eval_retain_union a b k hk x

end Retain

/-- One edge of the path, with the parent unary and all off-path messages in the side term. -/
structure Step where
  side : Envelope
  retention : Retain
  reset : ℚ

namespace Step

/-- Apply the edge with its stored reset and add the parent's side term. -/
def run (step : Step) (child : Envelope) : Envelope :=
  step.side.add ((Envelope.singleton (.constant step.reset)).union (step.retention.run child))

def keep (step : Step) (child : Envelope) : Envelope :=
  step.side.add (step.retention.run child)

/-- The parent side term with the reset charge of the deleted edge inserted. -/
def forcedReset (step : Step) : Envelope :=
  step.side.add (Envelope.singleton (.constant step.reset))

/-- If the child has been deleted, substitute this edge's reset. Otherwise apply the
ordinary step with the original reset and the truncated child response. -/
def truncated (step : Step) (child : Option Envelope) : Envelope :=
  match child with
  | none => step.forcedReset
  | some excluded => step.run excluded

theorem eval_run (step : Step) (child : Envelope) (x : ℝ) :
    (step.run child).eval x =
      step.side.eval x + min (step.reset : ℝ) ((step.retention.run child).eval x) := by
  simp only [run, Envelope.eval_add, Envelope.eval_union, Envelope.eval_singleton,
    Response.eval_constant]

theorem eval_run_congr (step : Step) {a b : Envelope}
    (same : ∀ x : ℝ, a.eval x = b.eval x) (x : ℝ) :
    (step.run a).eval x = (step.run b).eval x := by
  simp only [eval_run, step.retention.eval_congr same x]

end Step

/-- The steps are listed from the root to the tip, so the tip is evaluated first. -/
def full : List Step → Envelope → Envelope
  | [], tip => tip
  | step :: steps, tip => step.run (full steps tip)

/-- The response of the class in which every path edge retains. -/
def allRetained : List Step → Envelope → Envelope
  | [], tip => tip
  | step :: steps, tip => step.keep (allRetained steps tip)

/-- The response after deleting the tip, which exists precisely when a path edge
can reset. Its construction needs only the stored steps. -/
def someReset : List Step → Option Envelope
  | [] => none
  | step :: steps => some (step.truncated (someReset steps))

/-- Truncate by forcing the final reset and running the prefix with its stored resets. -/
theorem someReset_append_last (steps : List Step) (last : Step) :
    someReset (steps ++ [last]) = some (full steps last.forcedReset) := by
  induction steps with
  | nil => rfl
  | cons step steps ih =>
    simp only [List.cons_append, someReset, ih, Step.truncated, full]

private def withReset (kept : Envelope) (excluded : Option Envelope) : Envelope :=
  match excluded with
  | none => kept
  | some cut => cut.union kept

private theorem Step.eval_run_split (step : Step) (kept : Envelope)
    (excluded : Option Envelope) (x : ℝ) :
    (step.run (withReset kept excluded)).eval x =
      ((step.truncated excluded).union (step.keep kept)).eval x := by
  cases excluded with
  | none =>
    simp only [withReset, Step.truncated, Step.eval_run, Step.forcedReset, Step.keep,
      Envelope.eval_union, Envelope.eval_add, Envelope.eval_singleton, Response.eval_constant,
      add_min]
  | some cut =>
    simp only [withReset, Step.truncated, Step.eval_run, Step.keep, Envelope.eval_union,
      Envelope.eval_add, Retain.eval_union, add_min, min_assoc]

private theorem eval_full_split (path : List Step) (tip : Envelope) :
    ∀ x : ℝ, (full path tip).eval x = (withReset (allRetained path tip) (someReset path)).eval x := by
  induction path with
  | nil => intro x; rfl
  | cons step steps ih =>
    intro x
    change (step.run (full steps tip)).eval x =
      ((step.truncated (someReset steps)).union (step.keep (allRetained steps tip))).eval x
    exact (step.eval_run_congr ih x).trans
      (Step.eval_run_split step (allRetained steps tip) (someReset steps) x)

/-- The full response is the pointwise minimum of the excluded and all-retained classes.
When the tip is the root, the all-retained response is the only class. -/
theorem eval_full (path : List Step) (tip : Envelope) (x : ℝ) :
    (full path tip).eval x =
      match someReset path with
      | none => (allRetained path tip).eval x
      | some excluded => min (excluded.eval x) ((allRetained path tip).eval x) := by
  rw [eval_full_split path tip x]
  cases someReset path with
  | none => rfl
  | some excluded => exact Envelope.eval_union excluded (allRetained path tip) x

theorem eval_full_append_last (steps : List Step) (last : Step) (tip : Envelope) (x : ℝ) :
    (full (steps ++ [last]) tip).eval x =
      min ((full steps last.forcedReset).eval x) ((allRetained (steps ++ [last]) tip).eval x) := by
  simpa only [someReset_append_last] using eval_full (steps ++ [last]) tip x

-- The original upstream reset uses the lower step with its tip still attached.
-- Recomputing that reset after deleting the tip changes the excluded response.
example :
    let zero := Envelope.singleton (.constant 0)
    let unitSpring := Retain.spring 1 (by decide)
    let lower : Step := ⟨.singleton (.quadratic 1 0 0 (by decide)), unitSpring, 1⟩
    let root : Step := ⟨zero, unitSpring, 1 + (lower.run zero).minimum⟩
    let recomputed : Step := { root with reset := 1 + lower.forcedReset.minimum }
    root.reset = 1 ∧ recomputed.reset = 2 ∧
      (someReset [root, lower]).map (fun env => env.eval (1 : ℚ)) = some 1 ∧
      (someReset [recomputed, lower]).map (fun env => env.eval (1 : ℚ)) = some (5 / 4) := by
  decide +kernel

end Max.CollectiveFracture.FrozenPath
