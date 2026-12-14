import Max.Remeshing.RemeshingQuadraticEnvelopeReplay

/-! # Rational factor synthesis on prescribed kernel directions

The producer enforces the kernel equations on the original residual. Replay
independently reconstructs that residual from the submitted forms and rates.
-/

namespace Max.RemeshingQuadraticEnvelope

set_option autoImplicit false

open Matrix
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def eliminateRow (state : Form ι × PsdFactor ι) (i : ι) :
    Option (Form ι × PsdFactor ι) :=
  let (remaining, factor) := state
  let pivot := remaining i i
  if 0 < pivot then
    let row := fun j => remaining i j / pivot
    let next := remaining - pivot • vecMulVec row row
    some (next, ⟨Function.update factor.weights i pivot, Function.update factor.rows i row⟩)
  else if remaining i = 0 then some state
  else none

/-- Require the exact null equations before eliminating. A zero pivot permits
only a zero row. The emitted factor is subject to independent replay. -/
def synthesizePsdOn (order : List ι) (kernel : List (ι → ℚ)) (a : Form ι) :
    Option (PsdFactor ι) := do
  if kernel.all (fun v => decide (a *ᵥ v = 0)) then
    let (remaining, factor) ← order.foldlM eliminateRow (a, ⟨0, 0⟩)
    if remaining = 0 then some factor else none
  else none

theorem annihilates_of_synthesizePsdOn {order : List ι} {kernel : List (ι → ℚ)}
    {a : Form ι} {factor : PsdFactor ι} (h : synthesizePsdOn order kernel a = some factor)
    {v : ι → ℚ} (hv : v ∈ kernel) : a *ᵥ v = 0 := by
  unfold synthesizePsdOn at h
  split at h
  · rename_i he
    exact of_decide_eq_true (List.all_eq_true.mp he v hv)
  · contradiction

end Max.RemeshingQuadraticEnvelope
