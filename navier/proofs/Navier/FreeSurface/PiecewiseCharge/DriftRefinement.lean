import Navier.FreeSurface.PiecewiseCharge.DriftHistory

/-! A checked drift cell restricted to a finer cell.

`CellPort p k c a b ε κ g` quantifies its port over every function `e`, not over the solutions
on `[a, b]`, and asks the port inequality at almost every time of `[a, b]` at the constant rate
`κ`. A part `[a', b'] ⊆ [a, b]` carries the restricted measure, so every function inherits the
port there with the same share and rate; only the growth word is read again, as
`exp (κ (b' - a'))` (`CellPort.restrict`). A radius cell of duration `D` inside a certificate
cell then carries the port at the joint word `exp (ρ D)` of its own duration for every `ρ ≥ κ`
(`CellPort.refine`). A premise almost everywhere on a cell restricts the same way
(`ae_restrict_cell`): the slice, profile and word premises of the sharp rows are of this kind. -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftRefinement

open Set Filter MeasureTheory
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeDissipativePort
open Navier.Semantics.DriftLoad Navier.Semantics.DriftRows
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)

set_option autoImplicit false

section Restrict

variable {p : Point} {k : Frequency} {c : ℝ → DriftCoefficients} {a b ε κ g : ℝ}

/-- A premise at almost every time of `[a, b]` holds at almost every time of each part
`[a', b'] ⊆ [a, b]`. -/
theorem ae_restrict_cell {P : ℝ → Prop} {a' b' : ℝ} (left : a ≤ a') (right : b' ≤ b)
    (premise : ∀ᵐ t ∂timeMeasure a b, P t) : ∀ᵐ t ∂timeMeasure a' b', P t :=
  ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc left right) premise

/-- **Restriction.** A checked cell on `[a, b]` is a checked cell on every part `[a', b']` with
the same share and rate and the growth word `exp (κ (b' - a'))`. -/
theorem _root_.Navier.Semantics.DriftRows.CellPort.restrict (cell : CellPort p k c a b ε κ g)
    {a' b' : ℝ} (left : a ≤ a') (right : b' ≤ b) :
    CellPort p k c a' b' ε κ (Real.exp (κ * (b' - a'))) where
  port e := by
    have port := cell.port e
    unfold DissipativePortBound at port ⊢
    exact ae_restrict_cell left right port
  half := cell.half
  rate := cell.rate
  growth s hs t ht _ := by
    rw [intervalIntegral.integral_const, smul_eq_mul, Real.exp_le_exp]
    have within : t - s ≤ b' - a' := by linarith [hs.1, ht.2]
    calc (t - s) * κ ≤ (b' - a') * κ := mul_le_mul_of_nonneg_right within cell.rate
      _ = κ * (b' - a') := mul_comm _ _

/-- **A radius cell inside a certificate cell.** A checked cell on `[a, b]` is a checked cell on
every part `[a', b']` of duration `D` with the same share and rate and the joint growth word
`exp (ρ D)`, for every `ρ ≥ κ`. -/
theorem _root_.Navier.Semantics.DriftRows.CellPort.refine (cell : CellPort p k c a b ε κ g)
    {a' b' D ρ : ℝ} (left : a ≤ a') (right : b' ≤ b) (duration : b' - a' = D)
    (dominated : κ ≤ ρ) : CellPort p k c a' b' ε κ (Real.exp (ρ * D)) :=
  (cell.restrict left right).joint duration dominated

end Restrict

end Navier.FreeSurface.PiecewiseCharge.DriftRefinement

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRefinement.ae_restrict_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRefinement.ae_restrict_cell

/-- info: 'Navier.Semantics.DriftRows.CellPort.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.CellPort.restrict

/-- info: 'Navier.Semantics.DriftRows.CellPort.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.CellPort.refine
