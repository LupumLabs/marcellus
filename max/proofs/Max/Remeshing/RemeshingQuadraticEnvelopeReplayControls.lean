import Max.Remeshing.RemeshingQuadraticEnvelopeReplay

/-! # Controls for word coverage and convex mixture comparisons -/

namespace Max.RemeshingQuadraticEnvelope.Controls

set_option autoImplicit false

open Matrix
open scoped Matrix

section Coverage

private def model : Model Unit Unit Bool Unit where
  gram := 1
  load _ := 1
  step b := if b then 0 else 1
  source _ := ()
  label _ := false
  target _ := ()
  start := ()
  accepting _ := true
  budget := 0

private def zeroFactor : PsdFactor (Unit ⊕ Unit) := ⟨0, 0⟩

private def identityRow : Mixture Unit (Unit ⊕ Unit) := ⟨fun _ => 1, zeroFactor⟩

private def certificate : Certificate Unit Unit Unit Unit where
  piece _ _ := fromBlocks 1 1 1 0
  jump _ _ := identityRow
  cap _ := zeroFactor
  terminal _ := identityRow

/-- The accepted identity certificate has zero residuals in all three comparisons. -/
theorem zero_residuals_accepted : check model certificate = true := by decide +kernel

/-- Adding the reset to the declared graph invalidates the same certificate. -/
theorem changed_edge_rejected :
    check { model with label := fun _ => true } certificate = false := by decide +kernel

/-- The checked graph omits a letter that would violate the claimed bound. -/
theorem uncovered_word_violates :
    ¬ RemeshingProjectionNested.Accepts model.edge (fun n => model.accepting n = true) () [true] ∧
      ∃ x : Unit → ℝ, 0 < (model.read (run model.apply [true] x) - model.read x) ^ 2 := by
  constructor
  · rintro ⟨_, ⟨_, -, h, -⟩, -⟩
    cases h
  · exact ⟨fun _ => 1, by norm_num [Model.apply, Model.read, model, run, dotProduct, mulVec]⟩

end Coverage

section Mixture

private noncomputable def piece (i : Fin 4) (x : ℝ × ℝ) : ℝ :=
  ![x.1 ^ 2 - x.2 ^ 2, x.2 ^ 2 - x.1 ^ 2, 2 * x.1 * x.2, -(2 * x.1 * x.2)] i -
    (x.1 ^ 2 + x.2 ^ 2) / 2

/-- Four rational quadratics dominate zero pointwise. -/
theorem sector_comparison (x : ℝ × ℝ) : ∃ i, 0 ≤ piece i x := by
  by_contra! h
  let s := x.1 ^ 2 + x.2 ^ 2
  let a := x.1 ^ 2 - x.2 ^ 2
  let b := 2 * x.1 * x.2
  have h0 : a - s / 2 < 0 := h 0
  have h1 : -a - s / 2 < 0 := by
    have h1 := h 1
    change x.2 ^ 2 - x.1 ^ 2 - s / 2 < 0 at h1
    simpa only [a, neg_sub] using h1
  have h2 : b - s / 2 < 0 := h 2
  have h3 : -b - s / 2 < 0 := h 3
  have ha : 0 < (s / 2 - a) * (s / 2 + a) := mul_pos (by linarith) (by linarith)
  have hb : 0 < (s / 2 - b) * (s / 2 + b) := mul_pos (by linarith) (by linarith)
  have hs : s ^ 2 = a ^ 2 + b ^ 2 := by dsimp only [s, a, b]; ring
  nlinarith only [ha, hb, hs, sq_nonneg s]

/-- Every constant convex mixture has negative trace, so none dominates zero. -/
theorem no_mixture : ¬ Nonempty (ConvexRow piece (fun _ => 0)) := by
  rintro ⟨row⟩
  have h10 := row.identity (1, 0)
  have h01 := row.identity (0, 1)
  have hsum := row.sum_weight
  norm_num [piece, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three] at h10 h01 hsum
  linarith only [h10, h01, hsum, row.slack_nonneg (1, 0), row.slack_nonneg (0, 1)]

end Mixture

end Max.RemeshingQuadraticEnvelope.Controls
