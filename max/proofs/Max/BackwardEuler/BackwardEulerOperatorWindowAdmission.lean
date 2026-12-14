import Max.BackwardEuler.BackwardEulerPointwiseWordAdmission

/-! # Operator-window certificates for a Rust-admitted Euler pair -/

namespace Max.BackwardEulerCoupled

set_option autoImplicit false

/-- A single operator law evaluates to a valid endpoint law at every state. -/
theorem apply_mem_pointwiseTimeHull {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {H : ℝ} {T : Module.End ℝ (EuclideanSpace ℝ ι)}
    (witness : T ∈ totalTimeHull A B H) (x : EuclideanSpace ℝ ι) :
    T x ∈ pointwiseTimeHull A B x H := by
  obtain ⟨K, inst, w, t, hw, mass, support, eq⟩ := mem_totalTimeHull_iff.mp witness
  refine mem_pointwiseTimeHull_of_mixture w t hw mass (fun k _ => support k) ?_
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply] using
    congrArg (fun S : Module.End ℝ (EuclideanSpace ℝ ι) => S x) eq

end Max.BackwardEulerCoupled

namespace Max.BackwardEulerWordCapture

open Aeneas Aeneas.Std Result Matrix
open Max.BackwardEulerCoupled
open MaxBackwardEulerWordSource.euler_word
open scoped InnerProductSpace NNReal

/-- The operator mixture of the same ordered pair supplies the pointwise
certificate needed at the submitted initial state. -/
theorem read_sq_le_of_verify_coupled_pair {w : Word} {out : Admitted}
    (h : verify w = ok (.Ok out)) {A B : LossMatrix (dimension w)} {a b : ℝ≥0}
    (decoded : decodeWord w = [(A, a), (B, b)])
    (psdA : A.PosSemidef) (psdB : B.PosSemidef)
    (g : Coordinates (dimension w)) {H c : ℝ} (hc : 0 ≤ c)
    (witness : eulerPair A B (a, b) ∈ totalTimeHull A B H)
    (exactCap : ∀ t : ℝ≥0 × ℝ≥0, (t.1 : ℝ) + t.2 ≤ H →
      let x := decodeState (dimension w) w.initial
      let z := exactPair A B t x
      ⟪g, z - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖z‖ ^ 2)) :
    let x := decodeState (dimension w) w.initial
    let y := decodeState (dimension w) out.terminal
    ⟪g, y - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖y‖ ^ 2) :=
  read_sq_le_of_verify_pointwise_pair h decoded psdA psdB g hc
    (apply_mem_pointwiseTimeHull witness (decodeState (dimension w) w.initial)) exactCap

/-- info: 'Max.BackwardEulerWordCapture.read_sq_le_of_verify_coupled_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms read_sq_le_of_verify_coupled_pair

end Max.BackwardEulerWordCapture
