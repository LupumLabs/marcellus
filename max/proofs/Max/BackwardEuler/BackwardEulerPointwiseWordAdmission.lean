import Max.BackwardEuler.BackwardEulerPointwiseMixture
import Max.BackwardEuler.BackwardEulerWordAdmission

/-! # State-dependent exact windows for a Rust-admitted Euler pair -/

namespace Max.BackwardEulerWordCapture

open Aeneas Aeneas.Std Result Matrix
open Max.BackwardEulerCoupled (exactPair eulerPair pointwiseTimeHull read_sq_le_of_mem_pointwiseTimeHull)
open Max.LossRelative (implicitEuler wordMap)
open MaxBackwardEulerWordSource.euler_word
open scoped InnerProductSpace NNReal

set_option autoImplicit false

/-- A pointwise mixture for the submitted initial state transfers a cap from
the covered total-time window to the terminal state returned by Rust. -/
theorem read_sq_le_of_verify_pointwise_pair {w : Word} {out : Admitted}
    (h : verify w = ok (.Ok out)) {A B : LossMatrix (dimension w)} {a b : ℝ≥0}
    (decoded : decodeWord w = [(A, a), (B, b)])
    (psdA : A.PosSemidef) (psdB : B.PosSemidef)
    (g : Coordinates (dimension w)) {H c : ℝ} (hc : 0 ≤ c)
    (witness : let x := decodeState (dimension w) w.initial
      eulerPair A B (a, b) x ∈ pointwiseTimeHull A B x H)
    (exactCap : ∀ t : ℝ≥0 × ℝ≥0, (t.1 : ℝ) + t.2 ≤ H →
      let x := decodeState (dimension w) w.initial
      let z := exactPair A B t x
      ⟪g, z - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖z‖ ^ 2)) :
    let x := decodeState (dimension w) w.initial
    let y := decodeState (dimension w) out.terminal
    ⟪g, y - x⟫_ℝ ^ 2 ≤ c * (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
  have psd : ∀ L ∈ (decodeWord w).map Prod.fst, L.PosSemidef := by
    rw [decoded]
    intro L member
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact psdA
    · exact psdB
  have terminal := (checked_of_verify h).trace.terminal_eq psd
  change decodeState (dimension w) out.terminal =
    wordMap (fun k : LossMatrix (dimension w) × ℝ≥0 => implicitEuler k.1 k.2)
      (decodeWord w) (decodeState (dimension w) w.initial) at terminal
  rw [decoded] at terminal
  dsimp only
  rw [terminal]
  exact read_sq_le_of_mem_pointwiseTimeHull witness g hc exactCap

/-- info: 'Max.BackwardEulerWordCapture.read_sq_le_of_verify_pointwise_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms read_sq_le_of_verify_pointwise_pair

end Max.BackwardEulerWordCapture
