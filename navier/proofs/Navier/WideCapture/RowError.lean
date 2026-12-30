import Navier.WideCapture.RowChoice

/-! Roundoff in the hardware square-and-add reduction under nearest-even arithmetic. -/

namespace Navier.WideCapture

open Aeneas Aeneas.Std Result WP NavierWideCapture
open Navier.ExactSumCapture
open Navier.SourceProofs.Word (exponent fraction magnitude)
open Navier.ExactRoundCapture (signedBy)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (Correct errorBound spacing spacing_pos)

namespace Row

/-- Hardware arithmetic on the ordinary path. Signs of exact zeros
are immaterial to the real error estimate. -/
def Step (x y : ℝ) : Prop :=
  ∃ (word : U64) (sign : Bool), exponent word < 2047 ∧ Correct x sign word ∧ realValue word = y

private theorem Step.error {x y : ℝ} (h : Step x y) : |y - x| ≤ errorBound x := by
  obtain ⟨w, _, finite, correct, rfl⟩ := h
  exact correct.error finite

private theorem Step.mixed {x y : ℝ} (h : Step x y) :
    |y - x| ≤ |x| / 2^53 + spacing 0 / 2 := by
  have pos := spacing_pos 0
  exact h.error.trans (max_le (le_add_of_nonneg_left (by positivity))
    (le_add_of_nonneg_right (by positivity)))

/-- The relative terms use the actual pre-rounding product and sum.
Charge the difference error once through the difference of squares. -/
def cost (s : ℝ) (j : Jump) (d q : ℝ) :=
  errorBound j.delta * |d + j.delta| + |d^2| / 2^53 + |s + q| / 2^53

inductive Scan : ℝ → List Jump → ℝ → ℝ → Prop
  | done (s : ℝ) : Scan s [] s 0
  | next {s : ℝ} {j : Jump} {xs : List Jump} {d q t out budget : ℝ}
      (subtract : Step j.delta d) (square : Step (d^2) q) (add : Step (s + q) t)
      (rest : Scan t xs out budget) : Scan s (j :: xs) out (cost s j d q + budget)

private theorem local_error {s d q t : ℝ} {j : Jump}
    (subtract : Step j.delta d) (square : Step (d^2) q) (add : Step (s + q) t) :
    |t - (s + j.delta^2)| ≤ cost s j d q + spacing 0 := by
  have product := mul_le_mul_of_nonneg_right subtract.error (abs_nonneg (d + j.delta))
  rw [← abs_mul] at product
  rw [show t - (s + j.delta^2) =
      (t - (s + q)) + (q - d^2) + (d - j.delta) * (d + j.delta) by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add add.mixed square.mixed)) product).trans
  unfold cost
  exact le_of_eq (by ring)

theorem Scan.error {s out budget : ℝ} {xs : List Jump} (h : Scan s xs out budget) :
    |out - (s + exact .squares xs)| ≤ budget + xs.length * spacing 0 := by
  induction h with
  | done => simp [exact]
  | @next s j xs d q t out budget subtract square add _ ih =>
    have localError := local_error subtract square add
    have step : exact .squares (j :: xs) = j.delta^2 + exact .squares xs := rfl
    rw [step, show out - (s + (j.delta^2 + exact .squares xs)) =
      (out - (t + exact .squares xs)) + (t - (s + j.delta^2)) by ring]
    apply (abs_add_le _ _).trans
    apply (add_le_add ih localError).trans
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

theorem ordinary_error {word : U64} {xs : List Jump} {budget : ℝ}
    (count : xs.length ≤ 2^60) (accept : Ordinary word)
    (ops : Scan 0 xs (realValue word) budget) :
    |realValue word - exact .squares xs| ≤ budget + realValue word / 2^53 := by
  have h := ops.error
  rw [zero_add] at h
  exact h.trans (add_le_add le_rfl (accept.allowance xs.length count))

end Row

/-- info: 'Navier.WideCapture.Row.ordinary_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Row.ordinary_error

end
end Navier.WideCapture
