import Max.BackwardEuler.GuardFaceEuler

/-! # Zero-loss control for the guard-face Euler transfer -/

namespace Max.GuardFaceEuler.Controls

set_option autoImplicit false

open LossRelative
open RemeshingProjectionPowers (drop)
open RemeshingQuadraticEnvelope.GuardFaceControls (fixedDirection)
open scoped Matrix NNReal

/-- Two positive Euler steps in the second mode fix its nonzero kernel vector,
with a zero-duration visit to the first mode. The comparison transfers zero loss to the flow. -/
theorem second_kernel_word_zero_loss :
    let w : List Block := [(1, 1), (0, 0), (1, 2)]
    let x : State := WithLp.toLp 2 (fun j => (fixedDirection 1 j : ℝ))
    x ≠ 0 ∧ wordMap exactStep w x = x ∧ wordMap eulerStep w x = x ∧
      drop (wordMap exactStep w) x = 0 ∧ drop (wordMap eulerStep w) x = 0 := by
  let w : List Block := [(1, 1), (0, 0), (1, 2)]
  let x : State := WithLp.toLp 2 (fun j => (fixedDirection 1 j : ℝ))
  change x ≠ 0 ∧ wordMap exactStep w x = x ∧ wordMap eulerStep w x = x ∧
    drop (wordMap exactStep w) x = 0 ∧ drop (wordMap eulerStep w) x = 0
  have hnonzero : x ≠ 0 := by
    intro h
    have hcoord := congrArg (fun y : State => y.ofLp 0) h
    norm_num [x, fixedDirection] at hcoord
  have hker : (lossMatrix 1).toEuclideanLin x = 0 :=
    WithLp.ofLp_injective 2 (lossMatrix_mulVec_fixedDirection 1)
  have fixed (h : ℝ≥0) : eulerStep (1, h) x = x :=
    implicitEuler_fixed_of_mem_kernel (lossMatrix_psd 1) h hker
  have atZero : eulerStep (0, 0) x = x := by simp [eulerStep]
  have heu : wordMap eulerStep w x = x := by
    simp [w, wordMap, fixed, atZero]
  have hw : ∀ k ∈ w, k.2 ≤ (2 : ℝ≥0) := by
    intro k hk
    simp [w] at hk
    rcases hk with rfl | rfl | rfl <;> norm_num
  have hzero : drop (wordMap eulerStep w) x = 0 := by simp [drop, heu]
  have hex := (word_eq_of_zero_loss 2 w hw (Or.inr hzero)).trans heu
  exact ⟨hnonzero, hex, heu, by simp [drop, hex], hzero⟩

/-- info: 'Max.GuardFaceEuler.Controls.second_kernel_word_zero_loss' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms second_kernel_word_zero_loss

end Max.GuardFaceEuler.Controls
