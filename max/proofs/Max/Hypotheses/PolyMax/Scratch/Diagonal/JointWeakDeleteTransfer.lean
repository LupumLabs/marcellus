import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFlight
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGain

/-! # A uniform physical error test preserves the named root

Only the endpoint error relative to the old field is measured. It
dominates the two errors on the actual time segment. The resulting
closed ball controls the whole regular continuation, even if other
branches stop or new branches appear elsewhere.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTransfer

open Electrostatics Conditioned Resolution.SplitScale Resolution.SplitGain
open JointWeakDeleteError JointWeakDeleteFlight JointWeakDeleteRoute
open JointWeakDeleteGain JointWeakDeleteSpine JointWeakDeleteTrace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ}
  {δ : ℝ} {x y : Space}

omit [NeZero n] in
theorem scale (t : unitInterval) (z : Space) : ‖t.val • z‖ ≤ ‖z‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.2.1]
  exact mul_le_of_le_one_left (norm_nonneg _) t.2.2

omit [NeZero n] in
theorem change (p : Fin n → Space) (q Q : Fin n → ℝ) (t : unitInterval) (y : Space) :
    field p (w q Q t) y - field p q y = t.val • (field p Q y - field p q y) := by
  rw [w,field_load,travel,add_sub_cancel_left]

omit [NeZero n] in
theorem linear (off : ∀ i, y ≠ p i) (q Q : Fin n → ℝ) (t : unitInterval) (v : Space) :
    fderiv ℝ (field p (w q Q t)) y v - fderiv ℝ (field p q) y v =
      t.val • (fderiv ℝ (field p Q) y v - fderiv ℝ (field p q) y v) := by
  simp only [w,JointWeakDeleteScaling.derivative off,add_apply,
    smul_apply,sub_smul,one_smul,smul_sub]
  abel

theorem errors (off : ∀ i, x ≠ p i) (err : Error p q Q x δ) (t : unitInterval) :
    Error p q (w q Q t) x δ := by
  intro y hy
  obtain ⟨a,b⟩ := err y hy
  rw [change]
  refine ⟨(scale t _).trans a,fun v => ?_⟩
  rw [linear (offsite off hy)]
  exact (scale t _).trans (b v)

theorem guarded (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (gain : Gain p q x L) (dp : 0 < δ) (safe : Safe L δ) (err : Error p q Q x δ) :
    Guarded p q Q x (reach p x L) := by
  have pos := reach_pos root.1 L
  refine ⟨pos,fun _ h => off_near root.1 (by linarith),?_⟩
  intro t y near zero
  have et := errors root.1 err t
  refine ⟨near.lt_of_ne ?_,JointWeakDeleteGain.regular active root.1 gain near dp safe et⟩
  intro e
  have h := boundary active root gain e safe et
  rw [zero,norm_zero] at h
  exact (norm_nonneg _).not_gt h

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTransfer
