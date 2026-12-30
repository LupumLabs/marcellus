import Max.Hypotheses.PolyMax.Doubling.Recurrence

/-! # A recurrence bound at a radius adapted to the number of sites

If every characteristic root has modulus at most ρ and 2nρ ≤ w ≤ 1,
the first n terms control the entire sequence. Each term after that
initial block gains at least one further factor w. This estimate has
no coefficient-size, root-separation or multiplicity loss.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRecurrence

open Doubling

set_option autoImplicit false
noncomputable section

variable {ρ w B : ℝ} {n : ℕ} {u : ℕ → ℂ}

theorem shift (h : Recurrence ρ n u) (s : ℕ) :
    Recurrence ρ n (fun j => u (s+j)) := by
  induction h with
  | zero => exact .zero
  | @step u m z hz _ ih =>
    exact .step z hz ih

theorem next (h : Recurrence ρ n u) (hr : 0 ≤ ρ) (hp : 0 < w) (hb : 0 ≤ B)
    (room : 2*n*ρ ≤ w) (initial : ∀ j < n, ‖u j‖ ≤ B*w^j) :
    w * ‖u n‖ ≤ 2*n*ρ*B*w^n := by
  induction h generalizing B with
  | zero => simp
  | @step u m z hz _ ih =>
    rw [Nat.cast_succ] at room ⊢
    have small : 2*m*ρ ≤ w := by linarith only [room,hr]
    have init (j) (hj : j < m) : ‖diff z u j‖ ≤ (B*(w+ρ))*w^j := by
      apply (norm_sub_le ..).trans
      rw [norm_mul]
      exact (add_le_add (initial _ (Nat.succ_lt_succ hj))
        (mul_le_mul hz (initial _ (by omega)) (norm_nonneg _) hr)).trans_eq
          (by rw [pow_succ]; ring)
    have lower := ih (by positivity) small init
    have upper := mul_le_mul hz (initial m (Nat.lt_succ_self m)) (norm_nonneg _) hr
    rw [show u (m+1) = diff z u m + z*u m by simp [diff]]
    apply (mul_le_mul_of_nonneg_left (norm_add_le ..) hp.le).trans
    rw [norm_mul,pow_succ]
    linarith only [lower,mul_le_mul_of_nonneg_left upper hp.le,
      mul_le_mul_of_nonneg_right small (show 0 ≤ ρ*B*w^m by positivity)]

theorem growth (h : Recurrence ρ n u) (hr : 0 ≤ ρ) (hp : 0 < w) (hb : 0 ≤ B)
    (room : 2*n*ρ ≤ w) (initial : ∀ j < n, ‖u j‖ ≤ B*w^j) (k : ℕ) :
    ‖u k‖ ≤ B*w^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_or_ge k n with early|late
    · exact initial k early
    have eq := Nat.sub_add_cancel late
    have start (j) (hj : j < n) : ‖u (k-n+j)‖ ≤ (B*w^(k-n))*w^j :=
      (ih _ (by omega)).trans_eq (by rw [pow_add,mul_assoc])
    have z := next (shift h (k-n)) hr hp (by positivity) room start
    rw [eq,mul_assoc (2*(n:ℝ)*ρ),mul_assoc B,← pow_add,eq] at z
    exact le_of_mul_le_mul_left (z.trans
      (mul_le_mul_of_nonneg_right room (by positivity))) hp

theorem decay (h : Recurrence ρ n u) (hr : 0 ≤ ρ) (hp : 0 < w) (hw : w ≤ 1)
    (hb : 0 ≤ B) (room : 2*n*ρ ≤ w) (initial : ∀ j < n, ‖u j‖ ≤ B) (k : ℕ) :
    ‖u k‖ ≤ B*w^(k+1-n) := by
  rcases lt_or_ge k n with early|late
  · rw [Nat.sub_eq_zero_of_le early,pow_zero,mul_one]
    exact initial k early
  rcases Nat.eq_zero_or_pos n with zero|pos
  · subst n
    cases h
    simp only [Pi.zero_apply,norm_zero]
    positivity
  have start (j) (hj : j < n) : ‖u j‖ ≤ (B/w^(n-1))*w^j := by
    apply (initial j hj).trans
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hw (by omega)) hb
  apply (growth h hr hp (by positivity) room start k).trans_eq
  rw [div_mul_eq_mul_div,div_eq_iff (by positivity),mul_assoc,← pow_add,
    show k+1-n+(n-1)=k by omega]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRecurrence
