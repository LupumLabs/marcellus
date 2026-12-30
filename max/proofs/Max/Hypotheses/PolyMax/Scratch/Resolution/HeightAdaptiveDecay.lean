import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptivePower

/-! # All axial derivatives from the first n

If n source sites are at distances at least g, the first n Taylor
coefficients of the longitudinal field at scale t control all the rest.
Use w = 2nt/g ≤ 1. If the first n are bounded by M uniformly over real
unit directions, the coefficient of order k ≥ n is at most
2(k+1)·w^(k+1−n)·M. There is no separation, genericity, regularity,
height or sign assumption on the sites. At equilibrium the order zero
coefficient vanishes.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDecay

open Electrostatics HeightAdaptivePower HeightAdaptiveExtract SplitScale

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space} {t w M ρ : ℝ}

def Initial (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (t M : ℝ) : Prop :=
  ∀ k < n, ∀ e : Space, ‖e‖ = 1 → |coefficient p q x t k e| ≤ M

theorem start (off : ∀ i, x ≠ p i) (h : Initial p q x t M)
    {z : NullDirection} (hz : ‖z.u‖ = 1) (k : ℕ) (early : k < n) :
    ‖power p q x t z k‖ ≤ 2*M := by
  apply extract hz (Nat.succ_pos _)
  intro e he
  rw [← magnitude off he]
  exact h k early e he

theorem decay (off : ∀ i, x ≠ p i) (tp : 0 ≤ t) (rp : 0 ≤ ρ)
    (far : ∀ i, t ≤ ρ * dist x (p i)) (mp : 0 ≤ M) (h : Initial p q x t M)
    (wp : 0 < w) (hw : w ≤ 1) (size : 2*n*ρ ≤ w)
    (k : ℕ) (one : ‖e‖ = 1) :
    |coefficient p q x t k e| ≤ 2*((k:ℝ)+1)*w^(k+1-n)*M := by
  have null (z : NullDirection) (hz : ‖z.u‖ = 1) :
      ‖power p q x t z k‖ ≤ (2*M)*w^(k+1-n) :=
    HeightAdaptiveRecurrence.decay (recurrence off tp far q hz) rp wp hw
      (by positivity) size (start off h hz) k
  have le := HeightAdaptiveMean.restore (unit off) null one
  rw [magnitude off one,Nat.cast_succ]
  exact (mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by ring)

variable [NeZero n]

theorem adapted (off : ∀ i, x ≠ p i) (tp : 0 < t) (mp : 0 ≤ M) (h : Initial p q x t M)
    (room : 2*n*t ≤ gap p x) (k : ℕ) (one : ‖e‖ = 1) :
    |coefficient p q x t k e| ≤ 2*((k:ℝ)+1)*(2*n*t/gap p x)^(k+1-n)*M := by
  have gp := gap_pos off
  have hn := NeZero.pos n
  have far (i) : t ≤ (t/gap p x)*dist x (p i) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ gp]
    exact mul_le_mul_of_nonneg_left (nearest p x i) tp.le
  exact decay off tp.le (by positivity) far mp h (by positivity) ((div_le_one gp).mpr room)
    (by rw [mul_div_assoc]) k one

theorem equilibrium (root : Equilibrium p q x) (tp : 0 < t) (mp : 0 ≤ M)
    (h : ∀ k : ℕ, 0 < k → k < n → ∀ e : Space, ‖e‖ = 1 → |coefficient p q x t k e| ≤ M)
    (room : 2*n*t ≤ gap p x) (k : ℕ) (one : ‖e‖ = 1) :
    |coefficient p q x t k e| ≤ 2*((k:ℝ)+1)*(2*n*t/gap p x)^(k+1-n)*M := by
  refine adapted root.1 tp mp ?_ room k one
  intro j early v hv
  rcases Nat.eq_zero_or_pos j with zero|pos
  · subst j
    simpa only [coefficient,iteratedDeriv_zero,HeightAdaptiveAxial.curve,
      zero_smul,add_zero,root.2,inner_zero_left,mul_zero,abs_zero] using mp
  exact h j pos early v hv

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDecay
