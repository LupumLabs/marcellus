import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellPeak

/-! # A short recurrence window at the full chart radius

Every node has modulus at most 2⁻³⁴ at the outer complex circle.
For a recurrence of length s this makes the first s+⌊s/16⌋ entries
enough for quarter-rate decay after the window, with unit prefactor.
No restriction on s or on the relative sizes of the masses remains.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellGrowth

open Electrostatics BranchChartLine BranchJetShell BranchJetShellMoment SplitScale Doubling

set_option autoImplicit false
noncomputable section

def window (s : ℕ) := s+s/16

variable {s n M : ℕ} {u : ℕ → ℂ} {B r R : ℝ}

theorem extend (h : Recurrence r s u) (le : r ≤ R) : Recurrence R s u := by
  induction h with
  | zero => exact .zero
  | step z small _ ih => exact .step z (small.trans le) ih

private theorem estimate (sp : 0 < s) {j : ℕ} (late : window s ≤ j) :
    (2:ℝ)^(j+s) * (2^34)^(s-1) * (1/2^34)^j ≤ (1/4)^(j+1-window s) := by
  rw [← pow_mul,← pow_add,div_pow,one_pow,← pow_mul,← mul_div_assoc,mul_one,
    show (4:ℝ) = 2^2 by norm_num,div_pow,one_pow,← pow_mul,div_le_div_iff₀
      (by positivity) (by positivity),one_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  unfold window at *
  omega

theorem decay (h : Recurrence (1/2^34) s u) (sp : 0 < s) (bp : 0 ≤ B)
    (early : ∀ j < window s, ‖u j‖ ≤ B) (j : ℕ) :
    ‖u j‖ ≤ B * (1/4)^(j+1-window s) := by
  rcases lt_or_ge j (window s) with hit|late
  · rw [Nat.sub_eq_zero_of_le hit,pow_zero,mul_one]
    exact early j hit
  have init (i) (hi : i < s) : ‖u i‖ ≤ (2^34)^(s-1)*B*(1/2^34)^i := by
    apply (early i (hi.trans_le (Nat.le_add_right ..))).trans
    have le : ((2:ℝ)^34)^i ≤ (2^34)^(s-1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le bp)
      (by positivity))
    rw [mul_right_comm,← mul_pow]
    norm_num
  apply (h.growth (by positivity) (by positivity) init j).trans
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (estimate sp late) bp)

variable [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {ρ : ℝ}

theorem small (off : ∀ i, x ≠ p i) (rp : 0 < ρ) (fits : ρ ≤ radius p x M) :
    (5*ρ)^2/gap p x^2 ≤ 1/2^34 := by
  have gp := gap_pos off
  have le : 5*ρ * 2^17 ≤ gap p x := by
    rw [radius,reach] at fits
    have a := (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp fits
    rw [le_div_iff₀ (by positivity)] at a
    nlinarith only [a,rp,mul_le_mul_of_nonneg_left
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := M)) rp.le]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show (2:ℝ)^34 = (2^17)^2 by rw [← pow_mul],← mul_pow]
  exact pow_le_pow_left₀ (by positivity) le _

theorem tail (off : ∀ i, x ≠ p i) (live : (support p q x).Nonempty)
    (rp : 0 < ρ) (fits : ρ ≤ radius p x M) (bp : 0 ≤ B)
    (early : ∀ j < window (support p q x).card, |moment p q x (5*ρ) j| ≤ B) (j : ℕ) :
    |moment p q x (5*ρ) j| ≤ B*(1/4)^(j+1-window (support p q x).card) := by
  have h := extend (BranchJetShellPeak.recurrence off q (5*ρ)) (small off rp fits)
  simpa only [Complex.norm_real,Real.norm_eq_abs] using decay h
    (Finset.card_pos.mpr live) bp (fun i hi => by simpa [Real.norm_eq_abs] using early i hi) j

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellGrowth
