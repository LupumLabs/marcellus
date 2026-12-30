import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellMoment
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetLagrange

/-! # Detecting a nonzero projected mass and controlling the remaining orders

The largest of the first s scaled moments controls the whole sequence,
where s counts nonzero masses. A product of source gaps witnesses its
positivity but does not occur in the recurrence bound.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellPeak

open Electrostatics Finset BranchJetShell BranchJetShellMoment SplitScale Doubling

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {R B : ℝ} {j : ℕ}

theorem high (j : ℕ) : |factor j| ≤ (j:ℝ)+1 := by
  induction j with
  | zero => norm_num [factor,HeightAdaptiveOrder.poly]
  | succ j ih =>
    rw [step,abs_mul,abs_div,abs_neg,abs_of_pos (by positivity),abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
    push_cast
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem exists_peak (live : (support p q x).Nonempty) (rp : 0 < R) :
    ∃ j < (support p q x).card, 0 < |moment p q x R j| ∧
      ∀ k < (support p q x).card, |moment p q x R k| ≤ |moment p q x R j| := by
  obtain ⟨a,ha⟩ := live
  obtain ⟨i,hi,hit⟩ := BranchJetLagrange.detect (fun b => b*R^2) (mass p q x) ha
  have gain : 0 < |mass p q x a| * ∏ b ∈ (support p q x).erase a, |a*R^2-b*R^2| := by
    refine mul_pos (abs_pos.mpr (mem_filter.mp ha).2) (prod_pos fun b hb => ?_)
    rw [← sub_mul]
    exact abs_pos.mpr (mul_ne_zero (sub_ne_zero.mpr (mem_erase.mp hb).1.symm) (by positivity))
  have nz : 0 < |moment p q x R i| := by
    apply pos_of_mul_pos_right (gain.trans_le hit)
    exact prod_nonneg fun _ _ => by positivity
  obtain ⟨j,hj,best⟩ := exists_max_image (range (support p q x).card)
    (fun k => |moment p q x R k|) ⟨i,mem_range.mpr hi⟩
  exact ⟨j,mem_range.mp hj,nz.trans_le (best i (mem_range.mpr hi)),
    fun k hk => best k (mem_range.mpr hk)⟩

variable [NeZero n]

theorem recurrence (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (R : ℝ) :
    Recurrence (R^2/gap p x^2) (support p q x).card
      (fun j => (moment p q x R j : ℂ)) := by
  have bound (a) (ha : a ∈ support p q x) : ‖((a*R^2:ℝ):ℂ)‖ ≤ R^2/gap p x^2 := by
    rw [Complex.norm_of_nonneg (mul_nonneg (nonneg ha) (sq_nonneg _))]
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    rw [node,inv_mul_eq_div]
    have := gap_pos off
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ this.le (nearest p x i) 2)
  simpa only [one_mul,moment,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow] using
    Recurrence.sum (m := 1) (support p q x)
      (a := fun a j => (mass p q x a : ℂ) * ((a*R^2:ℝ):ℂ)^j)
      (fun a ha => Recurrence.power _ (bound a ha))

theorem tail (off : ∀ i, x ≠ p i) (bp : 0 ≤ B)
    (room : 8*(support p q x).card*R^2 ≤ gap p x^2)
    (initial : ∀ k < (support p q x).card, |moment p q x R k| ≤ B) (j : ℕ) :
    |moment p q x R j| ≤ B * (1/4)^(j+1-(support p q x).card) := by
  have gp := gap_pos off
  have small : 2*(support p q x).card * (R^2/gap p x^2) ≤ (1:ℝ)/4 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [room]
  have h := HeightAdaptiveRecurrence.decay (recurrence off q R)
    (by positivity) (by norm_num) (by norm_num) bp small
    (fun k hk => by simpa [Real.norm_eq_abs] using initial k hk) j
  simpa only [Complex.norm_real,Real.norm_eq_abs] using h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellPeak
