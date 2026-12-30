import Max.Hypotheses.PolyMax.Challenge.Envelope
import Max.Hypotheses.PolyMax.ComplexDegree.Counting

/-! # How much does the complex degree count? -/

namespace Max.Hypotheses.PolyMax.Challenge

open Filter Topology Set
open Electrostatics Realization ComplexDegree

set_option autoImplicit false
noncomputable section

/-- Sharp for the full simple complex count. On the real side this
uses only the equality of the counts on opposite sheets. -/
theorem degree_window {n : ℕ} (hn : 0 < n) :
    (n-3)^3 ≤ 96 * maxCount n + 16*n ∧
    16 * maxCount n ≤ 2^n * (n-1) * (9 * (n-1) * (n-2) + 16) := by
  obtain ⟨_,_,hp,hq,le⟩ := attained hn
  exact ⟨(window hn).1,(Nat.mul_le_mul_left 16 le).trans
    (ComplexDegree.worst hp ⟨0,hn⟩ (hq _))⟩

/-- Exact difference from the corrected two-block cubic before dividing by eight. -/
theorem degree_saving (n : ℕ) :
    (n-1) * (9 * (n-1) * (n-2) + 16) + (n-1) * (36*n-24) = Sheet.cubic n := by
  match n with
  | 0 | 1 => decide
  | k+2 =>
    unfold Sheet.cubic
    rw [Nat.add_sub_cancel,show k + 2 - 1 = k+1 by omega,
      show 36 * (k+2) - 24 = 36*k + 48 by omega]
    apply Nat.eq_sub_of_add_eq
    ring

/-- Even after discarding every nonreal position, a uniform polynomial
budget for all signs together is impossible on *every* family of distinct sites.
Here each individual physical count is just n−1. -/
theorem real_lifts_exceed (C d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : Fin n → Space, Function.Injective p →
      ∃ a : Fin n → ℕ, (∀ i, 0 < a i) ∧
        C * n^d < (realFiber p (fun i => (a i : ℝ))).ncard ∧
        ∀ w : Fin n → ℝ, (∀ i, |w i| = a i) →
          {x | Equilibrium p w x}.encard = ((n-1:ℕ) : ℕ∞) ∧
          ∀ x, Equilibrium p w x → Nondegenerate p w x := by
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt d
    (by norm_num : (1:ℝ) < 2)).const_mul (C:ℝ)
  rw [mul_zero] at lim
  filter_upwards [eventually_ge_atTop 2,
    lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn h p hp
  obtain ⟨a,_,pos,_,_,reg⟩ := contrast hp ⟨0,by omega⟩ (universal p) 0
  refine ⟨a,pos,?_,reg⟩
  rw [real_uniform reg]
  change (C:ℝ) * ((n:ℝ)^d / 2^n) < 1 at h
  rw [← mul_div_assoc,div_lt_one (by positivity)] at h
  exact lt_of_lt_of_le (show C * n^d < 2^n by exact_mod_cast h)
    (Nat.le_mul_of_pos_right _ (by omega))

end
end Max.Hypotheses.PolyMax.Challenge
