import Max.Hypotheses.PolyMax.Challenge.Concentration
import Max.Hypotheses.PolyMax.Sheet.Reference.Count

/-! # An unrestricted square-root saving over the cubic times the sheet count

The absolute constant is deliberately generous. The earlier orthant
estimate gives smaller numbers throughout the range of practical sizes.
-/

namespace Max.Hypotheses.PolyMax.Challenge

open Sheet

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {C : ℝ}

/-- Apply any admissible reference construction at a regular maximum. -/
theorem reference_concentration (hc : 1 ≤ C) (weights : Packing.Weights C)
    (blocks : Packing.Blocks (2*C) L) (hn : L ≤ n) (span : 4 ≤ n) :
    maxCount n + (n+1) ≤ L * Monic.K L * 2^n * n^2 * (n.sqrt+1) := by
  let j : Fin n := ⟨0,by omega⟩
  obtain ⟨cert,pass,gp,_,mass,_⟩ := maxCount_certified 0 j.pos
  obtain ⟨x,inj,roots⟩ := pass.roots
  simpa only [Fintype.card_fin] using Reference.physical hc weights blocks hn
    gp.injective gp.active (gp.position.span span) mass j inj roots

private def parts : ℕ := 4 * 10^27

private theorem large_squareRoot (hn : 16 * parts ≤ n) :
    maxCount n + (n+1) ≤ 10^155 * 2^n * n^2 * (n.sqrt+1) := by
  let C := 16 * Packing.capacity * 2 ^ 16 * 25
  have hc : 1 ≤ C := by norm_num [C,Packing.capacity]
  have big : Packing.budget * (2*C) + 1 < (parts : ℝ) := by
    norm_num [Packing.budget,C,Packing.capacity,parts]
  have blocks := Packing.blocks_of_lt (by linarith : 1 ≤ 2*C) big
  have span : 4 ≤ n := le_trans (by decide : 4 ≤ 16 * parts) hn
  have cost : 16 * parts * Monic.K (16 * parts) ≤ 10^155 := by decide
  exact (reference_concentration hc Packing.weights_explicit blocks hn span).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cost)))

/-- A single constant works for every number of distinct sites and arbitrary
nonzero signed strengths. The exponential factor is still 2^n. -/
theorem squareRoot_concentration (hn : 0 < n) :
    maxCount n ≤ 10^155 * 2^n * n^2 * (n.sqrt+1) := by
  by_cases big : 16 * parts ≤ n
  · exact (Nat.le_add_right _ _).trans (large_squareRoot big)
  have cost : 12 * (Sheet.Orthant.order n + 2) ≤ 10^155 := by
    have le := Nat.log_le_self 2 n
    unfold Sheet.Orthant.order
    unfold parts at big
    omega
  refine (concentration_bound hn).trans ?_
  rw [mul_right_comm, mul_right_comm _ (n^2), mul_right_comm 12]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cost))

theorem squareRoot_isolated : IsolatedBound (fun n => 10^155 * 2^n * n^2 * (n.sqrt+1)) :=
  (bound_iff_isolated _).mp ((bound_iff_maxCount _).mpr fun _ hn => squareRoot_concentration hn)

end
end Max.Hypotheses.PolyMax.Challenge
