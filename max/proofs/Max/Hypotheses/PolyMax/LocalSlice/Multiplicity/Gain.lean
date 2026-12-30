import Max.Hypotheses.PolyMax.LocalSlice.Multiplicity.Cuts

/-! # The gain from annihilating low moments

If a weighted cluster annihilates all moments of degree below `m`, it gains
a factor of the mesh to the power `m` on every monomial. The estimate is
uniform even at arbitrarily high degrees. Each recurrence multiplies the
previous moment by a coordinate of the center, strictly inside the unit disk.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice.Multiple

open Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {z : ι → ℝ × ℝ} {c : ι → ℂ} {M : ℝ}

def Low (z : ι → ℝ × ℝ) (c : ι → ℂ) (m : ℕ) : Prop :=
  ∀ a b, a + b < m → ∑ i, c i * mon a b (z i) = 0

private theorem coord {s t : ℕ} (e : s + t = 1) (z x : ℝ × ℝ) :
    ‖mon s t x‖ ≤ ‖x‖ ∧ ‖mon s t z - mon s t x‖ ≤ ‖z - x‖ := by
  rcases (show s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [mon, Prod.norm_def, ← Complex.ofReal_sub]
  · simp [mon, Prod.norm_def, ← Complex.ofReal_sub]

private theorem recurrence (c : ι → ℂ) (z : ι → ℝ × ℝ) (x : ℝ × ℝ) (a b s t : ℕ) :
    ∑ i, c i * (mon s t (z i) - mon s t x) * mon a b (z i) =
      ∑ i, c i * mon (a + s) (b + t) (z i) - mon s t x * ∑ i, c i * mon a b (z i) := by
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp only [mon, pow_add]; ring

/-- Low-degree annihilation gains a uniform factor `d^m` when the cluster
radius is at most `d` times the margin to the edge of the square. -/
theorem Low.gain {m : ℕ} (hz : Low z c m) (small : ∀ i, ‖z i‖ ≤ 1)
    {x : ℝ × ℝ} {d : ℝ} (hd : 0 ≤ d)
    (near : ∀ i, ‖z i - x‖ ≤ d * (1 - ‖x‖)) :
    Bound z c ((∑ i, ‖c i‖) * d ^ m) := by
  induction m generalizing c with
  | zero =>
    rw [pow_zero, mul_one]
    exact atoms_bound small c
  | succ m ih =>
    intro a b
    induction hn : a + b generalizing a b with
    | zero =>
      rw [hz a b (by omega), norm_zero]
      positivity
    | succ n prev =>
      obtain ⟨a', b', s, t, st, eq, rfl, rfl⟩ :
          ∃ a' b' s t, s + t = 1 ∧ a' + b' = n ∧ a = a' + s ∧ b = b' + t := by
        by_cases ha : 0 < a
        · exact ⟨a - 1, b, 1, 0, by omega⟩
        · exact ⟨a, b - 1, 0, 1, by omega⟩
      let e (i : ι) := c i * (mon s t (z i) - mon s t x)
      have vanish : Low z e m := by
        intro u v huv
        unfold e
        rw [recurrence, hz (u + s) (v + t) (by omega), hz u v (by omega), mul_zero, sub_zero]
      have weight : ∑ i, ‖e i‖ ≤ (∑ i, ‖c i‖) * (d * (1 - ‖x‖)) := by
        rw [sum_mul]
        refine sum_le_sum fun i _ => ?_
        unfold e
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((coord st _ _).2.trans (near i)) (norm_nonneg _)
      have lower := ih vanish a' b'
      unfold e at lower
      rw [recurrence] at lower
      have step := sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans lower)
      have mul := mul_le_mul ((coord st x x).1) (prev a' b' eq) (norm_nonneg _) (norm_nonneg _)
      rw [← norm_mul] at mul
      exact step.trans ((add_le_add (mul_le_mul_of_nonneg_right weight (pow_nonneg hd m)) mul).trans
        (by rw [pow_succ]; exact le_of_eq (by ring)))

end
end Max.Hypotheses.PolyMax.LocalSlice.Multiple
