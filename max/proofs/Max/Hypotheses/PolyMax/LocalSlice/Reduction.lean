import Max.Hypotheses.PolyMax.LocalSlice.Moment

/-! # A finite system of tests controls the entire array

We retain the low rows and a complement to the image of each truncated
Sylvester map. Beyond degree `2*k-1` we use only the last map, which is
surjective, after removing a monomial. Thus the same finite constant works
for a moment of arbitrarily high order.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice

open Polynomial Module Finset

set_option autoImplicit false
noncomputable section

variable {k : ℕ} {A B : ℂ[X]}

abbrev Remainder (k : ℕ) := (i : Fin k) → Submodule ℂ (Row (k + i.val))

abbrev Tests (W : Remainder k) :=
  (i : Fin k) → Dual ℂ (Row i.val) × Dual ℂ (W i)

/-- The normal form data recorded from a moment array. -/
def tests (W : Remainder k) : Moments →ₗ[ℂ] Tests W where
  toFun m i := ((pair i.val 0 0 m).comp (Row i.val).subtype,
    ((pair (k + i.val) 0 0 m).comp (Row _).subtype).comp (W i).subtype)
  map_add' := by intros; funext i; apply Prod.ext <;> ext1 <;> simp
  map_smul' := by intros; funext i; apply Prod.ext <;> ext1 <;> simp

theorem dim_tests {W : Remainder k} (dim : ∀ i, i.val + 1 + finrank ℂ (W i) = k) :
    finrank ℂ (Tests W) = k ^ 2 := by
  unfold Tests
  rw [finrank_pi_fintype]
  trans ∑ _i : Fin k, k
  · refine sum_congr rfl fun i _ => ?_
    rw [finrank_prod, Subspace.dual_finrank_eq, dim_row]
    refine (congrArg (i.val + 1 + ·) (Subspace.dual_finrank_eq (K := ℂ) (V := ↥(W i)))).trans ?_
    exact dim i
  · simp [sq]

private theorem tests_low {W : Remainder k} {m : Moments} (hz : tests W m = 0)
    {u v : ℕ} (low : u + v < k) : m u v = 0 := by
  let i : Fin k := ⟨u + v, low⟩
  let f : Row i.val := ⟨X ^ u, mem_row.mpr (by simp [i])⟩
  have eq : pair (u + v) 0 0 m (X ^ u) = 0 := congrArg (fun z : Tests W => (z i).1 f) hz
  simpa [pair_power (Nat.le_add_right u v)] using eq

private theorem tests_high {W : Remainder k} {m : Moments} (hz : tests W m = 0)
    (dim : ∀ i, i.val + 1 + finrank ℂ (W i) = k)
    {i : Fin k} {a b : ℕ} (hi : a = 0 ∧ b = 0 ∨ i.val + 1 = k) (c : W i) :
    pair (k + i.val) a b m c.val.val = 0 := by
  rcases hi with ⟨rfl, rfl⟩ | top
  · exact congrArg (fun z : Tests W => (z i).2 c) hz
  · have dz : finrank ℂ (W i) = 0 := by have := dim i; omega
    rw [finrank_zero_iff_forall_zero.mp dz c]
    exact map_zero _

private theorem window {u v : ℕ} (pos : 0 < k) (high : k ≤ u + v) :
    ∃ (i : Fin k) (j : Fin (k + i.val + 1)) (a b : ℕ),
      u = a + j.val ∧ v = b + (k + i.val - j.val) ∧ (a = 0 ∧ b = 0 ∨ i.val + 1 = k) := by
  by_cases mid : u + v < k + k
  · exact ⟨⟨u + v - k, by omega⟩, ⟨u, by dsimp; omega⟩, 0, 0, by simp,
      by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩
  let j := min u (k + (k - 1))
  refine ⟨⟨k - 1, by omega⟩, ⟨j, by dsimp [j]; omega⟩, u - j, v - (k + (k - 1) - j),
    ?_, ?_, Or.inr ?_⟩ <;> dsimp [j] <;> omega

/-- If the tests vanish, all moments are bounded by the recurrence error
times one constant depending only on the leading forms. -/
theorem LeadingPair.reduction (h : LeadingPair k A B) :
    ∃ (W : Remainder k) (D : ℝ), finrank ℂ (Tests W) = k ^ 2 ∧ 0 < D ∧
      ∀ (m : Moments) (δ : ℝ), 0 ≤ δ → tests W m = 0 → Error m k A δ → Error m k B δ →
        ∀ u v, ‖m u v‖ ≤ D * δ := by
  choose W dim split using h.complement
  have rep (i : Fin k) (j : Fin (k + i.val + 1)) :
      ∃ p q : Row i.val, ∃ c : W i,
        X ^ j.val = A * p.val + B * q.val + c.val.val :=
    split i ⟨X ^ j.val, mem_row.mpr (by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ j.isLt)⟩
  choose p q c rep using rep
  let sizes (x : Σ i : Fin k, Fin (k + i.val + 1)) :=
    cost x.1.val (p x.1 x.2).val + cost x.1.val (q x.1 x.2).val
  obtain ⟨D, hd⟩ := (Set.finite_range sizes).bddAbove
  have pos : 0 < max D 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨W, max D 1, dim_tests dim, pos, ?_⟩
  intro m δ nonneg hz left right u v
  by_cases low : u + v < k
  · rw [tests_low hz low, norm_zero]
    exact mul_nonneg pos.le nonneg
  obtain ⟨i, j, a, b, rfl, rfl, hi⟩ := window h.pos (not_lt.mp low)
  rw [← pair_power (Nat.le_of_lt_succ j.isLt) a b m, rep, map_add, tests_high hz dim hi, add_zero,
    map_add]
  refine (norm_add_le _ _).trans ((add_le_add (left.mul h.left (p i j) a b)
    (right.mul h.right (q i j) a b)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right ((hd (Set.mem_range_self (f := sizes) ⟨i, j⟩)).trans
    (le_max_left _ _)) nonneg

end
end Max.Hypotheses.PolyMax.LocalSlice
