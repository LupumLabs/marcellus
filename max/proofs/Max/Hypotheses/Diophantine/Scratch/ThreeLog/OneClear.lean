import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneGrid

/-! # Rational denominator compensation

The same column box bounds all selected exponents. Multiplying row (k,l)
by the Ql-th powers of both denominators produces an integer matrix. Each
base contributes at most its height to the Q-th power before the l-th
power is taken, including for bases less than one.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneClear

open OneZero OneGrid

set_option autoImplicit false
noncomputable section

def height (α : ℚ) : ℕ := max α.num.natAbs α.den

def compensated (α : ℚ) (Q j : ℕ) : ℤ := α.num ^ j * (α.den : ℤ) ^ (Q - j)

def factor (α β : ℚ) (Q l : ℕ) : ℤ := ((α.den : ℤ) ^ Q * (β.den : ℤ) ^ Q) ^ l

variable {K L q Q j : ℕ} {b : Pair} {α β : ℚ}

def integerEntry (b : Pair) (α β : ℚ) (Q : ℕ) (r : Row K L) (j : Index) : ℤ :=
  coord b j ^ r.2.val * (compensated α Q j.1 * compensated β Q j.2) ^ r.1.val

def matrix (b : Pair) (α β : ℚ) (e : Selection K L q) : Matrix (Row K L) (Row K L) ℤ :=
  Matrix.of fun r i => integerEntry b α β (q + L) r (index (e i))

theorem height_pos (α : ℚ) : 0 < height α := lt_of_lt_of_le α.den_pos (le_max_right _ _)

theorem limits (i : Box L q) : (index i).1 ≤ q + L ∧ (index i).2 ≤ q + L := by
  simp only [index]
  omega

theorem factor_pos (α β : ℚ) (Q l : ℕ) : 0 < factor α β Q l := by
  have := α.den_pos
  have := β.den_pos
  unfold factor
  positivity

theorem cast (α : ℚ) (h : j ≤ Q) :
    (compensated α Q j : ℚ) = (α.den : ℚ) ^ Q * α ^ j := by
  rw [compensated, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_natCast]
  calc
    _ = ((α.den : ℚ) ^ j * α ^ j) * (α.den : ℚ) ^ (Q - j) := by rw [← mul_pow,
      Rat.den_mul_eq_num]
    _ = _ := by
      rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le h]

theorem bounded (α : ℚ) (h : j ≤ Q) :
    (compensated α Q j).natAbs ≤ height α ^ Q := by
  rw [compensated, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
  have h₁ : α.num.natAbs ≤ height α := le_max_left _ _
  have h₂ : α.den ≤ height α := le_max_right _ _
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left h₁ j) (Nat.pow_le_pow_left h₂ (Q - j))).trans_eq ?_
  rw [← pow_add, Nat.add_sub_of_le h]

theorem entry_cast (b : Pair) (α β : ℚ) (r : Row K L) (i : Box L q) :
    (integerEntry b α β (q + L) r (index i) : ℚ) =
      (factor α β (q + L) r.1.val : ℚ) * entry r (column b α β i) := by
  rw [integerEntry, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_mul,
    cast α (limits i).1, cast β (limits i).2]
  simp only [factor, entry, column, project, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_pow]
  ring

theorem det_cast (b : Pair) (α β : ℚ) (e : Selection K L q) :
    ((matrix b α β e).det : ℚ) =
      (∏ r : Row K L, (factor α β (q + L) r.1.val : ℚ)) * (OneGrid.matrix b α β e).det := by
  let v := fun r : Row K L => (factor α β (q + L) r.1.val : ℚ)
  have eq : (Int.castRingHom ℚ).mapMatrix (matrix b α β e) =
      Matrix.of (fun r i => v r * OneGrid.matrix b α β e r i) := by
    ext r i
    exact entry_cast b α β r (e i)
  change (Int.castRingHom ℚ) (matrix b α β e).det = _
  rw [RingHom.map_det, eq, Matrix.det_mul_column]

/-- A nonzero integral determinant on the asymmetric rectangle. -/
theorem minor (hα : 0 < α) (hβ : 0 < β) (hne : β ≠ 1) (hb : IsCoprime b.1 b.2)
    (large : q ≤ norm b) (size : L * (K - 1) < q * q) :
    ∃ e : Selection K L q, (matrix b α β e).det ≠ 0 := by
  obtain ⟨e, d⟩ := OneGrid.minor hα hβ hne hb large size
  refine ⟨e, fun hz => ?_⟩
  have h := det_cast b α β e
  rw [hz, Int.cast_zero] at h
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr
    fun _ _ => Int.cast_ne_zero.mpr (factor_pos _ _ _ _).ne') d h.symm

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneClear
