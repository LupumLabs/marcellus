import Max.Arithmetic.DyadicJetIncomingMatrix

/-! # Weighted interpolation at integer and half-integer nodes -/

namespace Max.Arithmetic.DyadicJetLagrange

open DyadicJetExchange DyadicJetIntegral Finset

set_option autoImplicit false

noncomputable section

variable {m r : ℕ}

/-- The two half-integer starts have c = -k-1 and c = -k. -/
def point (c : ℤ) : Fin m ⊕ Fin r → ℚ :=
  Sum.elim (fun x => (x.val : ℚ)) (fun j => (c : ℚ) + 1/2 + j.val)

def incoming (a : ℕ) : ℚ := -((a : ℚ)+1)

def oldWeight (n : ℕ) (V b : ℤ) (tax : Bool) (i : Fin m ⊕ Fin r) : ℚ :=
  (2 : ℚ) ^ (Sum.elim (fun x : Fin m => 6 * (x.val : ℤ))
    (fun j : Fin r => -6 * (↑(n/2) : ℤ) - 4 + b + V + 6 * j.val +
      if tax = true ∧ j.val = 0 then 1 else 0) i)

def newWeight (V : ℤ) (s : ℕ) (fee : ℕ → ℤ) (a : ℕ) : ℚ :=
  (2 : ℚ) ^ (s + 2 * V - 6 * (↑a + 1 : ℤ) + fee a)

/-- Weighted cardinal polynomial for row i, evaluated at q. -/
def weightRatio (n : ℕ) (V b c : ℤ) (tax : Bool) (q w : ℚ) (i : Fin m ⊕ Fin r) : ℚ :=
  w / oldWeight n V b tax i *
    ∏ j ∈ univ.erase i, ((q - point c j) / (point c i - point c j))

def matrix (n l : ℕ) (V b c : ℤ) (s : ℕ) (tax : Bool) (fee : ℕ → ℤ) :
    Matrix (Rows n V b) (Fin l) ℚ :=
  Matrix.of fun i a => weightRatio n V b c tax (incoming a) (newWeight V s fee a) i

theorem oldWeight_ne_zero (n : ℕ) (V b : ℤ) (tax : Bool) (i : Fin m ⊕ Fin r) :
    oldWeight n V b tax i ≠ 0 :=
  zpow_ne_zero _ (by norm_num)

theorem newWeight_ne_zero (V : ℤ) (s : ℕ) (fee : ℕ → ℤ) (a : ℕ) :
    newWeight V s fee a ≠ 0 :=
  zpow_ne_zero _ (by norm_num)

theorem mixed (z : ℤ) : padicValRat 2 ((z : ℚ) + 1/2) = -1 := by
  obtain ⟨nz, val⟩ := (unit_iff _).mp (units (z : R))
  simp only [Subring.coe_add, Subring.coe_one, Subring.coe_mul, Subring.coe_intCast,
    show ((2 : R) : ℚ) = 2 by rfl] at nz val
  rw [show (z : ℚ) + 1/2 = (1+2*z)/2 by ring, padicValRat.div nz (by norm_num), val, two]
  norm_num

theorem half_sub (x j : ℕ) (c : ℤ) :
    padicValRat 2 ((c : ℚ) + 1/2 + j - x) = -1 := by
  convert mixed (c + j - x) using 2
  push_cast
  ring

theorem incoming_half (a j : ℕ) (c : ℤ) :
    padicValRat 2 (incoming a - ((c : ℚ) + 1/2 + j)) = -1 := by
  rw [← padicValRat.neg]
  convert mixed (c + j + a + 1) using 2
  unfold incoming
  push_cast
  ring

theorem point_injective (c : ℤ) (m r : ℕ) : Function.Injective (point (m := m) (r := r) c) := by
  have ne (x j : ℕ) : (c : ℚ) + 1/2 + j ≠ x := by
    intro eq
    have h := half_sub x j c
    rw [eq, sub_self, padicValRat.zero] at h
    contradiction
  rintro (x|x) (j|j) h <;> simp only [point, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg _ (Fin.ext (Nat.cast_injective (R := ℚ) h))
  · exact (ne _ _ h.symm).elim
  · exact (ne _ _ h).elim
  exact congrArg _ (Fin.ext (Nat.cast_injective (R := ℚ) (add_left_cancel h)))

theorem incoming_ne (c : ℤ) (a : ℕ) (i : Fin m ⊕ Fin r) : incoming a ≠ point c i := by
  cases i with
  | inl x =>
    change -((a : ℚ)+1) ≠ (x.val : ℚ)
    exact ne_of_lt (lt_of_lt_of_le (by exact neg_neg_of_pos (by positivity)) (Nat.cast_nonneg _))
  | inr j =>
    intro h
    have v := incoming_half a j c
    rw [← show incoming a = (c : ℚ) + 1/2 + j.val from h, sub_self, padicValRat.zero] at v
    contradiction

end
end Max.Arithmetic.DyadicJetLagrange
