import Max.Arithmetic.DyadicSlope
import Max.Arithmetic.DyadicBlock

/-!. Transfer the common divisor on natural columns to translated binomial jets. -/

namespace Max.Arithmetic.DyadicJet

open Matrix DyadicBlock DyadicFrontier

set_option autoImplicit false

/-- The coefficient of degree i after translating X in X^x Y^z to the l-th node. -/
def jet (U : ℤ) (i x z : ℕ) (l : Fin 3) : ℤ :=
  (x.choose i : ℤ) * ((9 : ℤ) ^ l.val - 1) ^ (x - i) * (U ^ l.val - 1) ^ z

/-- Translation in the perturbation coordinate uses only order-zero jets, so it places
no coprimality condition on the perturbation. -/
private lemma shift_z {n k : ℕ} {U : ℤ} (h : Bound n (unit 9 U) k) (x z : Index n → ℕ) :
    (2 : ℤ) ^ k ∣ (Matrix.of fun i j : Index n =>
      (x j : ℤ) ^ i.1.val * (((9 : ℤ) ^ i.2.val) ^ x j * (U ^ i.2.val - 1) ^ z j)).det := by
  let w := fun i j : Index n => (x j : ℤ) ^ i.1.val * ((9 : ℤ) ^ i.2.val) ^ x j
  have eq (a : Index n → ℤ) (t : Index n → ℕ) :
      DyadicSlope.jets a (fun _ => 0) w t = Matrix.of fun i j : Index n =>
        (x j : ℤ) ^ i.1.val * (((9 : ℤ) ^ i.2.val) ^ x j * a i ^ t j) := by
    ext i j
    simp [DyadicSlope.jets, w, mul_comm, mul_left_comm]
  have he (u v m : ℕ) : unit 9 U u v ^ m = ((9 : ℤ) ^ m) ^ u * (U ^ m) ^ v := by
    rw [unit, mul_pow, pow_right_comm (9 : ℤ), pow_right_comm U]
  have d : ∀ t, (2 : ℤ) ^ k ∣
      (DyadicSlope.jets (fun i : Index n => U ^ i.2.val) (fun _ => 0) w t).det := by
    intro t
    rw [eq]
    simpa only [he] using h x t
  simpa only [eq, one_mul, sub_eq_add_neg] using
    DyadicSlope.affine _ _ _ 1 (-1) _ d z

private lemma row_factors (n : ℕ) :
    emultiplicity (2 : ℤ) (∏ i : Index n, (i.1.val.factorial : ℤ)) =
      ((3 * factorialSum n : ℕ) : ℕ∞) := by
  have fac : (∑ i : Fin n, ν i.val.factorial) = factorialSum n :=
    Fin.sum_univ_eq_sum_range (fun j => ν j.factorial) n
  rw [Finset.emultiplicity_prod Int.prime_two, Fintype.sum_prod_type_right]
  simp only [depth_nat (Nat.factorial_ne_zero _), ← Nat.cast_sum, fac,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Subtract one from the nodes in both coordinates, then extract a factorial per row.
Each derivative order occurs at all three exponential nodes. -/
theorem transfer {n k : ℕ} {U : ℤ} (h : Bound n (unit 9 U) k) (x z : Index n → ℕ) :
    (2 : ℤ) ^ (k - 3 * factorialSum n) ∣ (Matrix.of fun i j : Index n =>
      jet U i.1.val (x j) (z j) i.2).det := by
  have hc : IsCoprime (2 : ℤ) 9 := ⟨-4, 1, by decide⟩
  have d := DyadicSlope.affine_jets_of_powers
    (fun i : Index n => (9 : ℤ) ^ i.2.val) (fun i => i.1.val)
    (fun i j => (U ^ i.2.val - 1) ^ z j) 1 (-1) ((2 : ℤ) ^ k)
    (fun _ => hc.pow_left.pow_right)
    (fun i m hm => ⟨(⟨m, lt_of_le_of_lt hm i.1.isLt⟩, i.2), rfl, rfl, rfl⟩)
    (fun t => shift_z h t z) x
  rw [← scale_iff (row_factors n), ← det_mul_column]
  simpa only [jet, DyadicSlope.jets, of_apply, one_mul, sub_eq_add_neg,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc] using d

end Max.Arithmetic.DyadicJet
