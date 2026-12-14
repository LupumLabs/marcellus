import Navier.Arithmetic.IntegerGramReserve

/-! Recover unused rounding allowance on proved zeros, retaining every Gram residual. -/

namespace Navier.Arithmetic.IntegerGram

set_option autoImplicit false

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {unit reserve error : ℤ} {scale : ℝ} {A : ι → ι → ℝ} {M : ι → ι → ℤ} {Z : ι → κ → ℤ}

private theorem zero_word {m : ℤ} (small : error < unit)
    (h : |(unit : ℝ) * (m : ℝ)| ≤ (error : ℝ)) : m = 0 := by
  have bound : |unit * m| ≤ error := Int.cast_le (R := ℝ) |>.mp (by
    rw [Int.cast_abs, Int.cast_mul]
    exact h)
  by_contra ne
  have pos := (abs_nonneg _).trans_lt (bound.trans_lt small)
  rw [abs_mul, abs_of_pos pos] at bound
  exact (bound.trans_lt small).not_ge (le_mul_of_one_le_right pos.le (Int.one_le_abs ne))

/-- Each exact zero refunds one rounding allowance. The integer row check
still pays the full absolute residual there, including any factor fill-in.
The sets of zeros need only be subsets of the true zero sets. -/
theorem lower_of_zeros (zeros : ι → Finset ι) (vanish : ∀ i, ∀ j ∈ zeros i, A i j = 0)
    (small : error < unit) (symm : ∀ i j, A i j = A j i)
    (rounding : ∀ i j, |scale * A i j - (unit : ℝ) * (M i j : ℝ)| ≤ (error : ℝ))
    (budget : ∀ i, charge unit reserve error M Z i ≤ reserve) (x : ι → ℝ) :
    (∑ i, ((zeros i).card : ℝ) * (error : ℝ) * x i ^ 2) ≤
      scale * ∑ i, ∑ j, A i j * x i * x j := by
  let E := fun i j => error - (if j ∈ zeros i then error else 0)
  have tighter (i j : ι) : |scale * A i j - (unit : ℝ) * (M i j : ℝ)| ≤ (E i j : ℝ) := by
    by_cases hz : j ∈ zeros i
    · have hm : M i j = 0 := zero_word small (by
        simpa only [vanish i j hz, mul_zero, zero_sub, abs_neg] using rounding i j)
      simp [E, hz, vanish i j hz, hm]
    · simpa only [E, if_neg hz, sub_zero] using rounding i j
  have refund (i : ι) : margin unit M Z E i =
      margin unit M Z (fun _ _ => error) i + ((zeros i).card : ℤ) * error := by
    have term (a : ℤ) (j : ι) : a - E i j = a - error + (if j ∈ zeros i then error else 0) := by
      unfold E
      ring
    simp only [margin, term, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
  refine le_trans ?_ (lower_bound Z symm tighter x)
  refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have nonneg := (sub_nonneg.mpr (budget i)).trans
    (reserve_sub_charge_le_margin unit reserve error M Z i)
  rw [refund, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  apply le_add_of_nonneg_left
  simpa only [Int.cast_zero] using Int.cast_le (R := ℝ) |>.mpr nonneg

end Navier.Arithmetic.IntegerGram

/-- info: 'Navier.Arithmetic.IntegerGram.lower_of_zeros' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.IntegerGram.lower_of_zeros
