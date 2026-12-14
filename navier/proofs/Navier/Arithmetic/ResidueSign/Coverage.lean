import Navier.Arithmetic.RationalCancellation

/-! A positive gap certifies strict signed coverage by a second bounded
modular equality. The verification arithmetic never needs the target product. -/

namespace Navier.Arithmetic.ResidueSign

open RationalCancellation

set_option autoImplicit false

/-- Sum the bit lengths of the individual moduli. -/
def upperBits (mods : List ℕ) : ℕ := (mods.map fun m => (Nat.log 2 m).succ).sum

private theorem prod_le_pow_upperBits (mods : List ℕ) : mods.prod ≤ 2 ^ upperBits mods := by
  induction mods with
  | nil => simp [upperBits]
  | cons m ms ih =>
    simp only [upperBits, List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide) m).le ih

theorem prod_lt_pow_upperBits {mods : List ℕ} (nonempty : mods ≠ []) :
    mods.prod < 2 ^ upperBits mods := by
  cases mods with
  | nil => exact (nonempty rfl).elim
  | cons m ms =>
    simp only [upperBits, List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact (Nat.mul_le_mul_left m (prod_le_pow_upperBits ms)).trans_lt
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide) m) (by positivity))

/-- All products in the auxiliary comparisons are interpreted in their
local ring. The same two small-width bounds identify the global integers. -/
theorem product_eq_double_bound_add_gap {target aux : List ℕ} {U gap H : ℕ}
    (target_upper : target.prod < 2 ^ H) (candidate_upper : 2 * U + gap < 2 ^ H)
    (aux_pos : ∀ v ∈ aux, 0 < v) (aux_coprime : aux.Pairwise Nat.Coprime)
    (aux_lower : H ≤ lowerBits aux)
    (agree : ∀ v ∈ aux, (target.map fun m : ℕ => (m : ZMod v)).prod = 2 * (U : ZMod v) + gap) :
    target.prod = 2 * U + gap := by
  have divides (v : ℕ) (hv : v ∈ aux) : (v : ℤ) ∣ (target.prod : ℤ) - ((2 * U + gap : ℕ) : ℤ) := by
    have reduced : ((2 * U + gap : ℕ) : ZMod v) = 2 * (U : ZMod v) + gap := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_list_prod, agree v hv, reduced, sub_self]
  have large : 2 ^ H ≤ aux.prod :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) aux_lower).trans (pow_lowerBits_le aux aux_pos)
  have narrow : ((target.prod : ℤ) - ((2 * U + gap : ℕ) : ℤ)).natAbs < 2 ^ H := by omega
  have equal := sub_eq_zero.mp (zero_of_product aux_coprime divides (narrow.trans_le large))
  exact_mod_cast equal

theorem signedCoverage_of_gap {target aux : List ℕ} {U gap H : ℕ}
    (gap_pos : 0 < gap)
    (target_upper : target.prod < 2 ^ H) (candidate_upper : 2 * U + gap < 2 ^ H)
    (aux_pos : ∀ v ∈ aux, 0 < v) (aux_coprime : aux.Pairwise Nat.Coprime)
    (aux_lower : H ≤ lowerBits aux)
    (agree : ∀ v ∈ aux, (target.map fun m : ℕ => (m : ZMod v)).prod = 2 * (U : ZMod v) + gap) :
    2 * U < target.prod := by
  rw [product_eq_double_bound_add_gap target_upper candidate_upper aux_pos aux_coprime aux_lower agree]
  omega

theorem edgeCoverage : 2 * 26 < ([5, 11] : List ℕ).prod ∧
    (2 : ℕ) ^ lowerBits [5, 11] = 32 := by
  refine ⟨?_, by decide⟩
  apply signedCoverage_of_gap (aux := [5, 11, 3]) (gap := 3) (H := 6)
  · decide
  · decide
  · decide
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> decide
  · decide
  · decide
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> decide

end Navier.Arithmetic.ResidueSign
