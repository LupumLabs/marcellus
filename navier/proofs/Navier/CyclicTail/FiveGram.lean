import Navier.CyclicTail.FivePacked
import Navier.CyclicTail.FiveEntry
import Navier.CyclicTail.FiveIndex

/-! Lift the lower triangular residual checks to the full corrected form. -/

namespace Navier.CyclicTail.Lattice.Five

set_option autoImplicit false

def checkRow (codes : ℕ) (raw : ℕ → ℕ) (i : ℕ) : Bool :=
  (List.range (i + 1)).all fun j =>
    decide ((2 ^ 32 * rounded (keyAt codes i) (keyAt codes j) - dot raw i j -
      (if i = j then 2 ^ 56 else 0) : ℤ).natAbs ≤ 2 ^ 46)

private theorem lower {codes n : ℕ} (raw : ℕ → ℕ) (i j : Fin n)
    (h : checkRow codes raw i.val = true) (hji : j ≤ i) :
    |2 ^ 32 * rounded (keyAt codes i.val) (keyAt codes j.val) -
      (∑ k : Fin n, factor raw i.val k.val * factor raw j.val k.val) -
      (if i = j then 2 ^ 56 else 0)| ≤ 2 ^ 46 := by
  simp only [checkRow, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have hb := h j.val (Nat.lt_succ_of_le hji)
  simp only [dot_eq raw i j, Fin.val_inj] at hb
  rw [← Int.natCast_natAbs]
  exact_mod_cast hb

/-- Even at order 512 the checked entries leave at least 2^54 of the
2^56 diagonal reserve, giving a floor of 2^(-26) in indexed coordinates. -/
theorem floor_of_rows {σ : Sector} {codes n : ℕ} (raw : ℕ → ℕ)
    (hi : indexing σ codes n = true) (hn : n ≤ 512)
    (h : ∀ i < n, checkRow codes raw i = true) (x : Fin n → ℝ) :
    (1 / 2 ^ 26 : ℝ) * (∑ i, x i ^ 2) ≤
      ∑ i, ∑ j, coeff (keyAt codes i.val) (keyAt codes j.val) * x i * x j := by
  let key := fun i : Fin n => keyAt codes i.val
  have symm (i j : Fin n) : coeff (key i) (key j) = coeff (key j) (key i) := by
    unfold coeff
    rw [max_comm, Direct.entry_symm]
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 ^ 80 by norm_num)).mp
  rw [← mul_assoc, show (2 : ℝ) ^ 80 * (1 / 2 ^ 26) = ((2 ^ 54 : ℤ) : ℝ) by norm_num]
  refine Arithmetic.IntegerGram.lower_of_triangle
    (unit := 2 ^ 32) (reserve := 2 ^ 56) (error := 2 ^ 31) (cap := 2 ^ 46)
    (M := fun i j => rounded (key i) (key j))
    (Z := fun i (k : Fin n) => factor raw i.val k.val) symm ?_ ?_ ?_ x
  · intro i j _
    simpa only [Int.cast_pow, Int.cast_ofNat] using rounding (indexed hi i) (indexed hi j)
  · exact fun i j hji => lower raw i j (h i.val i.isLt) hji
  · rw [Fintype.card_fin]
    norm_num
    omega

theorem positive_of_rows {σ : Sector} {codes n : ℕ} (raw : ℕ → ℕ)
    (hi : indexing σ codes n = true) (hn : n ≤ 512)
    (h : ∀ i < n, checkRow codes raw i = true) : Positive σ := by
  refine positive_of_indexed hi fun x => le_trans ?_ (floor_of_rows raw hi hn h x)
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Navier.CyclicTail.Lattice.Five

/-- info: 'Navier.CyclicTail.Lattice.Five.positive_of_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.positive_of_rows

/-- info: 'Navier.CyclicTail.Lattice.Five.floor_of_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.floor_of_rows
