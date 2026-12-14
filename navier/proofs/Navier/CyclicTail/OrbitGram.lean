import Navier.Arithmetic.IntegerGramReserve
import Navier.CyclicTail.OrbitFactor

/-! Exact rational residual checks for packed orbit factors. -/

namespace Navier.CyclicTail.Lattice.Relaxation.OrbitGram

set_option autoImplicit false

/-- Clear the positive denominator before comparing with the entry allowance. -/
def fits (x : ℚ) (dot : ℤ) (diag : Bool) : Bool :=
  decide ((2 ^ 80 * x.num - (dot + if diag then 2 ^ 56 else 0) * x.den).natAbs ≤
    2 ^ 46 * x.den)

def row (entry : ℕ → ℕ → ℚ) (raw : ℕ → ℕ) (i : ℕ) : Bool :=
  (List.range (i + 1)).all fun j =>
    fits (entry i j) (OrbitFactor.dot raw i j) (i == j)

private theorem fits_bound {x : ℚ} {dot : ℤ} {diag : Bool} (h : fits x dot diag = true) :
    |2 ^ 80 * (x : ℝ) - ((dot + if diag then 2 ^ 56 else 0 : ℤ) : ℝ)| ≤ 2 ^ 46 := by
  let z : ℤ := dot + if diag then 2 ^ 56 else 0
  have hd : 0 < (x.den : ℝ) := by exact_mod_cast x.den_pos
  have hi : (2 ^ 80 * x.num - z * x.den).natAbs ≤ 2 ^ 46 * x.den :=
    of_decide_eq_true h
  have hr : ((2 ^ 80 * x.num - z * x.den).natAbs : ℝ) ≤ 2 ^ 46 * (x.den : ℝ) := by
    exact_mod_cast hi
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at hr
  rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_mul, Int.cast_natCast] at hr
  have mul (a : ℝ) : |a| * x.den = |a * x.den| := by rw [abs_mul, abs_of_pos hd]
  apply (mul_le_mul_iff_left₀ hd).mp
  rw [mul, sub_mul, mul_assoc, Rat.cast_def, div_mul_cancel₀ _ hd.ne']
  exact hr

/-- The factor Gram matrix plus the diagonal reserve is the integer comparison
matrix. At most 459 entry allowances consume less than half the reserve. -/
theorem floor_of_rows {n : ℕ} (entry : ℕ → ℕ → ℚ) (raw : ℕ → ℕ) (hn : n ≤ 459)
    (symm : ∀ i j : Fin n, entry i.val j.val = entry j.val i.val)
    (h : ∀ i < n, row entry raw i = true) (x : Fin n → ℝ) :
    (1 / 2 ^ 25 : ℝ) * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, (entry i.val j.val : ℝ) * x i * x j := by
  let M := fun i j : Fin n => OrbitFactor.dot raw i.val j.val + if i = j then 2 ^ 56 else 0
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 ^ 80 by norm_num)).mp
  rw [← mul_assoc, show (2 : ℝ) ^ 80 * (1 / 2 ^ 25) = ((2 ^ 55 : ℤ) : ℝ) by norm_num]
  refine Arithmetic.IntegerGram.lower_of_triangle
    (unit := 1) (reserve := 2 ^ 56) (error := 2 ^ 46) (cap := 0)
    (M := M) (Z := fun i (k : Fin n) => OrbitFactor.factor raw i.val k.val)
    (fun i j => congrArg (fun q : ℚ => (q : ℝ)) (symm i j)) ?_ ?_ ?_ x
  · intro i j hji
    have hi := h i.val i.isLt
    rw [row, List.all_eq_true] at hi
    have hb := fits_bound (hi j.val (List.mem_range.mpr (Nat.lt_succ_of_le hji)))
    simpa only [M, beq_iff_eq, Fin.val_inj, Int.cast_one, one_mul, Int.cast_pow,
      Int.cast_ofNat] using hb
  · intro i j _
    rw [Arithmetic.IntegerGram.residual, one_mul, ← OrbitFactor.dot_eq raw hn i j]
    simp [M]
  · rw [Fintype.card_fin]
    norm_num
    omega

theorem nonneg {n : ℕ} (entry : ℕ → ℕ → ℚ) (raw : ℕ → ℕ) (hn : n ≤ 459)
    (symm : ∀ i j : Fin n, entry i.val j.val = entry j.val i.val)
    (h : ∀ i < n, row entry raw i = true) (x : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, (entry i.val j.val : ℝ) * x i * x j := by
  refine le_trans ?_ (floor_of_rows entry raw hn symm h x)
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

-- At the lower tolerance endpoint, changing the first factor from zero to one fails.
example :
    row (fun _ _ => 1 / 2 ^ 24 - 1 / 2 ^ 34) (fun _ => 2 ^ 42) 0 = true ∧
    row (fun _ _ => 1 / 2 ^ 24 - 1 / 2 ^ 34) (fun _ => 2 ^ 42 + 1) 0 = false := by
  decide +kernel

end Navier.CyclicTail.Lattice.Relaxation.OrbitGram

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.OrbitGram.floor_of_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.OrbitGram.floor_of_rows

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.OrbitGram.nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.OrbitGram.nonneg
