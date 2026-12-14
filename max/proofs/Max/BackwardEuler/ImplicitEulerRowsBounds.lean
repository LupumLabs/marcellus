import Max.BackwardEuler.ImplicitEulerRowsProducer
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Integer certificates for implicit rows

Clearing each input row gives an integral system. Its determinant supplies one
positive denominator for the whole output. The adjugate supplies the numerators,
and an exact integer residual identifies any proposed solution.
-/

namespace Max.ImplicitEulerRows

open scoped BigOperators Matrix
set_option autoImplicit false

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Entrywise inclusion of an integer matrix into the rationals. -/
abbrev rationalMatrix : Matrix I I ℤ →+* Matrix I I ℚ :=
  (Int.castRingHom ℚ).mapMatrix

/-- The absolute Leibniz terms occur among the nonnegative terms in the product
of the absolute row sums. Each permutation contributes one distinct function. -/
theorem abs_det_le_prod_row_sums (A : Matrix I I ℤ) :
    |A.det| ≤ ∏ i, ∑ j, |A i j| := by
  classical
  let val (f : I → I) := ∏ i, |A i (f i)|
  let embed : Equiv.Perm I ↪ (I → I) := ⟨fun σ => σ, Equiv.coe_fn_injective⟩
  have unit (σ : Equiv.Perm I) : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
    rw [Int.abs_eq_natAbs, Int.units_natAbs]
    rfl
  calc
    |A.det| = |∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, A i (σ i)| := by
      rw [← Matrix.det_transpose A, Matrix.det_apply']
      simp
    _ ≤ ∑ σ : Equiv.Perm I, |((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, A i (σ i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm I, val (embed σ) := by simp [val, embed, abs_mul, Finset.abs_prod, unit]
    _ = ∑ f ∈ Finset.univ.map embed, val f := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ f : I → I, val f := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun f _ _ => Finset.prod_nonneg fun i _ => abs_nonneg (A i (f i)))
    _ = ∏ i, ∑ j, |A i j| := (Fintype.prod_sum fun i j => |A i j|).symm

/-- Restricting to distinct columns can only decrease the absolute row sums. -/
private theorem abs_minor_le {J K : Type*} [Fintype K] (A : Matrix J K ℤ)
    (budget : J → ℤ) (h : ∀ i, ∑ j, |A i j| ≤ budget i) (rows : I → J) (cols : I ↪ K) :
    |(A.submatrix rows cols).det| ≤ ∏ i, budget (rows i) := by
  apply (abs_det_le_prod_row_sums _).trans
  apply Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
  intro i _
  change (∑ j, |A (rows i) (cols j)|) ≤ _
  rw [← Finset.sum_map Finset.univ cols (fun j => |A (rows i) j|)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => abs_nonneg _)).trans (h _)

namespace Input

variable (p : Input I)

/-- Clearing the forward denominators gives the entries `b dᵢ δᵢⱼ − a Cᵢⱼ`. -/
def integerSystem : Matrix I I ℤ := fun i j =>
  (if i = j then (p.b : ℤ) * p.den i else 0) - (p.a : ℤ) * p.mass i j

/-- The right side of the cleared coefficient equation. -/
def integerRhs : Matrix I I ℤ :=
  Matrix.diagonal fun i => ((p.b : ℤ) - p.a) * p.den i

/-- The cleared coefficient matrix with all right-hand sides appended. -/
def augmented : Matrix I (I ⊕ I) ℤ := Matrix.fromCols p.integerSystem p.integerRhs

/-- Rational row scalings relating the normalized and integral equations. -/
def rowScale : Matrix I I ℚ := Matrix.diagonal fun i => (p.b : ℚ) * p.den i

theorem rationalMatrix_integerSystem :
    rationalMatrix p.integerSystem = p.rowScale * p.system := by
  ext i j
  have hb : (p.b : ℚ) ≠ 0 := by exact_mod_cast p.b_pos.ne'
  have hd : (p.den i : ℚ) ≠ 0 := by exact_mod_cast (p.den_pos i).ne'
  change (((if i = j then (p.b : ℤ) * p.den i else 0) - (p.a : ℤ) * p.mass i j : ℤ) : ℚ) = _
  rw [rowScale, Matrix.diagonal_mul]
  by_cases e : i = j
  · subst j
    simp [system, gamma, weight]
    field_simp [hb, hd]
  · simp [system, gamma, weight, e]
    field_simp [hb, hd]

theorem rationalMatrix_integerRhs :
    rationalMatrix p.integerRhs = p.rowScale * ((1 - p.gamma) • 1) := by
  ext i j
  have hb : (p.b : ℚ) ≠ 0 := by exact_mod_cast p.b_pos.ne'
  change ((Matrix.diagonal (fun k => ((p.b : ℤ) - p.a) * p.den k) i j : ℤ) : ℚ) = _
  rw [rowScale, Matrix.diagonal_mul]
  by_cases e : i = j
  · subst j
    simp [gamma]
    field_simp
  · simp [e]

theorem rational_integer_det_unit : IsUnit (rationalMatrix p.integerSystem).det := by
  rw [rationalMatrix_integerSystem, Matrix.det_mul]
  refine IsUnit.mul ?_ p.system_det_unit
  rw [rowScale, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (by exact_mod_cast p.b_pos.ne') (by exact_mod_cast (p.den_pos i).ne')

theorem integer_det_ne_zero : p.integerSystem.det ≠ 0 := by
  intro h
  have cast := (Int.castRingHom ℚ).map_det p.integerSystem
  rw [h, map_zero] at cast
  exact p.rational_integer_det_unit.ne_zero cast.symm

theorem integer_coefficients :
    rationalMatrix p.integerSystem * p.coefficients = rationalMatrix p.integerRhs := by
  rw [rationalMatrix_integerSystem, Matrix.mul_assoc, p.coefficients_left, rationalMatrix_integerRhs]

/-- The generated rational matrix is the inverse of the integral system applied
to its right-hand side, over the rationals. -/
theorem coefficients_eq_integer_inverse :
    p.coefficients = (rationalMatrix p.integerSystem)⁻¹ * rationalMatrix p.integerRhs := by
  rw [← p.integer_coefficients, Matrix.nonsing_inv_mul_cancel_left _ _ p.rational_integer_det_unit]

/-- Every integer residual at scale `d` gives exactly `d` times the rational output. -/
theorem scaled_residual_unique (d : ℕ) (N : Matrix I I ℤ)
    (h : p.integerSystem * N = (d : ℤ) • p.integerRhs) :
    rationalMatrix N = (d : ℚ) • p.coefficients := by
  have eq := congrArg rationalMatrix h
  rw [map_mul] at eq
  have rhs : rationalMatrix ((d : ℤ) • p.integerRhs) = (d : ℚ) • rationalMatrix p.integerRhs := by
    ext i j
    change (((d : ℤ) * p.integerRhs i j : ℤ) : ℚ) = (d : ℚ) * _
    push_cast
    rfl
  rw [rhs, ← p.integer_coefficients, ← Matrix.mul_smul] at eq
  simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ p.rational_integer_det_unit] using
    congrArg ((rationalMatrix p.integerSystem)⁻¹ * ·) eq

/-- A positive denominator lets the checker recover each unique rational entry. -/
theorem coefficients_of_integer_residual (d : ℕ) (hd : 0 < d) (N : Matrix I I ℤ)
    (h : p.integerSystem * N = (d : ℤ) • p.integerRhs) (i j : I) :
    p.coefficients i j = (N i j : ℚ) / d := by
  apply (eq_div_iff (by exact_mod_cast hd.ne')).mpr
  have eq := congrArg (fun A : Matrix I I ℚ => A i j) (p.scaled_residual_unique d N h)
  change (N i j : ℚ) = (d : ℚ) * p.coefficients i j at eq
  rw [mul_comm, eq]

/-- Absolute determinant of the cleared coefficient matrix. -/
noncomputable def denominator : ℕ := p.integerSystem.det.natAbs

/-- Sign-adjusted adjugate times the right-hand side, at the common denominator. -/
noncomputable def numerator : Matrix I I ℤ :=
  p.integerSystem.det.sign • (p.integerSystem.adjugate * p.integerRhs)

theorem denominator_pos : 0 < p.denominator := Int.natAbs_pos.mpr p.integer_det_ne_zero

theorem denominator_of_isEmpty [IsEmpty I] : p.denominator = 1 := by
  simp [denominator, Matrix.det_isEmpty]

theorem numerator_residual : p.integerSystem * p.numerator = (p.denominator : ℤ) • p.integerRhs := by
  rw [numerator, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul,
    Matrix.one_mul, smul_smul, Int.sign_mul_self]
  rfl

theorem coefficients_eq_fraction (i j : I) :
    p.coefficients i j = (p.numerator i j : ℚ) / p.denominator :=
  p.coefficients_of_integer_residual _ p.denominator_pos _ p.numerator_residual i j

/-- Each stochastic numerator is an integer between zero and the common denominator. -/
theorem numerator_range (i j : I) : 0 ≤ p.numerator i j ∧ p.numerator i j ≤ p.denominator := by
  have eq := congrArg (fun M : Matrix I I ℚ => M i j)
    (p.scaled_residual_unique _ _ p.numerator_residual)
  change (p.numerator i j : ℚ) = (p.denominator : ℚ) * p.coefficients i j at eq
  have lo : 0 ≤ (p.numerator i j : ℚ) := eq ▸ mul_nonneg (Nat.cast_nonneg _)
    (Matrix.nonneg_of_mem_rowStochastic p.coefficients_stochastic)
  have hi : (p.numerator i j : ℚ) ≤ p.denominator := by
    rw [eq]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Matrix.le_one_of_mem_rowStochastic
      p.coefficients_stochastic)
  exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩

theorem numerator_row_sum (i : I) : ∑ j, p.numerator i j = p.denominator := by
  have eq := p.scaled_residual_unique _ _ p.numerator_residual
  have row (j : I) : (p.numerator i j : ℚ) = (p.denominator : ℚ) * p.coefficients i j :=
    congrArg (fun M : Matrix I I ℚ => M i j) eq
  exact_mod_cast (show ∑ j, (p.numerator i j : ℚ) = p.denominator by
    simp_rw [row, ← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic p.coefficients_stochastic,
      mul_one])

/-- The positive diagonal term and the entire mass row together bound its absolute sum. -/
theorem integerSystem_abs_row_sum (i : I) :
    ∑ j, |p.integerSystem i j| ≤ ((p.a : ℤ) + p.b) * p.den i := by
  let diag (j : I) : ℤ := if i = j then (p.b : ℤ) * p.den i else 0
  have diag_nonneg (j : I) : 0 ≤ diag j := by dsimp [diag]; split <;> positivity
  calc
    ∑ j, |p.integerSystem i j| ≤ ∑ j, (diag j + (p.a : ℤ) * p.mass i j) := by
      apply Finset.sum_le_sum
      intro j _
      calc
        |p.integerSystem i j| ≤ |diag j| + |(p.a : ℤ) * p.mass i j| := abs_sub _ _
        _ = _ := by rw [abs_of_nonneg (diag_nonneg j), abs_of_nonneg (by positivity)]
    _ = (p.b : ℤ) * p.den i + p.a * p.den i := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, p.mass_sum]
      simp [diag]
    _ = _ := by ring

theorem integerRhs_abs_row_sum (i : I) :
    ∑ j, |p.integerRhs i j| = ((p.b : ℤ) - p.a) * p.den i := by
  have h : 0 ≤ ((p.b : ℤ) - p.a) * p.den i :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast p.damping_lt.le)) (Nat.cast_nonneg _)
  calc
    _ = ∑ j, if i = j then |((p.b : ℤ) - p.a) * p.den i| else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases e : i = j <;> simp [integerRhs, e]
    _ = _ := by simp [abs_of_nonneg h]

theorem augmented_abs_row_sum (i : I) :
    ∑ j, |p.augmented i j| ≤ 2 * (p.b : ℤ) * p.den i := by
  rw [Fintype.sum_sum_type]
  change (∑ j, |p.integerSystem i j|) + ∑ j, |p.integerRhs i j| ≤ _
  rw [p.integerRhs_abs_row_sum]
  calc
    _ ≤ ((p.a : ℤ) + p.b) * p.den i + ((p.b : ℤ) - p.a) * p.den i :=
      add_le_add_left (p.integerSystem_abs_row_sum i) _
    _ = _ := by ring

/-- The product bound also controls every square minor, with only its selected
rows charged. Restricting the columns can only decrease each absolute row sum. -/
theorem integerSystem_minor_bound {J : Type*} [Fintype J] [DecidableEq J]
    (rows : J → I) (cols : J ↪ I) :
    |(p.integerSystem.submatrix rows cols).det| ≤ ∏ k, ((p.a : ℤ) + p.b) * p.den (rows k) :=
  abs_minor_le _ _ p.integerSystem_abs_row_sum rows cols

/-- Every square minor of the augmented matrix is bounded using only the
selected rows, including minors that use several right-hand-side columns. -/
theorem augmented_minor_bound {J : Type*} [Fintype J] [DecidableEq J]
    (rows : J → I) (cols : J ↪ (I ⊕ I)) :
    |(p.augmented.submatrix rows cols).det| ≤ ∏ k, 2 * (p.b : ℤ) * p.den (rows k) :=
  abs_minor_le _ _ p.augmented_abs_row_sum rows cols

theorem denominator_bound : p.denominator ≤ ∏ i, 2 * p.b * p.den i := by
  let left : I ↪ (I ⊕ I) := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
  have h := p.augmented_minor_bound id left
  change |p.integerSystem.det| ≤ ∏ i, 2 * (p.b : ℤ) * p.den i at h
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

omit [DecidableEq I] in
private theorem row_product_bit_bound [Nonempty I] (g s : ℕ) (hb : p.b < 2 ^ g)
    (hd : ∀ i, p.den i < 2 ^ s) :
    (∏ i, 2 * p.b * p.den i) < 2 ^ (Fintype.card I * (1 + g + s)) := by
  have size (i : I) : 2 * p.b * p.den i < 2 ^ (1 + g + s) := by
    calc
      _ < 2 * 2 ^ g * p.den i :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hb (by decide)) (p.den_pos i)
      _ ≤ 2 * 2 ^ g * 2 ^ s := Nat.mul_le_mul_left _ (hd i).le
      _ = _ := by rw [pow_add, pow_add, pow_one]
  calc
    _ < ∏ _i : I, 2 ^ (1 + g + s) := Finset.prod_lt_prod_of_nonempty
      (fun i _ => Nat.mul_pos (Nat.mul_pos (by decide) p.b_pos) (p.den_pos i))
      (fun i _ => size i) Finset.univ_nonempty
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, Nat.mul_comm]

/-- A square minor of any order, including the empty minor, fits the same
magnitude-bit budget as the full determinant. -/
theorem augmented_minor_bit_bound [Nonempty I] {J : Type*} [Fintype J] [DecidableEq J]
    (rows : J ↪ I) (cols : J ↪ (I ⊕ I)) (g s : ℕ) (hb : p.b < 2 ^ g)
    (hd : ∀ i, p.den i < 2 ^ s) :
    (p.augmented.submatrix rows cols).det.natAbs < 2 ^ (Fintype.card I * (1 + g + s)) := by
  have h := p.augmented_minor_bound rows cols
  rw [Int.abs_eq_natAbs] at h
  have minor : (p.augmented.submatrix rows cols).det.natAbs ≤ ∏ k, 2 * p.b * p.den (rows k) := by
    exact_mod_cast h
  apply minor.trans_lt
  apply lt_of_le_of_lt _ (p.row_product_bit_bound g s hb hd)
  rw [← Finset.prod_map Finset.univ rows (fun i => 2 * p.b * p.den i)]
  exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) (fun _ _ => Nat.zero_le _)
    (fun i _ _ => Nat.mul_pos (Nat.mul_pos (by decide) p.b_pos) (p.den_pos i))

/-- A fraction-free update numerator formed as a difference of two products of
augmented minors fits in `1+2B` magnitude bits, where `B = n(1+g+s)`. -/
theorem augmented_minor_product_difference_bit_bound [Nonempty I] {k : Fin 4 → ℕ}
    (rows : ∀ t : Fin 4, Fin (k t) ↪ I) (cols : ∀ t : Fin 4, Fin (k t) ↪ (I ⊕ I))
    (g s : ℕ) (hb : p.b < 2 ^ g) (hd : ∀ i, p.den i < 2 ^ s) :
    let v (t : Fin 4) := (p.augmented.submatrix (rows t) (cols t)).det
    (v 0 * v 1 - v 2 * v 3).natAbs < 2 ^ (1 + 2 * (Fintype.card I * (1 + g + s))) := by
  let bits := Fintype.card I * (1 + g + s)
  let v (t : Fin 4) := (p.augmented.submatrix (rows t) (cols t)).det
  have hv (t : Fin 4) : (v t).natAbs < 2 ^ bits :=
    p.augmented_minor_bit_bound (rows t) (cols t) g s hb hd
  have product (i j : Fin 4) : (v i * v j).natAbs < 2 ^ bits * 2 ^ bits := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul_right _ (hv i).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (hv j) (by positivity))
  calc
    (v 0 * v 1 - v 2 * v 3).natAbs ≤ (v 0 * v 1).natAbs + (v 2 * v 3).natAbs :=
      Int.natAbs_sub_le _ _
    _ < 2 ^ bits * 2 ^ bits + 2 ^ bits * 2 ^ bits := add_lt_add (product 0 1) (product 2 3)
    _ = 2 ^ (1 + 2 * bits) := by rw [two_mul bits, pow_add, pow_add, pow_one, two_mul]

/-- Both the common denominator and every numerator magnitude are strictly below
`2^(n(1+g+s))` when `b` and the positive row denominators fit in `g` and `s` bits. -/
theorem output_bit_bound [Nonempty I] (g s : ℕ) (hb : p.b < 2 ^ g)
    (hd : ∀ i, p.den i < 2 ^ s) :
    p.denominator < 2 ^ (Fintype.card I * (1 + g + s)) ∧
      ∀ i j, (p.numerator i j).natAbs < 2 ^ (Fintype.card I * (1 + g + s)) := by
  have limit := p.denominator_bound.trans_lt (p.row_product_bit_bound g s hb hd)
  refine ⟨limit, fun i j => lt_of_le_of_lt ?_ limit⟩
  have h := (p.numerator_range i j).2
  rw [← Int.natAbs_of_nonneg (p.numerator_range i j).1] at h
  exact_mod_cast h

/-- Reduction of each rational fraction preserves the same explicit bit bound. -/
theorem reduced_output_bit_bound [Nonempty I] (g s : ℕ) (hb : p.b < 2 ^ g)
    (hd : ∀ i, p.den i < 2 ^ s) (i j : I) :
    (p.coefficients i j).num.natAbs < 2 ^ (Fintype.card I * (1 + g + s)) ∧
      (p.coefficients i j).den < 2 ^ (Fintype.card I * (1 + g + s)) := by
  let q := p.coefficients i j
  have lo : 0 ≤ q := Matrix.nonneg_of_mem_rowStochastic p.coefficients_stochastic
  have hi : q ≤ 1 := Matrix.le_one_of_mem_rowStochastic p.coefficients_stochastic
  have frac : q = Rat.divInt (p.numerator i j) p.denominator := by
    rw [Rat.divInt_eq_div, Int.cast_natCast]
    exact p.coefficients_eq_fraction i j
  have hdvd : q.den ∣ p.denominator := by
    rw [frac, ← Int.natCast_dvd_natCast]
    exact Rat.den_dvd _ _
  have den_lt := (Nat.le_of_dvd p.denominator_pos hdvd).trans_lt (p.output_bit_bound g s hb hd).1
  have num_le : (q.num : ℚ) ≤ q.den := by
    rw [← Rat.mul_den_eq_num]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hi
  have h : q.num ≤ q.den := by exact_mod_cast num_le
  rw [← Int.natAbs_of_nonneg (Rat.num_nonneg.mpr lo)] at h
  exact ⟨lt_of_le_of_lt (by exact_mod_cast h) den_lt, den_lt⟩

end Input
end Max.ImplicitEulerRows

/-- info: 'Max.ImplicitEulerRows.Input.coefficients_of_integer_residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ImplicitEulerRows.Input.coefficients_of_integer_residual

/-- info: 'Max.ImplicitEulerRows.Input.numerator_residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ImplicitEulerRows.Input.numerator_residual

/-- info: 'Max.ImplicitEulerRows.Input.numerator_row_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ImplicitEulerRows.Input.numerator_row_sum

/-- info: 'Max.ImplicitEulerRows.Input.augmented_minor_product_difference_bit_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ImplicitEulerRows.Input.augmented_minor_product_difference_bit_bound

/-- info: 'Max.ImplicitEulerRows.Input.output_bit_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ImplicitEulerRows.Input.output_bit_bound

/-- info: 'Max.ImplicitEulerRows.Input.reduced_output_bit_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ImplicitEulerRows.Input.reduced_output_bit_bound
