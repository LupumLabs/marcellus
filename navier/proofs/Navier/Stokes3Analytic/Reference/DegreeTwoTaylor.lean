import Navier.Stokes3Analytic.Reference.Supplier

/-! The exact degree-two physical-time reference for stationary linear forcing. -/

namespace Navier.Stokes3Analytic.Reference.DegreeTwoTaylor

open Bilinear FinitePath Residual

set_option autoImplicit false

/-- The stationary linear forcing cancels the viscous term at the initial field. -/
noncomputable def first (L : Lengths) (U : Coeff) : Coeff := -B L U U

/-- The quadratic coefficient includes the factorial and both ordered mixed terms. -/
noncomputable def second (nu : ℝ) (L : Lengths) (U : Coeff) : Coeff :=
  let a := first L U
  (-(1 / 2) : ℝ) • (diagonal nu L a + B L a U + B L U a)

/-- Coefficients in seconds, padded for the shared cubic residual kernel. -/
noncomputable def coefficients (nu : ℝ) (L : Lengths) (U : Coeff) : Fin 4 → Coeff :=
  ![U, first L U, second nu L U, 0]

@[simp] theorem coefficient_zero (nu : ℝ) (L : Lengths) (U : Coeff) :
    coefficients nu L U 0 = U := rfl

@[simp] theorem coefficient_one (nu : ℝ) (L : Lengths) (U : Coeff) :
    coefficients nu L U 1 = first L U := rfl

@[simp] theorem coefficient_two (nu : ℝ) (L : Lengths) (U : Coeff) :
    coefficients nu L U 2 = second nu L U := rfl

@[simp] theorem coefficient_three (nu : ℝ) (L : Lengths) (U : Coeff) :
    coefficients nu L U 3 = 0 := rfl

theorem value_at_zero (nu : ℝ) (L : Lengths) (U : Coeff) :
    polynomial (coefficients nu L U) 0 = U := by
  simp [polynomial_four]

/-- Complete carriers at each power, including the unchanged support of the viscous term. -/
def carrier (S : Finset Mode) : Fin 4 → Finset Mode :=
  ![S, sumCarrier S S, sumCarrier (sumCarrier S S) S ∪ sumCarrier S S, ∅]

private theorem sumCarrier_swap (S R : Finset Mode) : sumCarrier S R = sumCarrier R S := by
  classical
  ext l
  simp only [sumCarrier, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor <;> rintro ⟨p, q, ⟨hp, hq⟩, rfl⟩ <;> exact ⟨q, p, ⟨hq, hp⟩, add_comm _ _⟩

private theorem first_onCarrier {S : Finset Mode} {L : Lengths} {U : Coeff}
    (finite : OnCarrier S U) : OnCarrier (sumCarrier S S) (first L U) := by
  simpa only [first, neg_one_smul] using real_smul_onCarrier (B_onCarrier finite finite L) (-1)

theorem coefficients_onCarrier {S : Finset Mode} {U : Coeff} (finite : OnCarrier S U)
    (nu : ℝ) (L : Lengths) (j : Fin 4) : OnCarrier (carrier S j) (coefficients nu L U j) := by
  have a := first_onCarrier (L := L) finite
  fin_cases j
  · exact finite
  · exact a
  · change OnCarrier (sumCarrier (sumCarrier S S) S ∪ sumCarrier S S) (second nu L U)
    let R := sumCarrier (sumCarrier S S) S ∪ sumCarrier S S
    have diagonalBound : OnCarrier R (diagonal nu L (first L U)) :=
      (diagonal_onCarrier a nu L).mono Finset.subset_union_right
    have left : OnCarrier R (B L (first L U) U) :=
      (B_onCarrier a finite L).mono Finset.subset_union_left
    have right := B_onCarrier finite a L
    rw [sumCarrier_swap S (sumCarrier S S)] at right
    exact real_smul_onCarrier ((diagonalBound.add left).add (right.mono Finset.subset_union_left)) _
  · exact onCarrier_zero ∅

private theorem real_smul_solenoidal {L : Lengths} {z : Coeff}
    (solenoidal : Solenoidal L z) (r : ℝ) : Solenoidal L (r • z) := by
  intro l
  change dot L l ((r • z) l) = 0
  rw [Pi.smul_apply, dot_real_smul, show dot L l (z l) = 0 from solenoidal l, mul_zero]

private theorem diagonal_solenoidal {L : Lengths} {z : Coeff}
    (solenoidal : Solenoidal L z) (nu : ℝ) : Solenoidal L (diagonal nu L z) := by
  intro l
  change dot L l (((nu * ‖kappa L l‖ ^ 2 : ℝ) : ℂ) • z l) = 0
  rw [dot_complex_smul, show dot L l (z l) = 0 from solenoidal l, mul_zero]

theorem coefficients_solenoidal {L : Lengths} {U : Coeff} (initial : Solenoidal L U)
    (nu : ℝ) (j : Fin 4) : Solenoidal L (coefficients nu L U j) := by
  have a : Solenoidal L (first L U) := by
    simpa only [first, neg_one_smul] using real_smul_solenoidal (B_solenoidal L U U) (-1)
  fin_cases j
  · exact initial
  · exact a
  · exact real_smul_solenoidal
      (Local.Solenoidal.add (Local.Solenoidal.add (diagonal_solenoidal a nu) (B_solenoidal L (first L U) U))
        (B_solenoidal L U (first L U))) _
  · intro l
    simp

private theorem real_smul_isReal {z : Coeff} (real : IsReal z) (r : ℝ) : IsReal (r • z) := by
  intro l i
  simp only [Pi.smul_apply, PiLp.smul_apply, Complex.real_smul, real l i,
    map_mul, Complex.conj_ofReal]

theorem coefficients_real {S : Finset Mode} {U : Coeff} (finite : OnCarrier S U)
    (initial : IsReal U) (nu : ℝ) (L : Lengths) (j : Fin 4) :
    IsReal (coefficients nu L U j) := by
  have a : IsReal (first L U) := by
    simpa only [first, neg_one_smul] using real_smul_isReal (B_real finite initial initial (L := L)) (-1)
  fin_cases j
  · exact initial
  · exact a
  · exact real_smul_isReal
      (Local.IsReal.add (Local.IsReal.add (diagonal_real a nu L) (B_real finite a initial))
        (B_real (first_onCarrier finite) initial a)) _
  · intro l i
    simp

theorem coefficients_meanZero {U : Coeff} (initial : MeanZero U)
    (nu : ℝ) (L : Lengths) (j : Fin 4) : MeanZero (coefficients nu L U j) := by
  have a : first L U 0 = 0 := by
    simp only [first, Pi.neg_apply, show B L U U 0 = 0 from B_meanZero L U U, neg_zero]
  fin_cases j
  · exact initial
  · exact a
  · change second nu L U 0 = 0
    simp only [second, Pi.smul_apply, Pi.add_apply, diagonal, a, smul_zero, zero_add,
      show B L (first L U) U 0 = 0 from B_meanZero L (first L U) U,
      show B L U (first L U) 0 = 0 from B_meanZero L U (first L U)]
  · rfl

private theorem carrier_raw {K : Supplier.IntMatrix} {j : Fin 4} {l : Mode}
    (inside : l ∈ carrier (Supplier.carrier K 1) j) :
    ∃ m : Mode, Supplier.frequency K m = l ∧ Supplier.indexNorm m ≤ 3 := by
  have seed := fun {l : Mode} (hl : l ∈ Supplier.carrier K 1) => Supplier.carrier_raw hl
  have pair {l : Mode}
      (inside : l ∈ sumCarrier (Supplier.carrier K 1) (Supplier.carrier K 1)) :
      ∃ m : Mode, Supplier.frequency K m = l ∧ Supplier.indexNorm m ≤ 2 := by
    simpa using
      Supplier.residual_carrier_raw (Finset.mem_union_right (Supplier.carrier K 1) inside)
  fin_cases j
  · obtain ⟨m, eq, bound⟩ := seed inside
    exact ⟨m, eq, by omega⟩
  · obtain ⟨m, eq, bound⟩ := pair inside
    exact ⟨m, eq, by omega⟩
  · change l ∈ sumCarrier (sumCarrier (Supplier.carrier K 1) (Supplier.carrier K 1))
      (Supplier.carrier K 1) ∪ sumCarrier (Supplier.carrier K 1) (Supplier.carrier K 1) at inside
    rcases Finset.mem_union.mp inside with triple | quadratic
    · obtain ⟨pq, hpq, eq⟩ := Finset.mem_image.mp triple
      obtain ⟨p, hp, bp⟩ := pair (Finset.mem_product.mp hpq).1
      obtain ⟨q, hq, bq⟩ := seed (Finset.mem_product.mp hpq).2
      refine ⟨p + q, by rw [Supplier.frequency_add, hp, hq]; exact eq, ?_⟩
      exact (Supplier.indexNorm_add_le p q).trans (by omega)
    · obtain ⟨m, eq, bound⟩ := pair quadratic
      exact ⟨m, eq, by omega⟩
  · exact False.elim (Finset.notMem_empty l inside)

/-- Every nonzero coefficient uses the order-three signed supplier catalogue. -/
theorem coefficients_catalogue {K : Supplier.IntMatrix} {U : Coeff}
    (determinant : K.det ≠ 0) (seed : OnCarrier (Supplier.carrier K 1) U)
    (nu : ℝ) (L : Lengths) (j : Fin 4) : OnCarrier (Supplier.carrier K 3) (coefficients nu L U j) := by
  classical
  have mean : MeanZero U := seed 0 (Supplier.zero_not_carrier determinant)
  refine (Supplier.onCarrier_erase_zero (coefficients_onCarrier seed nu L j)
    (coefficients_meanZero mean nu L j)).mono ?_
  intro l inside
  obtain ⟨nonzero, member⟩ := Finset.mem_erase.mp inside
  obtain ⟨m, eq, bound⟩ := carrier_raw member
  rw [← eq]
  exact Supplier.frequency_mem_carrier_of_bound K m (by rwa [eq]) bound

private theorem residual_meanZero {U : Coeff} (mean : MeanZero U) (nu : ℝ) (L : Lengths) (j : Fin 7) :
    MeanZero (residualCoefficients nu L 2 U (coefficients nu L U) j) := by
  let c := coefficients nu L U
  have atZero : ∀ k : Fin 4, c k 0 = 0 := coefficients_meanZero mean nu L
  have convection : ∀ p q : Fin 4, B L (c p) (c q) 0 = 0 := fun _ _ => B_meanZero L _ _
  change MeanZero (residualCoefficients nu L 2 U c j)
  fin_cases j <;> simp [MeanZero, residualCoefficients, linearCoefficients, convectionCoefficients,
    diagonal, atZero, convection, kappa_zero]

/-- The unweighted residual sums only over the full order-six signed catalogue. -/
theorem residual_catalogue {K : Supplier.IntMatrix} {U : Coeff}
    (determinant : K.det ≠ 0) (seed : OnCarrier (Supplier.carrier K 1) U)
    (nu : ℝ) (L : Lengths) (j : Fin 7) :
    OnCarrier (Supplier.carrier K 6) (residualCoefficients nu L 2 U (coefficients nu L U) j) := by
  have finite := coefficients_catalogue determinant seed nu L
  have initial : OnCarrier (Supplier.carrier K 3) U := finite 0
  have mean : MeanZero U := seed 0 (Supplier.zero_not_carrier determinant)
  exact (Supplier.onCarrier_erase_zero (residual_coefficients_onCarrier initial finite nu L 2 j)
    (residual_meanZero mean nu L j)).mono (Supplier.residual_carrier_subset K 3)

/-- The constant residual coefficient is zero for the exact reference. -/
theorem residual_zero (nu : ℝ) (L : Lengths) (U : Coeff) :
    residualCoefficients nu L 2 U (coefficients nu L U) 0 = 0 := by
  funext l
  change (2 / 2 : ℝ) • first L U l + diagonal nu L (U - U) l + B L U U l = 0
  simp [first, diagonal]

/-- The linear residual coefficient vanishes before taking norms. -/
theorem residual_one (nu : ℝ) (L : Lengths) (U : Coeff) :
    residualCoefficients nu L 2 U (coefficients nu L U) 1 = 0 := by
  change (4 / 2 : ℝ) • second nu L U + diagonal nu L (first L U) +
    (B L U (first L U) + B L (first L U) U) = 0
  rw [second, smul_smul]
  norm_num only
  simp only [neg_one_smul]
  abel

/-- A degree-two reference leaves no fifth or sixth residual power. -/
theorem residual_high (nu : ℝ) (L : Lengths) (U : Coeff) (j : Fin 7)
    (high : 5 ≤ j.val) : residualCoefficients nu L 2 U (coefficients nu L U) j = 0 := by
  have tail : j = 5 ∨ j = 6 := by
    have range := j.isLt
    have v : j.val = 5 ∨ j.val = 6 := by omega
    rcases v with v | v
    · exact Or.inl (Fin.ext v)
    · exact Or.inr (Fin.ext v)
  rcases tail with rfl | rfl
  · change 0 + (B L (second nu L U) 0 + B L 0 (second nu L U)) = 0
    funext l
    simp only [Pi.add_apply, Pi.zero_apply, Local.B_zero_left, Local.B_zero_right, add_zero]
  · change 0 + B L 0 0 = 0
    funext l
    simp only [Pi.add_apply, Pi.zero_apply, Local.B_zero_left, add_zero]

end Navier.Stokes3Analytic.Reference.DegreeTwoTaylor

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.value_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.value_at_zero

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.coefficients_onCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.coefficients_onCarrier

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.coefficients_solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.coefficients_solenoidal

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.coefficients_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.coefficients_real

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.coefficients_meanZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.coefficients_meanZero

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.coefficients_catalogue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.coefficients_catalogue

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.residual_catalogue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.residual_catalogue

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.residual_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.residual_zero

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.residual_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.residual_one

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.residual_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoTaylor.residual_high
