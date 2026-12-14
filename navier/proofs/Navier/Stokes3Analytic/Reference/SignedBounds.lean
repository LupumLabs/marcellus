import Navier.Stokes3Analytic.Reference.Supplier

/-! The full Fourier majorant from the positive raw-index representatives of the Rust checker. -/

namespace Navier.Stokes3Analytic.Reference.SignedBounds

open Set FinitePath Local Supplier

/-- The signed carrier is the disjoint union of the images of the two signs of each positive
raw index. The determinant ensures that neither image collides and that zero is absent. -/
theorem sum_carrier_eq_twice {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0)
    {F : Mode → ℝ} (even : ∀ l, F (-l) = F l) :
    (∑ l ∈ carrier K N, F l) = 2 * ∑ m ∈ rawModes N, F (frequency K m) := by
  classical
  rw [carrier, Finset.sum_union (carrier_disjoint determinant)]
  unfold positiveCarrier negativeCarrier
  rw [Finset.sum_image (fun m _ n _ equal => index_frequency_injective determinant equal),
    Finset.sum_image (fun m _ n _ equal => index_frequency_injective determinant
      (neg_injective equal))]
  simp_rw [even]
  rw [Finset.sum_coe_sort (rawModes N) (fun m => F (frequency K m)), two_mul]

/-- The two terms are the retained and omitted raw-index shells of the residual checker. -/
theorem sum_residual_carrier_eq_retained_add_omitted {K : IntMatrix} {N : ℕ}
    (determinant : K.det ≠ 0) {F : Mode → ℝ} (even : ∀ l, F (-l) = F l) :
    (∑ l ∈ carrier K (2 * N), F l) =
      2 * (∑ m ∈ rawModes N, F (frequency K m)) +
        2 * (∑ m ∈ (rawModes (2 * N)).filter (fun m => (N : ℤ) < indexNorm m),
          F (frequency K m)) := by
  classical
  have subset : rawModes N ⊆ rawModes (2 * N) := by
    intro m member
    obtain ⟨positive, bound⟩ := mem_rawModes.mp member
    exact mem_rawModes.mpr ⟨positive, bound.trans (by exact_mod_cast (by omega : N ≤ 2 * N))⟩
  have omitted : rawModes (2 * N) \ rawModes N =
      (rawModes (2 * N)).filter (fun m => (N : ℤ) < indexNorm m) := by
    ext m
    rw [Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨inside, outside⟩
      refine ⟨inside, lt_of_not_ge ?_⟩
      exact fun bound => outside (mem_rawModes.mpr ⟨(mem_rawModes.mp inside).1, bound⟩)
    · rintro ⟨inside, above⟩
      exact ⟨inside, fun member => (not_le_of_gt above) (mem_rawModes.mp member).2⟩
  rw [sum_carrier_eq_twice determinant even, ← omitted, ← Finset.sum_sdiff subset]
  ring

private theorem norm_neg_mode {z : Coeff} (real : IsReal z) (l : Mode) : ‖z (-l)‖ = ‖z l‖ := by
  have conjugate : z (-l) = WithLp.toLp 2 (fun i => starRingEnd ℂ (z l i)) := by
    ext i
    exact real l i
  rw [conjugate]
  exact norm_conjugate (fun i => z l i)

/-- Conjugacy of the coefficients gives the positive-catalogue form of every analytic moment. -/
theorem majorant_eq_twice {K : IntMatrix} {N d : ℕ} (determinant : K.det ≠ 0)
    (ρ : ℝ) (L : Lengths) (k : ℕ) {coeff : Fin d → Coeff} (real : ∀ j, IsReal (coeff j)) :
    Residual.majorant (carrier K N) ρ L k coeff =
      2 * ∑ m ∈ rawModes N, weight ρ L (frequency K m) * ‖kappa L (frequency K m)‖ ^ k *
        ∑ j, ‖coeff j (frequency K m)‖ := by
  unfold Residual.majorant
  apply sum_carrier_eq_twice determinant
  intro l
  simp only [weight_neg, kappa_neg, norm_neg, norm_neg_mode (real _)]

private theorem real_smul {z : Coeff} (real : IsReal z) (a : ℝ) : IsReal (a • z) := by
  intro l i
  simp only [Pi.smul_apply, PiLp.smul_apply, Complex.real_smul, real l i, map_mul,
    Complex.conj_ofReal]

private theorem initial_real (K : IntMatrix) (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) :
    IsReal (initialField K phi A) := by
  intro l i
  simp only [initialField_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [pairScalar, map_add, neg_eq_iff_eq_neg, neg_neg]
  split_ifs <;> simp only [map_zero, starRingEnd_self_apply, zero_add, add_zero]
  ring

/-- Each of the seven residual coefficients has conjugate symmetry, including the terms that
come from ordered convection pairs. -/
theorem residual_coefficients_real {S : Finset Mode} {U : Coeff} {coeff : Fin 4 → Coeff}
    (initial : IsReal U) (real : ∀ j, IsReal (coeff j))
    (finite : ∀ j, OnCarrier S (coeff j)) (nu : ℝ) (L : Lengths) (h : ℝ) (j : Fin 7) :
    IsReal (Residual.residualCoefficients nu L h U coeff j) := by
  have diagonal := fun {z : Coeff} (hz : IsReal z) => Residual.diagonal_real hz nu L
  have pair := fun p q : Fin 4 => Residual.B_real (finite q) (L := L) (real p) (real q)
  have zero : IsReal (0 : Coeff) := by intro l i; simp
  unfold Residual.residualCoefficients
  apply IsReal.add
  · fin_cases j
    · exact IsReal.add (real_smul (real 1) _) (diagonal (IsReal.sub (real 0) initial))
    · exact IsReal.add (real_smul (real 2) _) (diagonal (real 1))
    · exact IsReal.add (real_smul (real 3) _) (diagonal (real 2))
    · exact diagonal (real 3)
    · exact zero
    · exact zero
    · exact zero
  · fin_cases j
    · exact pair 0 0
    · exact IsReal.add (pair 0 1) (pair 1 0)
    · exact IsReal.add (IsReal.add (pair 0 2) (pair 1 1)) (pair 2 0)
    · exact IsReal.add (IsReal.add (IsReal.add (pair 0 3) (pair 1 2)) (pair 2 1)) (pair 3 0)
    · exact IsReal.add (IsReal.add (pair 1 3) (pair 2 2)) (pair 3 1)
    · exact IsReal.add (pair 2 3) (pair 3 2)
    · exact pair 3 3

private theorem cell_residual_coefficients_real {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ)
    (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths) (h : ℝ) (r : Rows N M) (c : Fin M) (j : Fin 7) :
    IsReal (Residual.residualCoefficients nu L h (initialField K phi A) (cellCoefficients K phi h r c) j) :=
  residual_coefficients_real (initial_real K phi A) (fun _ => packet_real K N _)
    (cellCoefficients_onCarrier K phi h r c) nu L h j

/-- The exact per-mode sum of the seven cell residual coefficient norms is even. -/
theorem cell_residual_coefficient_norm_sum_neg {N M : ℕ} (K : IntMatrix) (phi : Fin 3 → ℚ)
    (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths) (h : ℝ) (r : Rows N M) (c : Fin M) (l : Mode) :
    let coeff := Residual.residualCoefficients nu L h (initialField K phi A) (cellCoefficients K phi h r c)
    (∑ j, ‖coeff j (-l)‖) = ∑ j, ‖coeff j l‖ := by
  dsimp only
  exact Finset.sum_congr rfl fun j _ => norm_neg_mode (cell_residual_coefficients_real K phi A nu L h r c j) l

/-- The full signed majorant used by `reference_residual_majorant` is unchanged when the
mean mode is erased and the remaining modes are padded to the order-`2*N` catalogue. -/
theorem cell_residual_majorant_eq_positive {K : IntMatrix} {N M : ℕ} (order : 1 ≤ N)
    (determinant : K.det ≠ 0) (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) (nu ρ : ℝ)
    (L : Lengths) (h : ℝ) (r : Rows N M) (c : Fin M) :
    let S := carrier K N ∪ Residual.sumCarrier (carrier K N) (carrier K N)
    let coeff := Residual.residualCoefficients nu L h (initialField K phi A)
      (cellCoefficients K phi h r c)
    Residual.majorant S ρ L 0 coeff =
      2 * ∑ m ∈ rawModes (2 * N), weight ρ L (frequency K m) * ∑ j, ‖coeff j (frequency K m)‖ := by
  classical
  let S := carrier K N ∪ Residual.sumCarrier (carrier K N) (carrier K N)
  let coeff := Residual.residualCoefficients nu L h (initialField K phi A)
    (cellCoefficients K phi h r c)
  change Residual.majorant S ρ L 0 coeff = _
  have finite : ∀ j, OnCarrier (S.erase 0) (coeff j) := fun j =>
    onCarrier_erase_zero
      (Residual.residual_coefficients_onCarrier (initialField_onCarrier order K phi A)
        (cellCoefficients_onCarrier K phi h r c) nu L h j)
      (cell_residual_coefficients_meanZero determinant phi A nu L h r c j)
  have extend : ∀ R : Finset Mode, S.erase 0 ⊆ R →
      Residual.majorant (S.erase 0) ρ L 0 coeff = Residual.majorant R ρ L 0 coeff := by
    intro R subset
    unfold Residual.majorant
    apply Finset.sum_subset subset
    intro l _ outside
    simp [fun j => finite j l outside]
  have real : ∀ j, IsReal (coeff j) := cell_residual_coefficients_real K phi A nu L h r c
  calc
    _ = Residual.majorant (S.erase 0) ρ L 0 coeff := (extend S (Finset.erase_subset _ _)).symm
    _ = Residual.majorant (carrier K (2 * N)) ρ L 0 coeff :=
      extend _ (residual_carrier_subset K N)
    _ = _ := by simpa only [pow_zero, mul_one] using
      (majorant_eq_twice (N := 2 * N) determinant ρ L 0 real)

/-- The full residual norm on a closed Hermite cell is bounded by the sum over the same raw
positive output catalogue used by the checker. -/
theorem reference_residual_le_positive_majorant {K : IntMatrix} {N M : ℕ} (order : 1 ≤ N)
    (determinant : K.det ≠ 0) (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) (nu ρ : ℝ)
    (L : Lengths) {T : ℚ} (horizon : 0 < T) (cells : 0 < M) (r : Rows N M) (c : Fin M)
    {t : ℝ} (time : t ∈ Icc ((c : ℕ) * cellWidth T M) ((c.val + 1 : ℕ) * cellWidth T M)) :
    let coeff := Residual.residualCoefficients nu L (cellWidth T M) (initialField K phi A)
      (cellCoefficients K phi (cellWidth T M) r c)
    normRho ρ L
        (Residual.actual nu L (initialField K phi A) (reference K phi T r) (referenceRate K phi T r) t) ≤
      2 * ∑ m ∈ rawModes (2 * N), weight ρ L (frequency K m) * ∑ j, ‖coeff j (frequency K m)‖ := by
  dsimp only
  exact (reference_residual_majorant order K phi A nu ρ L horizon cells r c time).trans_eq
    (cell_residual_majorant_eq_positive order determinant phi A nu ρ L (cellWidth T M) r c)

end Navier.Stokes3Analytic.Reference.SignedBounds

/-- info: 'Navier.Stokes3Analytic.Reference.SignedBounds.sum_carrier_eq_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.SignedBounds.sum_carrier_eq_twice

/-- info: 'Navier.Stokes3Analytic.Reference.SignedBounds.sum_residual_carrier_eq_retained_add_omitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.SignedBounds.sum_residual_carrier_eq_retained_add_omitted

/-- info: 'Navier.Stokes3Analytic.Reference.SignedBounds.majorant_eq_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.SignedBounds.majorant_eq_twice

/-- info: 'Navier.Stokes3Analytic.Reference.SignedBounds.residual_coefficients_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.SignedBounds.residual_coefficients_real

/-- info: 'Navier.Stokes3Analytic.Reference.SignedBounds.cell_residual_coefficient_norm_sum_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.SignedBounds.cell_residual_coefficient_norm_sum_neg

/-- info: 'Navier.Stokes3Analytic.Reference.SignedBounds.cell_residual_majorant_eq_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.SignedBounds.cell_residual_majorant_eq_positive

/-- info: 'Navier.Stokes3Analytic.Reference.SignedBounds.reference_residual_le_positive_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.SignedBounds.reference_residual_le_positive_majorant
