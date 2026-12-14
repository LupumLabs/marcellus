import Navier.Stokes3Analytic.Reference.Supplier

/-! The parallel-pair skip in the finite residual convolution. -/

namespace Navier.Stokes3Analytic.Reference.Parallel

open Bilinear Supplier

/-- The three integer equalities checked by `reference/residual.rs::parallel`. -/
def RawParallel (p q : Mode) : Prop :=
  p 1 * q 2 = p 2 * q 1 ∧ p 2 * q 0 = p 0 * q 2 ∧ p 0 * q 1 = p 1 * q 0

private theorem raw_proportional {p q : Mode} (nonzero : p ≠ 0) (parallel : RawParallel p q) :
    ∃ r : ℚ, ∀ j, (q j : ℚ) = r * (p j : ℚ) := by
  classical
  have pivot : ∃ i, p i ≠ 0 := by
    by_contra! zero
    exact nonzero (funext zero)
  obtain ⟨i, hi⟩ := pivot
  obtain ⟨yz, zx, xy⟩ := parallel
  have cross : ∀ a b, p a * q b = p b * q a := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      first
      | rfl
      | exact yz
      | exact yz.symm
      | exact zx
      | exact zx.symm
      | exact xy
      | exact xy.symm
  refine ⟨(q i : ℚ) / (p i : ℚ), fun j => ?_⟩
  have hn : (p i : ℚ) ≠ 0 := by exact_mod_cast hi
  have equal : (p i : ℚ) * (q j : ℚ) = (p j : ℚ) * (q i : ℚ) := by
    exact_mod_cast cross i j
  rw [div_mul_eq_mul_div, eq_div_iff hn]
  simpa only [mul_comm] using equal

/-- Integer proportionality passes through the frequency matrix and the coordinatewise
physical scaling, even when the matrix has a kernel. -/
theorem kappa_proportional (L : Lengths) (K : IntMatrix) {p q : Mode}
    (nonzero : p ≠ 0) (parallel : RawParallel p q) :
    ∃ r : ℚ, ∀ i, kappa L (frequency K q) i = (r : ℝ) * kappa L (frequency K p) i := by
  obtain ⟨r, raw⟩ := raw_proportional nonzero parallel
  refine ⟨r, fun i => ?_⟩
  have physical : (frequency K q i : ℚ) = r * (frequency K p i : ℚ) := by
    simp only [frequency, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [raw j]
    ring
  have cast : (frequency K q i : ℝ) = (r : ℝ) * (frequency K p i : ℝ) := by
    exact_mod_cast physical
  rw [kappa_apply, kappa_apply, cast]
  ring

/-- An advecting coefficient transverse to its physical frequency annihilates the physical
frequency of any raw-parallel partner. -/
theorem dot_eq_zero (L : Lengths) (K : IntMatrix) {p q : Mode}
    (nonzero : p ≠ 0) (parallel : RawParallel p q) {z : EuclideanSpace ℂ (Fin 3)}
    (transverse : dot L (frequency K p) z = 0) : dot L (frequency K q) z = 0 := by
  obtain ⟨r, proportional⟩ := kappa_proportional L K nonzero parallel
  calc
    _ = ((r : ℝ) : ℂ) * dot L (frequency K p) z := by
      unfold dot
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [proportional i, Complex.ofReal_mul, mul_assoc]
    _ = 0 := by rw [transverse, mul_zero]

/-- At output `K(p + q)` the derivative hits the second input `Kq`, and the first input is
at `K(p + q) - Kq = Kp`. The native skip removes a zero summand. -/
theorem term_eq_zero (L : Lengths) (K : IntMatrix) {p q : Mode} (nonzero : p ≠ 0)
    (parallel : RawParallel p q) {a : Coeff} (solenoidal : Solenoidal L a) (b : Coeff) :
    term L a b (frequency K (p + q)) (frequency K q) = 0 := by
  have transverse : dot L (frequency K p) (a (frequency K p)) = 0 :=
    solenoidal (frequency K p)
  rw [term, frequency_add, add_sub_cancel_right, dot_eq_zero L K nonzero parallel transverse,
    zero_smul, smul_zero]

/-- The same parallel-pair skip removes a zero pressure summand. -/
theorem pressure_pair_eq_zero (L : Lengths) (K : IntMatrix) {p q : Mode} (nonzero : p ≠ 0)
    (parallel : RawParallel p q) {a : Coeff} (solenoidal : Solenoidal L a) (b : Coeff) :
    Pressure.pair L a b (frequency K (p + q)) (frequency K q) = 0 := by
  have transverse := solenoidal (frequency K p)
  rw [Pressure.pair, ← dot_output_frequency solenoidal, frequency_add, add_sub_cancel_right,
    dot_eq_zero L K nonzero parallel transverse, zero_mul]

end Navier.Stokes3Analytic.Reference.Parallel

/-- info: 'Navier.Stokes3Analytic.Reference.Parallel.kappa_proportional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.Parallel.kappa_proportional

/-- info: 'Navier.Stokes3Analytic.Reference.Parallel.dot_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.Parallel.dot_eq_zero

/-- info: 'Navier.Stokes3Analytic.Reference.Parallel.term_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.Parallel.term_eq_zero

/-- info: 'Navier.Stokes3Analytic.Reference.Parallel.pressure_pair_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.Parallel.pressure_pair_eq_zero
