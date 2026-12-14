import Max.BackwardEuler.BackwardEulerDeadlineCutoff
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! # Spectral evidence for transformed two-rate cutoff decisions -/

namespace Max.LossRelative

open Matrix Set
open scoped NNReal

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}

private theorem physicalCutoff_pow (H : ℝ≥0) (rate : ℝ) (k : ℕ) :
    Real.exp (-((H : ℝ) * ((k : ℝ) * rate))) = Real.exp (-((H : ℝ) * rate)) ^ k := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private theorem power_target (h : ℝ≥0) (rate : ℝ) (d : ℕ) :
    eulerPowerMoment ((h : ℝ) * rate) d = (1 + (h : ℝ) * ((d : ℝ) * rate))⁻¹ := by
  rw [eulerPowerMoment, show (h : ℝ) * rate * d = (h : ℝ) * ((d : ℝ) * rate) by ring]

/-- A covering list and a checked transformed cutoff give the per-step hull
premise for bounded read-cap transfer. Normalization handles the zero modes. -/
theorem implicitEuler_mem_convexHull_exactFlow_of_transformed_cutoff (hL : L.PosSemidef)
    {h H : ℝ≥0} (hh : 0 < h) {rate : ℝ} (hrate : 0 < rate)
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) {c : ℝ}
    (hc : 0 < c) (hcu : c < eulerPowerMoment ((h : ℝ) * rate) k)
    (cover : ∀ i, hL.isHermitian.eigenvalues i = 0 ∨
      ∃ d ∈ ({k, n} : Finset ℕ), hL.isHermitian.eigenvalues i = (d : ℝ) * rate)
    (deadline : Real.exp (-((H : ℝ) * ((k : ℝ) * rate))) ≤ c)
    (test : TransformedCutoffTest ((h : ℝ) * rate) k n c) :
    implicitEuler L h ∈ convexHull ℝ (exactFlow L '' Iic H) := by
  have law := transformedCutoffLaw_of_test (mul_pos hh hrate) hk hkn hc hcu test
  refine implicitEuler_mem_convexHull_exactFlow_of_power_moments hL h H hrate cover _ _
    (fun j => ⟨?_, (law.support j).1.2⟩) law.nonneg law.mass ?_
  · apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (law.support j).1.1.le hk.ne').mp
    rw [← physicalCutoff_pow]
    exact deadline.trans (law.support j).2
  · intro d hd
    rw [← power_target]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact law.moment_k
    · exact law.moment_n

/-- A failed transformed cutoff excludes the operator window when both rates
used by the test are proved present in the submitted generator. -/
theorem implicitEuler_not_mem_convexHull_exactFlow_of_transformed_cutoff (hL : L.PosSemidef)
    {h H : ℝ≥0} (hh : 0 < h) {rate : ℝ} (hrate : 0 < rate)
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) {c : ℝ}
    (hc : 0 < c) (hcu : c < eulerPowerMoment ((h : ℝ) * rate) k)
    (present : ∀ d ∈ ({k, n} : Finset ℕ),
      ∃ i, hL.isHermitian.eigenvalues i = (d : ℝ) * rate)
    (deadline : c ≤ Real.exp (-((H : ℝ) * ((k : ℝ) * rate))))
    (failed : ¬ TransformedCutoffTest ((h : ℝ) * rate) k n c) :
    implicitEuler L h ∉ convexHull ℝ (exactFlow L '' Iic H) := by
  intro feasible
  obtain ⟨J, inst, node, weight, support, nonneg, mass, moments⟩ :=
    exists_power_moments_of_implicitEuler_mem_convexHull hL hrate present feasible
  have law : TransformedCutoffLaw ((h : ℝ) * rate) k n c node weight := by
    refine ⟨nonneg, mass, ?_, ?_, ?_⟩
    · intro j
      refine ⟨⟨(Real.exp_pos _).trans_le (support j).1, (support j).2⟩, deadline.trans ?_⟩
      rw [physicalCutoff_pow]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (support j).1 k
    · exact (moments k (by simp)).trans (power_target h rate k).symm
    · exact (moments n (by simp)).trans (power_target h rate n).symm
  exact failed (law.test (mul_pos hh hrate) hk hkn hc hcu)

/-- The unit operator admits a unit deadline. Its covering list may include
the unused rate two, even though matching both listed moments is impossible. -/
theorem two_rate_cover_can_fail_at_unit_window :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    ∃ hA : A.PosSemidef,
      (∀ i, hA.isHermitian.eigenvalues i = 0 ∨
        ∃ d ∈ ({1, 2} : Finset ℕ), hA.isHermitian.eigenvalues i = (d : ℝ) * 1) ∧
      implicitEuler A 1 ∈ convexHull ℝ (exactFlow A '' Iic 1) ∧
      ¬ ∃ (J : Type) (_ : Fintype J) (node weight : J → ℝ),
        TransformedCutoffLaw 1 1 2 (Real.exp (-1)) node weight := by
  intro A
  have hA : A.PosSemidef := Matrix.PosSemidef.one
  have cover := eigenvalues_covered_of_power_annihilator hA (rate := 1) (degrees := {1})
    (by simp [A])
  refine ⟨hA, fun i => (cover i).imp_right ?_, ?_, ?_⟩
  · rintro ⟨d, hd, eq⟩
    have at_one := Finset.mem_singleton.mp hd
    subst d
    exact ⟨1, Finset.mem_insert_self 1 {2}, eq⟩
  · refine implicitEuler_mem_convexHull_exactFlow_of_power_moments hA 1 1
      (by norm_num) cover (fun _ : Fin 1 => (1 / 2 : ℝ)) (fun _ => 1) ?_ ?_ ?_ ?_
    · intro j
      constructor
      · simpa only [NNReal.coe_one, one_mul] using exp_neg_le_of_taylor_lower
          (terms := 2) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num [Finset.sum_range_succ])
      · norm_num
    · intro j
      norm_num
    · simp
    · intro d hd
      rw [Finset.mem_singleton.mp hd]
      norm_num [Fin.sum_univ_one]
  · rintro ⟨J, inst, node, weight, law⟩
    exact unit_time_quadratic_exclusion law

/-- The same two-rate operator accepts the cubic lower evidence at `6/5`
and is excluded at one by the quadratic upper evidence. -/
theorem transformed_quadratic_window_control :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    implicitEuler A 1 ∈ convexHull ℝ (exactFlow A '' Iic (6 / 5)) ∧
      implicitEuler A 1 ∉ convexHull ℝ (exactFlow A '' Iic 1) := by
  intro A
  have hA : A.PosSemidef := Matrix.PosSemidef.diagonal (fun i => by fin_cases i <;> norm_num)
  have spectra : spectrum ℝ A = ({1, 2} : Set ℝ) := by
    change spectrum ℝ (Matrix.diagonal ![(1 : ℝ), 2]) = _
    rw [spectrum_diagonal]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have cover (i : Fin 2) : hA.isHermitian.eigenvalues i = 0 ∨
      ∃ d ∈ ({1, 2} : Finset ℕ), hA.isHermitian.eigenvalues i = (d : ℝ) * 1 := by
    have observable := hA.isHermitian.eigenvalues_mem_spectrum_real i
    rw [spectra] at observable
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at observable
    rcases observable with first | second
    · exact Or.inr ⟨1, by simp, by simpa only [Nat.cast_one, mul_one] using first⟩
    · exact Or.inr ⟨2, by simp, by simpa only [Nat.cast_ofNat, mul_one] using second⟩
  have present (d : ℕ) (hd : d ∈ ({1, 2} : Finset ℕ)) :
      ∃ i, hA.isHermitian.eigenvalues i = (d : ℝ) * 1 := by
    have observable : (d : ℝ) * 1 ∈ spectrum ℝ A := by
      rw [spectra]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> norm_num
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at observable
    exact observable
  constructor
  · apply implicitEuler_mem_convexHull_exactFlow_of_transformed_cutoff hA
      (by norm_num) (rate := 1) (by norm_num) (k := 1) (n := 2) (by norm_num) (by norm_num)
      (c := 1 / 3) (by norm_num) (by norm_num [eulerPowerMoment]) cover
    · simpa only [NNReal.coe_div, NNReal.coe_ofNat, Nat.cast_one, mul_one]
        using six_fifths_taylor_control.2.2
    · norm_num [TransformedCutoffTest, transformedCutoffR, eulerPowerMoment]
  · apply implicitEuler_not_mem_convexHull_exactFlow_of_transformed_cutoff hA
      (by norm_num) (rate := 1) (by norm_num) (k := 1) (n := 2) (by norm_num) (by norm_num)
      (c := 7 / 20) (by norm_num) (by norm_num [eulerPowerMoment]) present
    · simpa only [NNReal.coe_one, Nat.cast_one, mul_one] using unit_time_taylor_control.2.2
    · norm_num [TransformedCutoffTest, transformedCutoffR, eulerPowerMoment]

/-- info: 'Max.LossRelative.implicitEuler_mem_convexHull_exactFlow_of_transformed_cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms implicitEuler_mem_convexHull_exactFlow_of_transformed_cutoff

/-- info: 'Max.LossRelative.implicitEuler_not_mem_convexHull_exactFlow_of_transformed_cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms implicitEuler_not_mem_convexHull_exactFlow_of_transformed_cutoff

/-- info: 'Max.LossRelative.two_rate_cover_can_fail_at_unit_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_rate_cover_can_fail_at_unit_window

/-- info: 'Max.LossRelative.transformed_quadratic_window_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transformed_quadratic_window_control

end Max.LossRelative
