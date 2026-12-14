import Max.BackwardEuler.BackwardEulerGroupedMoments
import Max.BackwardEuler.BackwardEulerWindowMoments
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! # Corrected group witnesses for an exact Euler window -/

namespace Max.LossRelative

open Max.BackwardEulerGroupedMoments
open Matrix Set
open scoped NNReal

set_option autoImplicit false
noncomputable section

/-- True group moments enclosed by verified boxes give exact corrected weights
on the submitted support, and hence the per-step hull premise for cap transfer. -/
theorem implicitEuler_mem_convexHull_exactFlow_of_grouped_power_moments
    {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] {L : Matrix ι ι ℝ}
    (hL : L.PosSemidef) {h H : ℝ≥0} {rate : ℝ} (hrate : 0 < rate)
    {m : ℕ} (degree : Fin m → ℕ) (node : J → ℝ) (weight : Fin (m + 1) → J → ℝ)
    (cover : ∀ i, hL.isHermitian.eigenvalues i = 0 ∨
      ∃ v : Fin m, hL.isHermitian.eigenvalues i = (degree v : ℝ) * rate)
    {b r ε : ℝ} (deadline : Real.exp (-((H : ℝ) * rate)) ≤ b)
    (support : ∀ j, node j ∈ Icc b 1)
    (nonneg : ∀ k j, 0 ≤ weight k j) (normalized : ∀ k, ∑ j, weight k j = 1)
    (used : ∀ j, ∃ k, 0 < weight k j)
    (box : GroupBox (fun v => (1 + (h : ℝ) * ((degree v : ℝ) * rate))⁻¹)
      (fun k v => ∑ j, weight k j * node j ^ degree v) r ε) :
    implicitEuler L h ∈ convexHull ℝ (exactFlow L '' Iic H) := by
  let target (v : Fin m) : ℝ := (1 + (h : ℝ) * ((degree v : ℝ) * rate))⁻¹
  let feature (j : J) (v : Fin m) : ℝ := node j ^ degree v
  have close (v : Fin m) : |target v - target v| ≤ ε := by
    simpa only [sub_self, abs_zero] using box.error_nonneg
  obtain ⟨positive, mass, rows⟩ := box.coalesced_exact target close weight feature nonneg normalized
    used (fun _ _ => rfl)
  have covers (i : ι) : hL.isHermitian.eigenvalues i = 0 ∨
      ∃ d ∈ Finset.univ.image degree, hL.isHermitian.eigenvalues i = (d : ℝ) * rate := by
    rcases cover i with zero | ⟨v, value⟩
    · exact Or.inl zero
    · exact Or.inr ⟨degree v, Finset.mem_image_of_mem degree (Finset.mem_univ v), value⟩
  refine implicitEuler_mem_convexHull_exactFlow_of_power_moments hL h H hrate covers node _
    (fun j => ⟨deadline.trans (support j).1, (support j).2⟩) (fun j => (positive j).le) mass ?_
  intro d hd
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hd
  exact rows v

/-- At a fixed normalized deadline, small rates can make the two-moment hull
thin in the direction of the second difference. -/
theorem quadratic_window_moment_strip {J : Type*} [Fintype J] {γ : ℝ} (hγ : 0 ≤ γ)
    (node weight : J → ℝ) (hw : ∀ j, 0 ≤ weight j) (mass : ∑ j, weight j = 1)
    (support : ∀ j, node j ∈ Icc (Real.exp (-(3 * γ))) 1) :
    let value := 1 - 2 * (∑ j, weight j * node j) + ∑ j, weight j * node j ^ 2
    0 ≤ value ∧ value ≤ (3 * γ) ^ 2 := by
  have expand : (∑ j, weight j * (1 - node j) ^ 2) =
      1 - 2 * (∑ j, weight j * node j) + ∑ j, weight j * node j ^ 2 := by
    conv_rhs => rw [← mass]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  dsimp only
  rw [← expand]
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  · conv_rhs => rw [← one_mul ((3 * γ) ^ 2), ← mass, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    have interval : 1 - node j ≤ 3 * γ := by
      linarith only [Real.add_one_le_exp (-(3 * γ)), (support j).1]
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (sub_nonneg.mpr (support j).2) (mul_nonneg (by norm_num) hγ)).2 interval) (hw j)

namespace GroupedWindowControl

private def pilotBase : Fin 4 → ℝ := ![1 / 16, 3 / 8, 3 / 4, 1]

private def pilotWeight (k j : Fin 4) : ℝ :=
  (!![764930, 1637817, 1441957, 349600;
      730613, 1688498, 1411175, 364018;
      802425, 1539076, 1531821, 320982;
      738875, 1696362, 1376917, 382150] : Matrix (Fin 4) (Fin 4) ℝ) k j / 4194304

private def degree (i : Fin 3) : ℕ := i.val + 1

private def pilotMoment (k : Fin 4) (i : Fin 3) : ℝ :=
  ∑ j, pilotWeight k j * pilotBase j ^ degree i

private def target (i : Fin 3) : ℝ := (1 + (degree i : ℝ))⁻¹

private theorem box : GroupBox target pilotMoment (1 / 1024) (1 / 393216) := by
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, ?_⟩
  intro k i
  refine Fin.cases ?_ (fun g => ?_) k
  · simp only [nominalVertex, Fin.cons_zero]
    fin_cases i <;> norm_num [target, pilotMoment, pilotBase, pilotWeight, degree,
      Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  · simp only [nominalVertex, Fin.cons_succ]
    fin_cases g <;> fin_cases i <;> norm_num [target, pilotMoment, pilotBase, pilotWeight, degree,
      Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ, Fin.ext_iff]

/-- The uniform average of the report's pilot groups misses the first target,
even though all true moment vectors meet the correction boxes. -/
theorem pilot_uniform_first_moment : (∑ k, (1 / 4 : ℝ) * pilotMoment k 0) =
    134217801 / 268435456 := by
  norm_num [pilotMoment, pilotBase, pilotWeight, degree, Fin.sum_univ_four,
    Matrix.cons_val_two, Matrix.cons_val_three]

/-- The same pilots attain the closed margin boundary, beyond their fitting tolerance. -/
theorem grouped_three_rate_margin_boundary :
    (fun i => target i + 1 / 6144) ∈ convexHull ℝ (Set.range pilotMoment) := by
  apply box.mem_convexHull_of_margin
  intro i
  change |target i + 1 / 6144 - target i| ≤ (1 / 1024 : ℝ) / (2 * 3)
  rw [add_sub_cancel_left]
  norm_num

/-- The same pilot data and the exact inverse correction admit a window of
length four for the generator with rates one, two and three. -/
theorem grouped_three_rate_window :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun i => (degree i : ℝ)
    implicitEuler A 1 ∈ convexHull ℝ (exactFlow A '' Iic 4) := by
  intro A
  have hA : A.PosSemidef := Matrix.PosSemidef.diagonal (fun _ => Nat.cast_nonneg _)
  have cover (i : Fin 3) : hA.isHermitian.eigenvalues i = 0 ∨
      ∃ v : Fin 3, hA.isHermitian.eigenvalues i = (degree v : ℝ) * 1 := by
    have member := hA.isHermitian.eigenvalues_mem_spectrum_real i
    change hA.isHermitian.eigenvalues i ∈ spectrum ℝ (Matrix.diagonal fun i => (degree i : ℝ)) at member
    rw [spectrum_diagonal] at member
    obtain ⟨j, value⟩ := member
    exact Or.inr ⟨j, by simpa only [mul_one] using value.symm⟩
  have positive (k j : Fin 4) : 0 < pilotWeight k j := by
    fin_cases k <;> fin_cases j <;>
      norm_num [pilotWeight, Matrix.cons_val_two, Matrix.cons_val_three]
  refine implicitEuler_mem_convexHull_exactFlow_of_grouped_power_moments hA (rate := 1)
    (by norm_num) degree pilotBase pilotWeight cover (b := 1 / 16) (r := 1 / 1024) (ε := 1 / 393216) ?_ ?_
    (fun k j => (positive k j).le) ?_ (fun j => ⟨0, positive 0 j⟩) ?_
  · apply exp_neg_le_of_taylor_lower (terms := 4) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · intro j
    fin_cases j <;> norm_num [pilotBase, Matrix.cons_val_two, Matrix.cons_val_three, Set.mem_Icc]
  · intro k
    fin_cases k <;> norm_num [pilotWeight, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  · simp only [NNReal.coe_one, one_mul, mul_one]
    exact box

/-- info: 'Max.LossRelative.GroupedWindowControl.grouped_three_rate_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms grouped_three_rate_window

end GroupedWindowControl

/-- info: 'Max.LossRelative.quadratic_window_moment_strip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_window_moment_strip

end

end Max.LossRelative
