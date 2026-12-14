import Navier.Semantics.RadauHistoryContraction.Stages

/-! Weighted perturbations and the decaying response to local endpoint defects. -/

namespace Navier.Semantics.RadauHistoryContraction

set_option autoImplicit false

noncomputable section

variable {L R P : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedSpace ℝ L] [NormedSpace ℝ R] in
theorem difference_triangle (X Y Z : CoupledHistory L R P) :
    (X.difference Z).weightedNorm ≤ (X.difference Y).weightedNorm +
      (Y.difference Z).weightedNorm := by
  simp only [weightedNorm_eq_product_norm]
  have coordinates :
      scaledCoordinates (L × R) (P × P) (X.difference Z) =
        scaledCoordinates (L × R) (P × P) (X.difference Y) +
          scaledCoordinates (L × R) (P × P) (Y.difference Z) := by
    apply Prod.ext
    · change X.state - Z.state = (X.state - Y.state) + (Y.state - Z.state)
      abel
    · apply Prod.ext
      · change (16 : ℝ) • (X.recent - Z.recent) =
          (16 : ℝ) • (X.recent - Y.recent) + (16 : ℝ) • (Y.recent - Z.recent)
        simp only [smul_sub]
        abel
      · change (8 : ℝ) • (X.older - Z.older) =
          (8 : ℝ) • (X.older - Y.older) + (8 : ℝ) • (Y.older - Z.older)
        simp only [smul_sub]
        abel
  rw [coordinates]
  exact norm_add_le _ _

theorem macroStep_difference_bound (A : Port L P) (B : Port R P) {h : ℝ}
    (hh : 0 ≤ h) (hs : h ≤ 1 / 64) (X Y : CoupledHistory L R P) :
    ((macroStep A B h X).difference (macroStep A B h Y)).weightedNorm ≤
      (1 - h / 2) * (X.difference Y).weightedNorm := by
  rw [macroStep_difference A B hh]
  simpa using macroStep_iterate A B hh hs (X.difference Y) 1

private theorem decay_gap {h : ℝ} (hh : 0 ≤ h) (hs : h ≤ 1 / 1024) :
    63 * h / 128 ≤ 1 - h / 2 - Real.exp (-h) := by
  have exp_le : Real.exp (-h) ≤ 1 / (1 + h) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp h)
  have series : 1 / (1 + h) ≤ 1 - h + h ^ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 1 + h)).mpr
    nlinarith only [pow_nonneg hh 3]
  have quad : h ^ 2 ≤ h / 128 := by
    have h128 : h ≤ 1 / 128 := hs.trans (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left h128 hh]
  linarith only [exp_le, series, quad]

theorem reference_decay_le {h : ℝ} (hh : 0 ≤ h) (hs : h ≤ 1 / 1024) (n : ℕ) :
    Real.exp (-(n : ℝ) * h) ≤ (1 - h / 2) ^ n := by
  have exponent : -(n : ℝ) * h = (n : ℝ) * (-h) := by ring
  rw [exponent, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [decay_gap hh hs]) _

/-- The subtraction accounts for the faster decay of the reference defect.
This gives a geometric bound for the error recurrence. -/
theorem decaying_defect_bound (e : ℕ → ℝ) {h M : ℝ}
    (hh : 0 ≤ h) (hs : h ≤ 1 / 1024) (hM : 0 ≤ M)
    (start : e 0 ≤ 328 * M * h ^ 3)
    (step : ∀ n, e (n + 1) ≤ (1 - h / 2) * e n +
      896 * M * h ^ 4 * Real.exp (-h) ^ n) (n : ℕ) :
    e n ≤ 2150 * M * h ^ 3 * (1 - h / 2) ^ n := by
  let q := 1 - h / 2
  let r := Real.exp (-h)
  let d := 1822 * M * h ^ 3
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hr : 0 ≤ r := Real.exp_nonneg _
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have absorb : 896 * M * h ^ 4 + d * r ≤ q * d := by
    have charged := mul_le_mul_of_nonneg_right (decay_gap hh hs) hd
    dsimp [d, q, r] at *
    nlinarith only [charged, show 0 ≤ M * h ^ 4 by positivity]
  have envelope (k : ℕ) : e k + d * r ^ k ≤ 2150 * M * h ^ 3 * q ^ k := by
    induction k with
    | zero =>
      simp only [pow_zero, mul_one]
      dsimp [d]
      linarith only [start]
    | succ k ih =>
      calc
        _ ≤ q * e k + 896 * M * h ^ 4 * r ^ k + d * r ^ (k + 1) :=
          add_le_add (step k) le_rfl
        _ = q * e k + (896 * M * h ^ 4 + d * r) * r ^ k := by rw [pow_succ]; ring
        _ ≤ q * e k + (q * d) * r ^ k :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right absorb (pow_nonneg hr _))
        _ = q * (e k + d * r ^ k) := by ring
        _ ≤ q * (2150 * M * h ^ 3 * q ^ k) := mul_le_mul_of_nonneg_left ih hq
        _ = _ := by rw [pow_succ]; ring
  exact (le_add_of_nonneg_right (mul_nonneg hd (pow_nonneg hr n))).trans (envelope n)

end

end Navier.Semantics.RadauHistoryContraction
