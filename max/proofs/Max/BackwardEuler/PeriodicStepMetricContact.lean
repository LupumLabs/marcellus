import Max.BackwardEuler.LeapfrogNeutralContact
import Max.BackwardEuler.PeriodicStepMetric
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Real.Basic

/-! The checked deflation identity retains positive determinant through a simple contact. -/

namespace Max.PeriodicStepMetric

set_option autoImplicit false

open Matrix

theorem deflatedForm_det_pos_of_elliptic {F Q : Matrix (Fin 2) (Fin 2) ℝ} {q : ℝ}
    (det_one : F.det = 1) (positive_gap : 0 < 1 - (F.trace / 2) ^ 2)
    (factor : q • Q = centeredForm F) : 0 < Q.det := by
  have determinant := congrArg Matrix.det factor
  rw [Matrix.det_smul, Fintype.card_fin, centeredForm_det, det_one] at determinant
  by_contra! nonpositive
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg q) nonpositive))
    (determinant.symm ▸ positive_gap)

private theorem hasDerivAt_centeredForm {F : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {F' : Matrix (Fin 2) (Fin 2) ℝ} {s : ℝ}
    (dF : ∀ i j, HasDerivAt (fun t => F t i j) (F' i j) s) (i j : Fin 2) :
    HasDerivAt (fun t => centeredForm (F t) i j) (centeredForm F' i j) s := by
  have diagonal := ((dF 0 0).sub (dF 1 1)).div_const 2
  fin_cases i <;> fin_cases j
  · simpa [centeredForm] using (dF 1 0).const_mul (-1)
  · simpa [centeredForm] using diagonal
  · simpa [centeredForm] using diagonal
  · simpa [centeredForm] using dF 0 1

/-- At a zero of the common factor the derivative supplies the determinant of the deflated form. -/
theorem deflatedForm_det_at_contact {F Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {q : ℝ → ℝ} {s q' : ℝ} {F' : Matrix (Fin 2) (Fin 2) ℝ}
    (factor : ∀ t, q t • Q t = centeredForm (F t)) (zero : q s = 0)
    (dq : HasDerivAt q q' s) (dF : ∀ i j, HasDerivAt (fun t => F t i j) (F' i j) s)
    (dQ : ∀ i j, DifferentiableAt ℝ (fun t => Q t i j) s) :
    q' ^ 2 * (Q s).det = F'.det - (F'.trace / 2) ^ 2 := by
  have derivative : q' • Q s = centeredForm F' := by
    ext i j
    have identity : (fun t => centeredForm (F t) i j) = fun t => q t * Q t i j :=
      funext fun t => (congrFun₂ (factor t) i j).symm
    have dForm := hasDerivAt_centeredForm dF i j
    rw [identity] at dForm
    simpa only [Matrix.smul_apply, smul_eq_mul, zero, zero_mul, add_zero] using
      (dq.mul (dQ i j).hasDerivAt).unique dForm
  simpa only [Matrix.det_smul, Fintype.card_fin, centeredForm_det] using
    congrArg Matrix.det derivative

theorem deflatedForm_det_pos_at_contact {F Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {q : ℝ → ℝ} {s q' : ℝ} {F' : Matrix (Fin 2) (Fin 2) ℝ}
    (factor : ∀ t, q t • Q t = centeredForm (F t)) (zero : q s = 0)
    (dq : HasDerivAt q q' s) (dF : ∀ i j, HasDerivAt (fun t => F t i j) (F' i j) s)
    (dQ : ∀ i j, DifferentiableAt ℝ (fun t => Q t i j) s)
    (trace_zero : F'.trace = 0) (det_positive : 0 < F'.det) : 0 < (Q s).det := by
  have determinant := deflatedForm_det_at_contact factor zero dq dF dQ
  rw [trace_zero, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at determinant
  by_contra! nonpositive
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg q') nonpositive))
    (determinant.symm ▸ det_positive)

open LeapfrogNeutralContact (word wordSlope word_det wordSlope_eq word_hasDerivAt centered_contact
  centered frobeniusSq compact_conditioning_bound)

/-- A checked factor gives invariant transport and positive determinant over
the closed band when every neutral return is scalar and covered by the factor. -/
theorem word_deflatedForm_on_band {hs : List ℝ} {l u : ℝ}
    {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {q : ℝ → ℝ}
    (nonnegative : ∀ h ∈ hs, 0 ≤ h) (positive : ∃ h ∈ hs, 0 < h)
    (factor : ∀ t, q t • Q t = centeredForm (word hs t))
    (dq : Differentiable ℝ q) (dQ : ∀ i j, Differentiable ℝ (fun t => Q t i j))
    (coverage : ∀ t ∈ Set.Icc l u, 0 < 1 - ((word hs t).trace / 2) ^ 2 ∨
      ∃ ε : ℝ, word hs t = ε • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧ q t = 0) :
    ∀ t ∈ Set.Icc l u, (word hs t)ᵀ * Q t * word hs t = Q t ∧ 0 < (Q t).det := by
  intro t ht
  refine ⟨deflatedForm_transport (word_det hs t) (factor t), ?_⟩
  rcases coverage t ht with elliptic | ⟨_, scalar, zero⟩
  · exact deflatedForm_det_pos_of_elliptic (word_det hs t) elliptic (factor t)
  · obtain ⟨_, _, trace_zero, det_positive⟩ := centered_contact nonnegative positive scalar
    have dWord (i j : Fin 2) : HasDerivAt (fun s => word hs s i j) (wordSlope hs t i j) t := by
      rw [wordSlope_eq]
      exact word_hasDerivAt hs t i j
    exact deflatedForm_det_pos_at_contact factor zero (dq t).hasDerivAt dWord (fun i j => dQ i j t)
      trace_zero det_positive

private theorem centeredForm_trace_sq_le (hs : List ℝ) (t : ℝ) :
    (centeredForm (word hs t)).trace ^ 2 ≤ 2 * frobeniusSq (centered hs t) := by
  let F := word hs t
  have cross := sq_nonneg (F 0 1 + F 1 0)
  have diag₀ := sq_nonneg (F 0 0 - F.trace / 2)
  have diag₁ := sq_nonneg (F 1 1 - F.trace / 2)
  simp [centeredForm, centered, frobeniusSq, Matrix.trace_fin_two_of]
  change (-F 1 0 + F 0 1) ^ 2 ≤ 2 * (_ + _ + _ + _)
  linarith only [cross, diag₀, diag₁]

/-- A compact band of elliptic or scalar returns of a positive word has one
squared physical gain for every power. The bound is existential. -/
theorem word_uniform_power_bound {hs : List ℝ} {band : Set ℝ}
    (nonnegative : ∀ h ∈ hs, 0 ≤ h) (positive : ∃ h ∈ hs, 0 < h) (compact : IsCompact band)
    (coverage : ∀ t ∈ band, 0 < 1 - ((word hs t).trace / 2) ^ 2 ∨
      ∃ ε : ℝ, word hs t = ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    ∃ gain : ℝ, 1 ≤ gain ∧ ∀ t ∈ band, ∀ (n : ℕ) (x : Fin 2 → ℝ),
      squaredSize (word hs t ^ n *ᵥ x) ≤ gain * squaredSize x := by
  obtain ⟨B, _, bound⟩ := compact_conditioning_bound nonnegative positive compact coverage
  refine ⟨max 1 (2 * B), le_max_left _ _, fun t ht n x => ?_⟩
  have det_eq : (centeredForm (word hs t)).det = 1 - ((word hs t).trace / 2) ^ 2 := by
    rw [centeredForm_det, word_det]
  rcases coverage t ht with elliptic | ⟨_, scalar⟩
  · have det_pos : 0 < (centeredForm (word hs t)).det := det_eq ▸ elliptic
    apply elliptic_power_bound _ (word_det hs t) det_pos
    calc
      _ ≤ 2 * frobeniusSq (centered hs t) := centeredForm_trace_sq_le hs t
      _ ≤ (2 * B) * (centeredForm (word hs t)).det := by
        rw [det_eq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (bound t ht) (by norm_num)
      _ ≤ max 1 (2 * B) * (centeredForm (word hs t)).det :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) det_pos.le
  · rw [scalar_power_size (word_det hs t) scalar]
    simpa only [one_mul, squaredSize] using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (2 * B))
      (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))

end Max.PeriodicStepMetric

/-- info: 'Max.PeriodicStepMetric.word_deflatedForm_on_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PeriodicStepMetric.word_deflatedForm_on_band

/-- info: 'Max.PeriodicStepMetric.word_uniform_power_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PeriodicStepMetric.word_uniform_power_bound
