import Max.Arithmetic.LedgerStepReplay

/-!
# What an accepted remesh step forces

If `Max.LedgerStepReplay.check` accepts a step, the decoded residual `E = W - L diag(d) Lᵀ`, with
`W = 2c D - a h hᵀ - G/a`, is symmetric and diagonally dominant and every decoded pivot is
nonnegative. These rational properties are necessary for acceptance, not sufficient: `check` also
validates the encoding (dimension, table lengths, integer symmetry, the unit pattern of `L`) and
refuses a replay whose cleared integers reach `2 ^ 512`, so steps with equal decoded tables can get
different verdicts (`zero_read_decodes`, `zero_read_accepted` and `zero_read_overflow` in
`Max.LedgerStepCompletenessControls`). This module records what acceptance forces beyond
`W ⪰ 0`, over the exact rationals `ℚ`.

Coefficients. `Step.formAt s c` is the decoded form of `s` with the coefficient replaced by an
arbitrary `c`, so `s.form = s.formAt s.coefficient`. `pairCertificate_of_check_of_le`: if `check s`
accepts and the decoded tables are the Gram data of a spanning family, the pair has the static
certificate with every real coefficient `c ≥ s.coefficient`. It needs nothing beyond the
hypotheses of `pairCertificate_of_check`, because `PairCertificate` is monotone in the
coefficient with no positivity hypothesis (`pairCertificate_mono`). `formAt_posSemidef_of_le`
carries positive semidefiniteness of the form from `c` to every `c' ≥ c` when the decoded `D` is
positive semidefinite; `negative_residual_form` in `Max.LedgerStepCompletenessControls` shows
that this hypothesis cannot be dropped.

Kernels. `kernel_of_check`: if `check s` accepts and `W v = 0` for a rational vector `v`, then
`E v = 0`, `d k * (Lᵀ v) k = 0` for every `k`, a positive off-diagonal `E i j` forces
`v i = -v j`, a negative one forces `v i = v j`, and `v i ≠ 0` forces zero slack in row `i`:
`E i i = ∑ j ≠ i, |E i j|`. `excess_eq_zero_of_kernel`: if moreover `v` has no zero entry and
pairwise distinct absolute values, then `E = 0` and `W = L diag(d) Lᵀ` exactly.

Pivot grid. By `lower_square_of_check` the first row of an accepted `L` is the first unit row, so
`factor_first_row` gives `(L diag(d) Lᵀ) 0 j = d 0 * L j 0`. The first pivot is `p / p_d` with an
integer `p ≥ 0` and the pivot denominator `p_d`, and it is at most `W 0 0`.
`row_dominant_of_check`: if `W 0 0 * p_d < 1`, acceptance forces the first row of `W` itself to be
diagonally dominant, because that pivot must vanish. `entry_le_of_check` keeps one entry of that
row: `|W 0 j| ≤ W 0 0` for `j ≠ 0`.

Accepted steps also give `lower_square_of_check` (the decoded `L` is the identity on and above the
diagonal), `excess_symm_of_check`, `excess_dominant_of_check` and `pivots_nonneg_of_check`.
`quadratic_split` writes `x ⬝ᵥ A x` for a symmetric `A` as the row slacks weighted by `x i ^ 2` plus
the nonnegative `dominanceGap A x i j`, and `dominant_quadratic_zero` reads off the kernel facts.

`SameData s t` says that the encodings of `s` and `t` agree field by field in everything but the
factor `L`, `d`; equal rational values in different encodings do not satisfy it.
-/

namespace Max.LedgerStepReplay

open Matrix RemeshingProjectionCycle RemeshingProjectionLedger RemeshingProjectionLedgerForm
open scoped InnerProductSpace

set_option autoImplicit false

section Coefficient

/-- `2c D - a h hᵀ - G/a` for the decoded tables of `s` and an arbitrary coefficient `c` in a
field `K`. -/
def Step.formAt {K : Type*} [Field K] (s : Step) (c : K) :
    Matrix (Fin s.dimension) (Fin s.dimension) K :=
  (2 * c) • s.residual.square s.dimension -
    s.weight (K := K) • vecMulVec (s.read.vector s.dimension) (s.read.vector s.dimension) -
    (s.weight (K := K))⁻¹ • s.gram.square s.dimension

/-- The decoded form of `s` is its form at the decoded coefficient. -/
theorem Step.form_eq_formAt {K : Type*} [Field K] (s : Step) :
    s.form (K := K) = s.formAt s.coefficient := rfl

/-- If the decoded `D` of `s` is positive semidefinite over `ℚ`, `c ≤ c'` and the form of `s` at
`c` is positive semidefinite, so is the form at `c'`. `negative_residual_accepted` and
`negative_residual_form` show that the hypothesis on `D` cannot be dropped. -/
theorem formAt_posSemidef_of_le {s : Step} {c c' : ℚ}
    (residual : (s.residual.square (K := ℚ) s.dimension).PosSemidef) (le : c ≤ c')
    (form : (s.formAt c).PosSemidef) : (s.formAt c').PosSemidef := by
  have split : s.formAt c' = s.formAt c + (2 * (c' - c)) • s.residual.square s.dimension := by
    simp only [Step.formAt]
    rw [show 2 * c' = 2 * c + 2 * (c' - c) by ring, add_smul]
    abel
  rw [split]
  exact form.add (residual.smul (by linarith : (0 : ℚ) ≤ 2 * (c' - c)))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Let `check s` accept, let every field fixed by `source` and orthogonal to the common space be
a combination of `ψ`, and let the decoded `G`, `D` and `h` of `s` be the Gram table of `ψ`, the
Gram table of its `target` residuals and their reads by `e`. Then the pair has the static
certificate with every real coefficient `c` at least the decoded coefficient of `s`. No second
replay at `c` is needed, and no hypothesis on `D` beyond the residual relation. -/
theorem pairCertificate_of_check_of_le {source target common : Projection H} {e : H} {s : Step}
    {c : ℝ} (accepted : check s = .ok ()) (le : s.coefficient ≤ c) (ψ : Fin s.dimension → H)
    (spans : ∀ y, source y = y → common y = 0 → ∃ u : Fin s.dimension → ℝ, ∑ i, u i • ψ i = y)
    (gram : ∀ i j, ⟪ψ i, ψ j⟫_ℝ = s.gram.square s.dimension i j)
    (residual : ∀ i j,
      ⟪ψ i - target (ψ i), ψ j - target (ψ j)⟫_ℝ = s.residual.square s.dimension i j)
    (read : ∀ i, ⟪e, ψ i - target (ψ i)⟫_ℝ = s.read.vector s.dimension i) :
    PairCertificate source target common e c :=
  pairCertificate_mono (pairCertificate_of_check accepted ψ spans gram residual read) le

end Coefficient

section Facts

/-- `s` and `t` have the same dimension and the same numerators and denominators in the tables
`G`, `D`, `h`, the weight and the coefficient; the factor `L`, `d` may differ. This compares
encodings, not rational values. -/
def SameData (s t : Step) : Prop :=
  s.dimension = t.dimension ∧ s.gram = t.gram ∧ s.residual = t.residual ∧ s.read = t.read ∧
    s.weightNumerator = t.weightNumerator ∧ s.weightDenominator = t.weightDenominator ∧
    s.coefficientNumerator = t.coefficientNumerator ∧
    s.coefficientDenominator = t.coefficientDenominator

/-- A step with the data of `t` is `t` with its own factor. -/
theorem eq_with_of_sameData {s t : Step} (same : SameData s t) :
    s = { t with lower := s.lower, pivots := s.pivots } := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := same
  cases s
  cases t
  simp_all

/-- The facts of `facts_of_check`, together with the unit lower pattern of `L`. -/
theorem checks_of_check {s : Step} (h : check s = .ok ()) :
    checkSymmetric .gram s.gram s.dimension = .ok () ∧
      checkSymmetric .residual s.residual s.dimension = .ok () ∧
      checkUnitLower s.lower s.dimension = .ok () ∧
      checkPivots s.pivots s.dimension = .ok () ∧
      ∃ sc, scales s = some sc ∧ checkRows s sc = .ok () := by
  unfold check at h
  obtain ⟨-, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := bind_ok h
  obtain ⟨gram, h⟩ := bind_ok h
  obtain ⟨residual, h⟩ := bind_ok h
  obtain ⟨lower, h⟩ := bind_ok h
  obtain ⟨pivots, h⟩ := bind_ok h
  refine ⟨gram, residual, lower, pivots, ?_⟩
  split at h
  · cases h
  · exact ⟨_, by assumption, h⟩

/-- If the unit lower check of `lower` passes in dimension `n`, then for `i ≤ j < n` the numerator
of `L` at `(i, j)` is the denominator of `lower` when `j = i` and zero otherwise. -/
theorem unit_of_check {lower : Table} {n : ℕ} (h : checkUnitLower lower n = .ok ()) {i j : ℕ}
    (hij : i ≤ j) (hj : j < n) :
    lower.at (i * n + j) = if j = i then ((lower.denominator : ℕ) : ℤ) else 0 := by
  have row := forM_ok _ _ h i (List.mem_range.mpr (lt_of_le_of_lt hij hj))
  have none : upperDefect lower (lower.denominator : ℕ) n i = none := by
    split at row
    · cases row
    · assumption
  rw [upperDefect, List.find?_eq_none] at none
  simpa using none j (List.mem_range'_1.mpr ⟨hij, by omega⟩)

/-- On and above the diagonal, the decoded `L` of an accepted step is the identity. -/
theorem lower_square_of_check {s : Step} (h : check s = .ok ()) (i j : Fin s.dimension)
    (hij : i ≤ j) : s.lower.square (K := ℚ) s.dimension i j = if i = j then 1 else 0 := by
  obtain ⟨-, -, unit, -⟩ := checks_of_check h
  have entry := unit_of_check unit (Fin.le_iff_val_le_val.mp hij) j.2
  simp only [Table.square, Matrix.of_apply, entry]
  by_cases same : i = j
  · subst same
    simp
  · have : (j : ℕ) ≠ i := fun e => same (Fin.ext e.symm)
    simp [this, same]

/-- If `scales s = some sc`, each decoded entry of `E` is the cleared integer entry
`residualInt s sc i j` over the clearing multiplier `K l_d² p_d`. -/
theorem excess_entry {s : Step} {sc : Scales} (hsc : scales s = some sc) (i j : Fin s.dimension) :
    s.excess (K := ℚ) i j = (residualInt s sc i j : ℚ) / s.clearing := by
  rw [← excess_mul_clearing hsc i j, mul_div_cancel_right₀ _ (clearing_pos (K := ℚ) s).ne']

/-- The decoded `E` of an accepted step is symmetric. -/
theorem excess_symm_of_check {s : Step} (h : check s = .ok ()) (i j : Fin s.dimension) :
    s.excess (K := ℚ) j i = s.excess i j := by
  obtain ⟨gramSymm, residualSymm, -, -, sc, hsc, -⟩ := checks_of_check h
  have hG := symmetric_of_check gramSymm i.2 j.2
  have hD := symmetric_of_check residualSymm i.2 j.2
  have terms : factorTerm s j i = factorTerm s i j := funext fun k => by
    unfold factorTerm
    ring
  rw [excess_entry hsc, excess_entry hsc, residualInt, residualInt, ← hG, ← hD, terms]
  ring_nf

/-- Each row of the decoded `E` of an accepted step is diagonally dominant. -/
theorem excess_dominant_of_check {s : Step} (h : check s = .ok ()) (i : Fin s.dimension) :
    ∑ j, (if i = j then 0 else |s.excess (K := ℚ) i j|) ≤ s.excess i i := by
  obtain ⟨-, -, -, -, sc, hsc, rows⟩ := checks_of_check h
  obtain ⟨entries, hrow, hdom⟩ := rows_of_check rows i.2
  have values (j : Fin s.dimension) : entries.getD j 0 = residualInt s sc i j := by
    have value := mapM_getD hrow j (by simp)
    simp only [List.getElem_range] at value
    exact residualEntry_eq value
  have sum := dominant_sum hdom
  rw [sum_range_map] at sum
  simp only [values, Fin.val_inj] at sum
  have cast : ∑ j, (if i = j then 0 else |(residualInt s sc i j : ℚ)|) ≤
      (residualInt s sc i i : ℚ) := by
    exact_mod_cast sum
  have pos := clearing_pos (K := ℚ) s
  calc
    ∑ j, (if i = j then 0 else |s.excess (K := ℚ) i j|) =
        (∑ j, (if i = j then 0 else |(residualInt s sc i j : ℚ)|)) / s.clearing := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [excess_entry hsc]
      split_ifs <;> simp [abs_div, abs_of_pos pos]
    _ ≤ (residualInt s sc i i : ℚ) / s.clearing := div_le_div_of_nonneg_right cast pos.le
    _ = s.excess i i := (excess_entry hsc i i).symm

/-- The decoded pivots of an accepted step are nonnegative. -/
theorem pivots_nonneg_of_check {s : Step} (h : check s = .ok ()) (k : Fin s.dimension) :
    0 ≤ s.pivots.vector (K := ℚ) s.dimension k := by
  obtain ⟨-, -, -, pivots, -⟩ := checks_of_check h
  exact div_nonneg (Int.cast_nonneg (pivot_nonneg_of_check pivots k.2)) (by positivity)

end Facts

section Dominant

variable {n : ℕ}

/-- For a square matrix `A` and a vector `x`, the gap of the dominance bound in the pair `i, j`:
zero on the diagonal, and `A i j * x i * x j + |A i j| * (x i ^ 2 + x j ^ 2) / 2` off it. -/
def dominanceGap (A : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ) (i j : Fin n) : ℚ :=
  if i = j then 0 else A i j * (x i * x j) + |A i j| * (x i ^ 2 + x j ^ 2) / 2

/-- Every dominance gap is nonnegative. -/
theorem dominanceGap_nonneg (A : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ) (i j : Fin n) :
    0 ≤ dominanceGap A x i j := by
  unfold dominanceGap
  split_ifs
  · exact le_rfl
  · have lower : -(|A i j| * |x i * x j|) ≤ A i j * (x i * x j) := by
      rw [← abs_mul]
      exact neg_abs_le _
    have product : 2 * |x i * x j| ≤ x i ^ 2 + x j ^ 2 := by
      rw [abs_mul]
      nlinarith only [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
    nlinarith only [lower, product, abs_nonneg (A i j)]

/-- For a symmetric `A`, the quadratic form splits into the row slacks weighted by `x i ^ 2` and
the dominance gaps. -/
theorem quadratic_split (A : Matrix (Fin n) (Fin n) ℚ) (symm : ∀ i j, A j i = A i j)
    (x : Fin n → ℚ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ i, x i ^ 2 * (A i i - ∑ j, (if i = j then 0 else |A i j|)) +
      ∑ i, ∑ j, dominanceGap A x i j := by
  set B : Fin n → Fin n → ℚ := fun i j => if i = j then 0 else |A i j|
  have point (i j : Fin n) : x i * (A i j * x j) = (if i = j then x i ^ 2 * A i i else 0) +
      (dominanceGap A x i j - B i j * x i ^ 2 / 2 - B i j * x j ^ 2 / 2) := by
    unfold dominanceGap
    by_cases same : i = j
    · subst same
      simp [B]
      ring
    · simp [B, same]
      ring
  have swap : ∑ i, ∑ j, B i j * x j ^ 2 / 2 = ∑ i, ∑ j, B i j * x i ^ 2 / 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [B, symm, eq_comm]
  have rows : ∑ i, x i ^ 2 * ∑ j, B i j = 2 * ∑ i, ∑ j, B i j * x i ^ 2 / 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have total : x ⬝ᵥ (A *ᵥ x) = ∑ i, x i ^ 2 * A i i + ∑ i, ∑ j, dominanceGap A x i j -
      ∑ i, ∑ j, B i j * x i ^ 2 / 2 - ∑ i, ∑ j, B i j * x j ^ 2 / 2 := by
    simp only [dotProduct, mulVec, Finset.mul_sum, point, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  rw [total, swap]
  simp only [mul_sub, Finset.sum_sub_distrib]
  change _ = _ - ∑ i, x i ^ 2 * ∑ j, B i j + _
  rw [rows]
  ring

/-- Let `A` be symmetric with diagonally dominant rows and `x ⬝ᵥ A x = 0`. A positive
off-diagonal `A i j` forces `x i = -x j`, a negative one forces `x i = x j`, and `x i ≠ 0` forces
`A i i = ∑ j ≠ i, |A i j|`. -/
theorem dominant_quadratic_zero (A : Matrix (Fin n) (Fin n) ℚ) (symm : ∀ i j, A j i = A i j)
    (dominant : ∀ i, ∑ j, (if i = j then 0 else |A i j|) ≤ A i i) (x : Fin n → ℚ)
    (zero : x ⬝ᵥ (A *ᵥ x) = 0) :
    (∀ i j, i ≠ j → 0 < A i j → x i = -x j) ∧ (∀ i j, i ≠ j → A i j < 0 → x i = x j) ∧
      ∀ i, x i ≠ 0 → ∑ j, (if i = j then 0 else |A i j|) = A i i := by
  rw [quadratic_split A symm x] at zero
  have slack_nonneg : ∀ i ∈ Finset.univ,
      0 ≤ x i ^ 2 * (A i i - ∑ j, (if i = j then 0 else |A i j|)) :=
    fun i _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (dominant i))
  have gap_nonneg : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, dominanceGap A x i j :=
    fun i _ => Finset.sum_nonneg fun j _ => dominanceGap_nonneg A x i j
  have slacks := Finset.sum_nonneg slack_nonneg
  have gaps := Finset.sum_nonneg gap_nonneg
  have slack_zero := (Finset.sum_eq_zero_iff_of_nonneg slack_nonneg).mp (by linarith)
  have row_zero := (Finset.sum_eq_zero_iff_of_nonneg gap_nonneg).mp (by linarith)
  have gap_zero (i j : Fin n) : dominanceGap A x i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => dominanceGap_nonneg A x i j).mp
      (row_zero i (Finset.mem_univ _)) j (Finset.mem_univ _)
  refine ⟨fun i j ne pos => ?_, fun i j ne neg => ?_, fun i nonzero => ?_⟩
  · have g := gap_zero i j
    simp only [dominanceGap, ne, if_false, abs_of_pos pos] at g
    have square : (x i + x j) ^ 2 = 0 := by
      have : A i j * (x i + x j) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h pos.ne'
      · exact h
    linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp square]
  · have g := gap_zero i j
    simp only [dominanceGap, ne, if_false, abs_of_neg neg] at g
    have square : (x i - x j) ^ 2 = 0 := by
      have : A i j * (x i - x j) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h neg.ne
      · exact h
    linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp square]
  · have s := slack_zero i (Finset.mem_univ _)
    rcases mul_eq_zero.mp s with h | h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) nonzero
    · linarith

end Dominant

section Kernel

/-- Let `check s` accept and let `v` be a rational vector with `W v = 0` for the decoded
`W = 2c D - a h hᵀ - G/a` of `s`. With the decoded `E = W - L diag(d) Lᵀ`: `E v = 0`, every
`d k * (Lᵀ v) k` vanishes, a positive off-diagonal `E i j` forces `v i = -v j`, a negative one
forces `v i = v j`, and `v i ≠ 0` forces `E i i = ∑ j ≠ i, |E i j|`. -/
theorem kernel_of_check {s : Step} (accepted : check s = .ok ()) {v : Fin s.dimension → ℚ}
    (kernel : s.form (K := ℚ) *ᵥ v = 0) :
    s.excess (K := ℚ) *ᵥ v = 0 ∧
      (∀ k, s.pivots.vector (K := ℚ) s.dimension k *
        ((s.lower.square (K := ℚ) s.dimension)ᵀ *ᵥ v) k = 0) ∧
      (∀ i j, i ≠ j → 0 < s.excess (K := ℚ) i j → v i = -v j) ∧
      (∀ i j, i ≠ j → s.excess (K := ℚ) i j < 0 → v i = v j) ∧
      ∀ i, v i ≠ 0 → ∑ j, (if i = j then 0 else |s.excess (K := ℚ) i j|) = s.excess i i := by
  have split : s.form (K := ℚ) = s.excess + s.lower.square s.dimension *
      diagonal (s.pivots.vector s.dimension) * (s.lower.square s.dimension)ᵀ := by
    rw [Step.excess, sub_add_cancel]
  set L := s.lower.square (K := ℚ) s.dimension
  set d := s.pivots.vector (K := ℚ) s.dimension
  set E := s.excess (K := ℚ)
  set u := Lᵀ *ᵥ v
  have factor_mulVec : (L * diagonal d * Lᵀ) *ᵥ v = L *ᵥ (diagonal d *ᵥ u) := by
    simp only [u, mulVec_mulVec, Matrix.mul_assoc]
  have factor_form : v ⬝ᵥ ((L * diagonal d * Lᵀ) *ᵥ v) = ∑ k, d k * u k ^ 2 := by
    rw [factor_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun k _ => by ring
  have symm := excess_symm_of_check accepted
  have dominant := excess_dominant_of_check accepted
  have excess_nonneg : 0 ≤ v ⬝ᵥ (E *ᵥ v) := by
    rw [quadratic_split E (fun i j => symm i j) v]
    exact add_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (dominant i)))
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => dominanceGap_nonneg E v i j)
  have terms_nonneg : ∀ k ∈ Finset.univ, 0 ≤ d k * u k ^ 2 :=
    fun k _ => mul_nonneg (pivots_nonneg_of_check accepted k) (sq_nonneg _)
  have sum_nonneg := Finset.sum_nonneg terms_nonneg
  have total : v ⬝ᵥ (E *ᵥ v) + ∑ k, d k * u k ^ 2 = 0 := by
    rw [← factor_form, ← dotProduct_add, ← add_mulVec, ← split, kernel, dotProduct_zero]
  have excess_zero : v ⬝ᵥ (E *ᵥ v) = 0 := by linarith
  have each := (Finset.sum_eq_zero_iff_of_nonneg terms_nonneg).mp (by linarith)
  have pivot_zero (k : Fin s.dimension) : d k * u k = 0 := by
    have hk := each k (Finset.mem_univ _)
    have : (d k * u k) ^ 2 = d k * (d k * u k ^ 2) := by ring
    rw [hk, mul_zero] at this
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have diagonal_zero : diagonal d *ᵥ u = 0 := funext fun k => by
    rw [mulVec_diagonal]
    exact pivot_zero k
  have excess_kernel : E *ᵥ v = 0 := by
    have h := congrArg (· *ᵥ v) split
    simp only [kernel, add_mulVec, factor_mulVec, diagonal_zero, mulVec_zero, add_zero] at h
    exact h.symm
  obtain ⟨positive, negative, slack⟩ :=
    dominant_quadratic_zero E (fun i j => symm i j) dominant v excess_zero
  exact ⟨excess_kernel, pivot_zero, positive, negative, slack⟩

/-- Let `check s` accept and let `W v = 0` for a rational vector `v` with no zero entry and
pairwise distinct absolute values. Then the decoded residual `E` is zero, so the decoded
`W = 2c D - a h hᵀ - G/a` equals `L diag(d) Lᵀ` exactly. -/
theorem excess_eq_zero_of_kernel {s : Step} (accepted : check s = .ok ())
    {v : Fin s.dimension → ℚ} (kernel : s.form (K := ℚ) *ᵥ v = 0) (support : ∀ i, v i ≠ 0)
    (distinct : ∀ i j, i ≠ j → |v i| ≠ |v j|) :
    s.excess (K := ℚ) = 0 ∧
      s.form (K := ℚ) = s.lower.square s.dimension * diagonal (s.pivots.vector s.dimension) *
        (s.lower.square s.dimension)ᵀ := by
  obtain ⟨-, -, positive, negative, slack⟩ := kernel_of_check accepted kernel
  have off (i j : Fin s.dimension) (ne : i ≠ j) : s.excess (K := ℚ) i j = 0 := by
    rcases lt_trichotomy (s.excess (K := ℚ) i j) 0 with neg | zero | pos
    · exact absurd (by rw [negative i j ne neg]) (distinct i j ne)
    · exact zero
    · exact absurd (by rw [positive i j ne pos, abs_neg]) (distinct i j ne)
  have zero : s.excess (K := ℚ) = 0 := by
    ext i j
    by_cases same : i = j
    · subst same
      rw [← slack i (support i), Matrix.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h
      · rfl
      · rw [off i j h, abs_zero]
    · exact off i j same
  refine ⟨zero, ?_⟩
  have h : s.excess (K := ℚ) = s.form - _ := rfl
  rw [zero] at h
  exact (sub_eq_zero.mp h.symm)

end Kernel

section Grid

/-- Let `check s` accept and let `i` be the first coordinate. Row `i` of the decoded `L` is the
unit row, so `(L diag(d) Lᵀ) i j = d i * L j i` for every `j`. -/
theorem factor_first_row {s : Step} (accepted : check s = .ok ()) (i j : Fin s.dimension)
    (first : i.val = 0) :
    (s.lower.square (K := ℚ) s.dimension * diagonal (s.pivots.vector s.dimension) *
      (s.lower.square s.dimension)ᵀ : Matrix (Fin s.dimension) (Fin s.dimension) ℚ) i j =
      s.pivots.vector s.dimension i * s.lower.square s.dimension j i := by
  have row (k : Fin s.dimension) : s.lower.square (K := ℚ) s.dimension i k =
      if i = k then 1 else 0 :=
    lower_square_of_check accepted i k (Fin.le_iff_val_le_val.mpr (by omega))
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, row]
  simp

/-- Let `check s` accept, let `i` be the first coordinate and let `W i i * p_d < 1` for the
decoded `W` and the pivot denominator `p_d` of `s`. Then the first row of `W` is diagonally
dominant: `∑ j ≠ i, |W i j| ≤ W i i`. The proof shows that the first pivot vanishes. -/
theorem row_dominant_of_check {s : Step} (accepted : check s = .ok ()) (i : Fin s.dimension)
    (first : i.val = 0) (below : s.form (K := ℚ) i i * ((s.pivots.denominator : ℕ) : ℚ) < 1) :
    ∑ j, (if i = j then 0 else |s.form (K := ℚ) i j|) ≤ s.form i i := by
  set L := s.lower.square (K := ℚ) s.dimension
  set d := s.pivots.vector (K := ℚ) s.dimension
  have row (k : Fin s.dimension) : L i k = if i = k then 1 else 0 :=
    lower_square_of_check accepted i k (Fin.le_iff_val_le_val.mpr (by omega))
  have factor (j : Fin s.dimension) : (L * diagonal d * Lᵀ) i j = d i * L j i :=
    factor_first_row accepted i j first
  have excess (j : Fin s.dimension) : s.excess (K := ℚ) i j = s.form i j - d i * L j i := by
    simp only [Step.excess, Matrix.sub_apply, factor, L, d]
  have diagonal_one : L i i = 1 := by rw [row i, if_pos rfl]
  have dominant := excess_dominant_of_check accepted i
  have pivot_le : d i ≤ s.form (K := ℚ) i i := by
    have nonneg : 0 ≤ ∑ j, (if i = j then 0 else |s.excess (K := ℚ) i j|) :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> simp
    have := excess i
    rw [diagonal_one, mul_one] at this
    linarith
  obtain ⟨-, -, -, pivots, -⟩ := checks_of_check accepted
  have numerator_nonneg := pivot_nonneg_of_check pivots i.2
  have denominator_pos : (0 : ℚ) < ((s.pivots.denominator : ℕ) : ℚ) := by positivity
  have numerator_lt : (s.pivots.at i : ℚ) < 1 := by
    have value : d i * ((s.pivots.denominator : ℕ) : ℚ) = s.pivots.at i := by
      simp only [d, Table.vector]
      field_simp
    have := mul_le_mul_of_nonneg_right pivot_le denominator_pos.le
    linarith
  have zero_numerator : s.pivots.at i = 0 := by
    have : s.pivots.at i < 1 := by exact_mod_cast numerator_lt
    omega
  have pivot_zero : d i = 0 := by
    simp [d, Table.vector, zero_numerator]
  have same (j : Fin s.dimension) : s.excess (K := ℚ) i j = s.form i j := by
    rw [excess, pivot_zero, zero_mul, sub_zero]
  simpa only [same] using dominant

/-- Under the hypotheses of `row_dominant_of_check`, every other entry of the first row of the
decoded `W` is at most `W i i` in absolute value. -/
theorem entry_le_of_check {s : Step} (accepted : check s = .ok ()) (i j : Fin s.dimension)
    (first : i.val = 0) (below : s.form (K := ℚ) i i * ((s.pivots.denominator : ℕ) : ℚ) < 1)
    (ne : i ≠ j) : |s.form (K := ℚ) i j| ≤ s.form i i := by
  have row := row_dominant_of_check accepted i first below
  have single : (if i = j then 0 else |s.form (K := ℚ) i j|) ≤
      ∑ k, (if i = k then 0 else |s.form (K := ℚ) i k|) :=
    Finset.single_le_sum (f := fun k => if i = k then 0 else |s.form (K := ℚ) i k|)
      (fun k _ => by split_ifs <;> simp) (Finset.mem_univ j)
  rw [if_neg ne] at single
  exact single.trans row

end Grid

end Max.LedgerStepReplay

/-- info: 'Max.LedgerStepReplay.pairCertificate_of_check_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.pairCertificate_of_check_of_le

/-- info: 'Max.LedgerStepReplay.formAt_posSemidef_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.formAt_posSemidef_of_le

/-- info: 'Max.LedgerStepReplay.kernel_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.kernel_of_check

/-- info: 'Max.LedgerStepReplay.excess_eq_zero_of_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.excess_eq_zero_of_kernel

/-- info: 'Max.LedgerStepReplay.row_dominant_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.row_dominant_of_check
