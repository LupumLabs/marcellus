import Max.Whitney.PositiveExteriorPathRecord

/-! Exact prefix size and common-scale arithmetic budgets for the positive path. -/

namespace Max.PositiveExteriorPath

set_option autoImplicit false

open PrefixRecord

theorem port_count : Fintype.card Port = 3 := by decide +kernel

theorem directory_size (k : ℕ) : Fintype.card (Coord k) = 3 * k := by
  rw [Fintype.card_prod, Fintype.card_fin, port_count, Nat.mul_comm]

variable {h n : ℕ}

/-- Retained rows and covered state IDs are both original coordinate directories. -/
theorem prefix_directory_sizes (proper : h < n) :
    ((Finset.univ : Finset (Coord h)).map (includePrefix (n := n) (Nat.le_of_lt proper))).card = 3 * h ∧
      ((Finset.univ : Finset (Coord (h + 1))).map (includePrefix (n := n) proper)).card =
        3 * (h + 1) := by
  simp [port_count, Nat.mul_comm]

/-- The report lists all one-hop blocks, including the preceding block where present.
Only the current and next blocks are ever read by a numerical coefficient. -/
def fullStencilSlots (h : ℕ) : ℕ :=
  ∑ j ∈ Finset.range h, (Fintype.card Port)^2 * (if j = 0 then 2 else 3)

theorem full_stencil_slots (h : ℕ) (positive : 0 < h) :
    fullStencilSlots h = 27 * h - 9 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  clear positive
  induction k with
  | zero => simp [fullStencilSlots, port_count]
  | succ k ih =>
    have step : fullStencilSlots (k.succ.succ) = fullStencilSlots k.succ + 27 := by
      unfold fullStencilSlots
      rw [Finset.sum_range_succ]
      norm_num [port_count]
    rw [step, ih]
    omega

/-- The sole numerical access outside the prefix is the selected active halo column. -/
theorem halo_stencil_zero (R : PrefixRecord h) (i : Coord h) (j : Coord (h + 1))
    (outside : j.1.val = h)
    (other : j ≠ (i.1.succ, R.physical i.1.succ .a)) :
    R.localDefect (Pi.single j 1) i = 0 := by
  have inside (p : Port) : (i.1.castSucc, p) ≠ j := by
    intro equal
    have position := congrArg (fun k : Coord (h + 1) => k.1.val) equal
    change i.1.val = j.1.val at position
    have bound := i.1.isLt
    omega
  rcases i with ⟨i, p⟩
  cases choice : R.physical i.castSucc p <;>
    simp [localDefect, choice, inside, other.symm]

variable [NeZero n]

/-- The last retained active row actually reads its halo column on every admitted path. -/
theorem active_halo_entry {k : ℕ} (R : PrefixRecord (k + 1)) (F : Path n)
    (proper : k + 1 < n) (agree : R.Fits F proper) :
    let i := Fin.last k
    let row := (i, R.physical i.castSucc .a)
    let column := (i.succ, R.physical i.succ .a)
    R.localDefect (Pi.single column 1) row = -R.edge i ∧ R.edge i ≠ 0 := by
  intro i row column
  have same : R.physical i.castSucc (R.physical i.castSucc .a) = .a := by
    cases h : R.swapped i.castSucc <;> simp [physical, h, exchange]
  have apart : (i.castSucc, R.physical i.castSucc .a) ≠ column := by
    intro eq
    have pos := congrArg (fun j : Coord (k + 1 + 1) => j.1.val) eq
    change i.val = i.val + 1 at pos
    omega
  constructor
  · simp [row, localDefect, same, apart, column, smul_eq_mul]
  · rw [agree.edges]
    exact coeff_ne F (by have bound := i.isLt; omega)

/-- Each physical prefix coefficient is nonzero and uses an original vertex in the prefix. -/
theorem weights_nonzero (F : Path n) (proper : h < n) (i : Fin h) :
    (1 / 2 : ℝ) * alpha F i.val ≠ 0 :=
  mul_ne_zero (by norm_num) (alpha_ne_zero F (i.isLt.trans proper))

/-- For signed half-edge weights the exact word denominator for the whole dot is 2^h. -/
theorem half_weights (F : Path n) (half : ∀ j : Fin (n - 1), |F.edge j| = 1 / 2)
    (proper : h < n) (i : Fin h) :
    |(1 / 2 : ℝ) * alpha F i.val| = (1 / 2 : ℝ) ^ (i.val + 1) := by
  have powers (j : ℕ) (hi : j ≤ i.val) : |alpha F j| = (1 / 2 : ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have existsEdge : j < n - 1 := by omega
      rw [alpha_succ, abs_mul, ih (by omega), coeff, dif_pos existsEdge, half, pow_succ]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2), powers i.val le_rfl, pow_succ, mul_comm]

theorem dyadic_weight_word {j : ℕ} (hj : j < h) :
    (2 : ℚ) ^ (h - (j + 1)) / (2 : ℚ)^h = (1 / 2 : ℚ) ^ (j + 1) := by
  have split : h = h - (j + 1) + (j + 1) := by omega
  rw [show (2 : ℚ)^h = (2 : ℚ) ^ (h - (j + 1)) * (2 : ℚ) ^ (j + 1) from
    (congrArg ((2 : ℚ) ^ ·) split).trans (pow_add _ _ _), div_pow, one_pow]
  field_simp

/-- A seeded dot uses one product per term and one addition per later term. -/
def evaluationWork (h : ℕ) : ℕ × ℕ := (h, h - 1)

theorem radius_nine_profile :
    (1 / 2 : ℚ)^10 ≤ 1 / 1000 ∧
      (1 / 1000 : ℚ)^2 < (1 / 4 : ℚ)^9 / 3 * (1 - (1 / 4 : ℚ)^2) ∧
      (1 / 4 : ℚ)^10 / 3 * (1 - (1 / 4 : ℚ)^4) = 85 / 268435456 ∧
      Fintype.card (Coord 10) = 30 ∧ Fintype.card (Coord 11) = 33 ∧
      fullStencilSlots 10 = 261 ∧ evaluationWork 10 = (10, 9) ∧ Nat.size (2^10) = 11 := by
  rw [directory_size, directory_size, full_stencil_slots 10 (by decide)]
  decide +kernel

/-- On common scales the ten signed half weights have total absolute numerator 1023.
This bounds every accumulator prefix for signed 32-bit residual words. -/
theorem ten_word_prefix (words : Fin 10 → ℤ) (neg : Fin 10 → Bool) (k : ℕ)
    (fits : ∀ i, -(2 : ℤ)^31 ≤ words i ∧ words i < (2 : ℤ)^31) :
    |∑ i : Fin 10, if i.val < k
      then (if neg i then -1 else 1) * (2 : ℤ)^(9 - i.val) * words i else 0| <
        (2 : ℤ)^41 := by
  have per (i : Fin 10) : |words i| ≤ (2 : ℤ)^31 := abs_le.mpr ⟨(fits i).1, (fits i).2.le⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  have each (i : Fin 10) :
      |if i.val < k then (if neg i then -1 else 1) * (2 : ℤ)^(9 - i.val) * words i else 0| ≤
        (2 : ℤ)^(9 - i.val) * (2 : ℤ)^31 := by
    by_cases kept : i.val < k
    · have sign : |(if neg i then -1 else 1 : ℤ)| = 1 := by cases neg i <;> norm_num
      simp only [if_pos kept, abs_mul, sign, one_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℤ)^(9 - i.val))]
      exact mul_le_mul_of_nonneg_left (per i) (by positivity)
    · rw [if_neg kept, abs_zero]
      positivity
  refine (Finset.sum_le_sum fun i _ => each i).trans_lt ?_
  decide +kernel

end Max.PositiveExteriorPath
