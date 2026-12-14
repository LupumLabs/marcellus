import Max.Arithmetic.LedgerStepModel
import Max.Arithmetic.LedgerStepReplayData
import Max.Remeshing.RemeshingProjectionLedgerForm
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Rat.Star
import Max.Whitney.WhitneyDiamondLedgerData

/-!
# Exact replay of one remesh step certificate

`check`, defined with its helpers in `Max.LedgerStepModel`, is a reference
model of the Rust checker `max::ledger_step::verify` over the same integer
encoding. A table is a row-major list of integer
numerators over one positive denominator. `check` runs the checks in the Rust
order: dimension, table lengths, symmetry of `G` and `D`, the unit pattern of
`L`, pivot signs, and then the rows of the residual `E = W - L diag(d) Lᵀ` with
`W = 2c D - a h hᵀ - G/a`, cleared of denominators. `word` stands for the
checked signed 512-bit words of the Rust replay: an intermediate of magnitude
at least `2 ^ 512` is a refusal.

The model is hand-written, and no theorem here is about the Rust code.
`Max.LedgerStepCapture.check_spec` relates the Charon and Aeneas extraction
`Max.LedgerStepSource` of the Rust kernel to the model when every denominator
and the weight numerator are nonzero, and `Max.LedgerStepCapture.verify_spec`
relates the extracted public `verify` to the model with no such condition.
Each model definition mirrors the Rust function of the same name in
`src/ledger_step/kernel.rs`; `productFrom`, `factorStep` and `dominantFrom`
state Rust loops and loop bodies.

`posSemidef_of_check` shows that acceptance makes the decoded `W` positive
semidefinite over every field with a linear order, a trivial star and a star
order, such as `ℚ` and `ℝ`: `E` is symmetric and diagonally dominant and
`L diag(d) Lᵀ` has nonnegative pivots. The unit pattern of `L` is not used.
`pairCertificate_of_check` feeds this to `pairCertificate_of_coordinates`.
`first_accepted`, `second_accepted` and `third_accepted` replay the three
nontrivial steps `first`, `second` and `third` of the diamond word, generated
into `Max.LedgerStepReplayData` with factors rounded to multiples of
`2 ^ (-24)`. `first_decodes`, `second_decodes` and `third_decodes` identify
their tables, weights and coefficients with those of
`WhitneyDiamondLedgerData`. `full_accepted` replays an eight-dimensional step.
-/

namespace Max.LedgerStepReplay

open Matrix RemeshingProjectionCycle RemeshingProjectionLedger RemeshingProjectionLedgerForm
open scoped InnerProductSpace

set_option autoImplicit false

section Decode

variable {K : Type*} [Field K]

/-- The rational table `t` as an `n × n` matrix. -/
def Table.square (t : Table) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => (t.at (i * n + j) : K) / ((t.denominator : ℕ) : K)

/-- The rational table `t` as a vector of length `n`. -/
def Table.vector (t : Table) (n : ℕ) : Fin n → K :=
  fun i => (t.at i : K) / ((t.denominator : ℕ) : K)

/-- `a`. -/
def Step.weight (s : Step) : K :=
  ((s.weightNumerator : ℕ) : K) / ((s.weightDenominator : ℕ) : K)

/-- `c`. -/
def Step.coefficient (s : Step) : K :=
  (s.coefficientNumerator : K) / ((s.coefficientDenominator : ℕ) : K)

/-- `W = 2c D - a h hᵀ - G/a` for the decoded tables. -/
def Step.form (s : Step) : Matrix (Fin s.dimension) (Fin s.dimension) K :=
  (2 * s.coefficient (K := K)) • s.residual.square s.dimension -
    s.weight (K := K) • vecMulVec (s.read.vector s.dimension) (s.read.vector s.dimension) -
    (s.weight (K := K))⁻¹ • s.gram.square s.dimension

/-- `E = W - L diag(d) Lᵀ` for the decoded tables. -/
def Step.excess (s : Step) : Matrix (Fin s.dimension) (Fin s.dimension) K :=
  s.form - s.lower.square s.dimension * diagonal (s.pivots.vector s.dimension) *
    (s.lower.square s.dimension)ᵀ

/-- `K l_d² p_d`, the positive multiplier that clears the denominators of `E`. -/
def Step.clearing (s : Step) : K :=
  ((s.coefficientDenominator : ℕ) : K) * ((s.residual.denominator : ℕ) : K) *
    ((s.weightDenominator : ℕ) : K) * ((s.read.denominator : ℕ) : K) *
    ((s.read.denominator : ℕ) : K) * ((s.weightNumerator : ℕ) : K) *
    ((s.gram.denominator : ℕ) : K) * ((s.lower.denominator : ℕ) : K) *
    ((s.lower.denominator : ℕ) : K) * ((s.pivots.denominator : ℕ) : K)


theorem sum_range_map {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n, ((List.range n).map f).sum = ∑ i : Fin n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_map f n,
      Fin.sum_univ_castSucc]
    simp

/-- The cleared numerators of `E = W - L diag(d) Lᵀ` are `K l_d² p_d` times its entries. -/
theorem excess_mul_clearing [CharZero K] {s : Step} {sc : Scales} (h : scales s = some sc)
    (i j : Fin s.dimension) :
    s.excess (K := K) i j * s.clearing = (residualInt s sc i j : K) := by
  obtain ⟨spread, read, gram, factor, clear⟩ := scales_eq h
  have sum : ∑ k, s.lower.square (K := K) s.dimension i k * s.pivots.vector s.dimension k *
      s.lower.square s.dimension j k =
      (∑ k : Fin s.dimension, (factorTerm s i j k : K)) /
        (((s.lower.denominator : ℕ) : K) * ((s.lower.denominator : ℕ) : K) *
          ((s.pivots.denominator : ℕ) : K)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Table.square, Table.vector, Matrix.of_apply, factorTerm, Int.cast_mul]
    field_simp
  have entries : s.excess (K := K) i j =
      2 * s.coefficient * s.residual.square s.dimension i j -
        s.weight * (s.read.vector s.dimension i * s.read.vector s.dimension j) -
        s.weight⁻¹ * s.gram.square s.dimension i j -
        ∑ k, s.lower.square s.dimension i k * s.pivots.vector s.dimension k *
          s.lower.square s.dimension j k := by
    simp only [Step.excess, Step.form, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [entries, sum, residualInt, spread, read, gram, factor, clear, sum_range_map]
  simp only [Step.clearing, Step.coefficient, Step.weight, Table.square, Table.vector,
    Matrix.of_apply]
  push_cast
  field_simp

end Decode

section Soundness

variable {K : Type*} [Field K] [LinearOrder K] [StarRing K] [TrivialStar K] [StarOrderedRing K]

omit [TrivialStar K] in
theorem clearing_pos (s : Step) : 0 < s.clearing (K := K) := by
  unfold Step.clearing
  positivity

/-- A symmetric matrix whose diagonal entries dominate the absolute values of the other entries
in their rows is positive semidefinite. -/
theorem posSemidef_of_dominant {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (symmetric : Aᵀ = A)
    (dominant : ∀ i, ∑ j, (if i = j then 0 else |A i j|) ≤ A i i) : A.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using symmetric
  let B : Fin n → Fin n → K := fun i j => if i = j then 0 else |A i j|
  have entry_symm (i j : Fin n) : A j i = A i j := by
    rw [← transpose_apply A i j, symmetric]
  have B_symm (i j : Fin n) : B j i = B i j := by
    simp only [B, eq_comm, entry_symm]
  have pointwise (i j : Fin n) :
      (if i = j then A i i * x i ^ 2 else 0) - B i j * x i ^ 2 / 2 - B i j * x j ^ 2 / 2 ≤
        x i * (A i j * x j) := by
    by_cases same : i = j
    · subst same
      simp only [B, if_true]
      ring_nf
      exact le_rfl
    · simp only [B, same, if_false]
      have lower : -(|A i j| * |x i * x j|) ≤ A i j * (x i * x j) := by
        rw [← abs_mul]
        exact neg_abs_le _
      have product : 2 * |x i * x j| ≤ x i ^ 2 + x j ^ 2 := by
        rw [abs_mul]
        nlinarith only [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      nlinarith only [lower, product, abs_nonneg (A i j)]
  have swap : ∑ i, ∑ j, B i j * x j ^ 2 / 2 = ∑ i, ∑ j, B i j * x i ^ 2 / 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [B_symm]
  calc
    (0 : K) ≤ ∑ i, x i ^ 2 * (A i i - ∑ j, B i j) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (dominant i))
    _ = ∑ i, ∑ j, ((if i = j then A i i * x i ^ 2 else 0) - B i j * x i ^ 2 / 2 -
          B i j * x j ^ 2 / 2) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, swap,
        mul_sub, Finset.mul_sum]
      have half : ∑ i, ∑ j, B i j * x i ^ 2 / 2 = (∑ i, ∑ j, x i ^ 2 * B i j) / 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
      have diagonal_terms : ∑ i, A i i * x i ^ 2 = ∑ i, x i ^ 2 * A i i :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [half, diagonal_terms]
      ring
    _ ≤ ∑ i, ∑ j, x i * (A i j * x j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pointwise i j
    _ = star x ⬝ᵥ (A *ᵥ x) := by
      simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]

/-- An accepting replay makes `W = 2c D - a h hᵀ - G/a` positive semidefinite for the decoded
tables: `E = W - L diag(d) Lᵀ` is symmetric and diagonally dominant, and `d ≥ 0`. -/
theorem posSemidef_of_check {s : Step} (accepted : check s = .ok ()) :
    ((2 * s.coefficient (K := K)) • s.residual.square (K := K) s.dimension -
      s.weight (K := K) • vecMulVec (s.read.vector (K := K) s.dimension)
        (s.read.vector s.dimension) -
      (s.weight (K := K))⁻¹ • s.gram.square (K := K) s.dimension).PosSemidef := by
  obtain ⟨gramSymm, residualSymm, pivots, sc, hsc, rows⟩ := facts_of_check accepted
  have nonneg : 0 ≤ s.pivots.vector (K := K) s.dimension := fun k =>
    div_nonneg (Int.cast_nonneg (pivot_nonneg_of_check pivots k.2)) (by positivity)
  have factor : (s.lower.square (K := K) s.dimension * diagonal (s.pivots.vector s.dimension) *
      (s.lower.square s.dimension)ᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (PosSemidef.diagonal nonneg).mul_mul_conjTranspose_same _
  have entry (i j : Fin s.dimension) :
      s.excess (K := K) i j = (residualInt s sc i j : K) / s.clearing := by
    rw [← excess_mul_clearing hsc i j, mul_div_cancel_right₀ _ (clearing_pos (K := K) s).ne']
  have symm (i j : Fin s.dimension) : residualInt s sc j i = residualInt s sc i j := by
    have hG := symmetric_of_check gramSymm i.2 j.2
    have hD := symmetric_of_check residualSymm i.2 j.2
    have terms : factorTerm s j i = factorTerm s i j := funext fun k => by
      unfold factorTerm
      ring
    rw [residualInt, residualInt, ← hG, ← hD, terms]
    ring
  have excess : (s.excess (K := K)).PosSemidef := by
    apply posSemidef_of_dominant
    · ext i j
      rw [transpose_apply, entry, entry, symm]
    · intro i
      obtain ⟨entries, hrow, hdom⟩ := rows_of_check rows i.2
      have values (j : Fin s.dimension) : entries.getD j 0 = residualInt s sc i j := by
        have value := mapM_getD hrow j (by simp)
        simp only [List.getElem_range] at value
        exact residualEntry_eq value
      have sum := dominant_sum hdom
      rw [sum_range_map] at sum
      simp only [values, Fin.val_inj] at sum
      have cast : ∑ j, (if i = j then 0 else |(residualInt s sc i j : K)|) ≤
          (residualInt s sc i i : K) := by
        exact_mod_cast sum
      calc
        ∑ j, (if i = j then 0 else |s.excess (K := K) i j|) =
            (∑ j, (if i = j then 0 else |(residualInt s sc i j : K)|)) / s.clearing := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [entry]
          split_ifs <;> simp [abs_div, abs_of_pos (clearing_pos (K := K) s)]
        _ ≤ (residualInt s sc i i : K) / s.clearing :=
          div_le_div_of_nonneg_right cast (clearing_pos (K := K) s).le
        _ = s.excess i i := (entry i i).symm
  have split : s.form (K := K) = s.excess + s.lower.square s.dimension *
      diagonal (s.pivots.vector s.dimension) * (s.lower.square s.dimension)ᵀ := by
    rw [Step.excess, sub_add_cancel]
  have psd := excess.add factor
  rw [← split] at psd
  exact psd

end Soundness

section Certificate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem weight_pos (s : Step) : (0 : ℝ) < s.weight := by
  unfold Step.weight
  positivity

/-- Let `check s` accept and let every field fixed by `source` and orthogonal to the common space
be a combination of `ψ`. If the decoded `G`, `D` and `h` of `s` are the Gram table of `ψ`, the
Gram table of its `target` residuals and their reads by `e`, the pair has the static certificate
with the coefficient of `s`. -/
theorem pairCertificate_of_check {source target common : Projection H} {e : H} {s : Step}
    (accepted : check s = .ok ()) (ψ : Fin s.dimension → H)
    (spans : ∀ y, source y = y → common y = 0 → ∃ u : Fin s.dimension → ℝ, ∑ i, u i • ψ i = y)
    (gram : ∀ i j, ⟪ψ i, ψ j⟫_ℝ = s.gram.square s.dimension i j)
    (residual : ∀ i j,
      ⟪ψ i - target (ψ i), ψ j - target (ψ j)⟫_ℝ = s.residual.square s.dimension i j)
    (read : ∀ i, ⟪e, ψ i - target (ψ i)⟫_ℝ = s.read.vector s.dimension i) :
    PairCertificate source target common e s.coefficient :=
  pairCertificate_of_coordinates ψ _ _ _ (weight_pos s) spans gram residual read
    (posSemidef_of_check accepted)

end Certificate

section Fixture

theorem first_accepted : check first = .ok () := by decide +kernel

theorem second_accepted : check second = .ok () := by decide +kernel

theorem third_accepted : check third = .ok () := by decide +kernel

/-- `firstLow`, generated with `first`, has the tables of the first step with the coefficient
`623/5000` and, by the generator's own exact check, the rounded unpivoted `LDLᵀ` factors of its
`W`, whose last exact pivot is negative. Lean checks only the verdict: the rounded last pivot,
index 2, is negative, so the checker refuses the step there. -/
theorem first_low_pivot : check firstLow = .error (.negativePivot 2) := by
  decide +kernel

/-- Raising the last pivot of the generated `first` by `1000 / 2 ^ 24` breaks dominance in row 2.
The row is a property of the current generated step. -/
theorem first_raised_pivot :
    check { first with
      pivots := ⟨first.pivots.numerators.set 2 (first.pivots.at 2 + 1000),
        first.pivots.denominator⟩ } = .error (.notDominant 2) := by
  decide +kernel

/-- The decoded `W` of each of the three steps is positive semidefinite over `ℚ`. -/
theorem diamond_posSemidef :
    (first.form (K := ℚ)).PosSemidef ∧ (second.form (K := ℚ)).PosSemidef ∧
      (third.form (K := ℚ)).PosSemidef :=
  ⟨posSemidef_of_check first_accepted, posSemidef_of_check second_accepted,
    posSemidef_of_check third_accepted⟩

/-- An eight-dimensional step with `W = L diag(d) Lᵀ + E` for integer `L` and `d` and the
tridiagonal dominant `E` with diagonal `3` and off-diagonal `-1`. With `a = 1` and `c = 1/2`,
`D = W + h hᵀ + G`. The literals are those of `tests/ledger_step.rs`. -/
def full : Step where
  dimension := 8
  gram := ⟨[-1, 0, 1, -1, 0, 1, -1, 0, 0, 1, -1, 0, 1, -1, 0, 1, 1, -1, 0, 1, -1, 0, 1, -1, -1,
    0, 1, -1, 0, 1, -1, 0, 0, 1, -1, 0, 1, -1, 0, 1, 1, -1, 0, 1, -1, 0, 1, -1, -1, 0, 1, -1, 0,
    1, -1, 0, 0, 1, -1, 0, 1, -1, 0, 1], 1⟩
  residual := ⟨[8, -2, 4, 2, 2, -6, 2, 4, -2, 16, -6, 0, 8, -2, -8, -2, 4, -6, 26, -2, 4, 8, -4,
    4, 2, 0, -2, 24, -14, 4, 14, -20, 2, 8, 4, -14, 38, -18, -14, 36, -6, -2, 8, 4, -18, 58, -10,
    -32, 2, -8, -4, 14, -14, -10, 44, -18, 4, -2, 4, -20, 36, -32, -18, 84], 2⟩
  read := ⟨[1, -1, 2, 0, 1, -2, 1, 3], 1⟩
  weightNumerator := 1
  weightDenominator := 1
  coefficientNumerator := 1
  coefficientDenominator := 2
  lower := ⟨[2, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, -2, 2, 2, 0, 0, 0, 0, 0, 4, -2, 2, 2,
    0, 0, 0, 0, 0, 4, -2, 2, 2, 0, 0, 0, -4, 0, 4, -2, 2, 2, 0, 0, 2, -4, 0, 4, -2, 2, 2, 0, -2, 2,
    -4, 0, 4, -2, 2, 2], 2⟩
  pivots := ⟨[3, 6, 9, 3, 6, 9, 3, 6], 3⟩

theorem full_accepted : check full = .ok () := by decide +kernel

/-- Lowering the last diagonal entry of `D` by `3` breaks dominance in the last row. -/
theorem full_last_row :
    check { full with residual := ⟨full.residual.numerators.set 63 78, 2⟩ } =
      .error (.notDominant 7) := by
  decide +kernel

end Fixture

section Diamond

/-- `s` is a step of dimension 3 whose decoded tables over `ℚ` are `G`, `D`, the row `h`, `a`
and `c`. -/
def Decodes (s : Step) (G D : Matrix (Fin 3) (Fin 3) ℚ) (h : Matrix (Fin 1) (Fin 3) ℚ)
    (a c : ℚ) : Prop :=
  s.dimension = 3 ∧ s.gram.square (K := ℚ) 3 = G ∧ s.residual.square (K := ℚ) 3 = D ∧
    s.read.vector (K := ℚ) 3 = (fun j => h 0 j) ∧ s.weight (K := ℚ) = a ∧
    s.coefficient (K := ℚ) = c

instance (s : Step) (G D : Matrix (Fin 3) (Fin 3) ℚ) (h : Matrix (Fin 1) (Fin 3) ℚ) (a c : ℚ) :
    Decidable (Decodes s G D h a c) := by
  unfold Decodes
  infer_instance

open WhitneyDiamondLedgerData

theorem first_decodes : Decodes first gram0 residual0 increments0 weight0 coefficient0 := by
  decide +kernel

theorem second_decodes : Decodes second gram1 residual1 increments1 weight1 coefficient1 := by
  decide +kernel

theorem third_decodes : Decodes third gram2 residual2 increments2 weight2 coefficient2 := by
  decide +kernel

end Diamond

end Max.LedgerStepReplay

/-- info: 'Max.LedgerStepReplay.posSemidef_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.posSemidef_of_check

/-- info: 'Max.LedgerStepReplay.pairCertificate_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.pairCertificate_of_check

/-- info: 'Max.LedgerStepReplay.first_accepted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.first_accepted

/-- info: 'Max.LedgerStepReplay.second_accepted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.second_accepted

/-- info: 'Max.LedgerStepReplay.third_accepted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.third_accepted
