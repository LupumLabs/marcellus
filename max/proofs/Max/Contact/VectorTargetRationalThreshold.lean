import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-! A rational threshold can have a unique irrational common factor, even in a finite
passive model with a well-conditioned original residual metric. -/

namespace Max.VectorTargetRationalThreshold

open Matrix

set_option autoImplicit false

private def shape (K : Type*) [Field K] (i : Fin 5) : (Fin 2 → K) × (Fin 3 → K) :=
  match i.val with
  | 0 => (![1, 0], ![0, 1, 0])
  | 1 => (![0, 1], ![1, 0, 0])
  | 2 => (![1, 0], ![-1, 0, 1])
  | 3 => (![0, 1], ![0, 3 / 4, 1])
  | _ => (![3 / 5, 4 / 5], ![0, 0, 1])

/-- The compatible residual reader in each of the seven completions. -/
def observations (K : Type*) [Field K] (i : Fin 7) : Matrix (Fin 3) (Fin 2) K :=
  if h : i.val < 5 then Matrix.of fun j => ![0, -(shape K ⟨i.val, h⟩).2 j / 4]
  else if i.val = 5 then !![1 / 4, 0; 0, 1 / 2; 0, 0] else !![0, 1 / 4; 1 / 4, 0; 0, 0]

/-- The target readout on unit compatible residual coordinates. -/
def targets (K : Type*) [Field K] (i : Fin 7) : Matrix (Fin 2) (Fin 2) K :=
  if h : i.val < 5 then Matrix.of fun j => ![(shape K ⟨i.val, h⟩).1 j, 0]
  else if i.val = 5 then !![1, -1 / 2; -1 / 2, 1] else !![1 / 2, 0; 0, 3 / 4]

noncomputable section

/-- Squared Euclidean norm in vector coordinates. -/
def energy {n : Type*} [Fintype n] (v : n → ℝ) : ℝ := v ⬝ᵥ v

/-- The squared gain test against the compatible residual's unit metric. -/
def Fits {m n : Type*} [Fintype m] [Fintype n] (E : Matrix m n ℝ) (g : ℝ) : Prop :=
  ∀ x, energy (E *ᵥ x) ≤ g * energy x

def error (W : Matrix (Fin 2) (Fin 3) ℝ) (i : Fin 7) : Matrix (Fin 2) (Fin 2) ℝ :=
  targets ℝ i - W * observations ℝ i

/-- One factor is fixed before quantifying over all seven completions. -/
def ReducedFit (W : Matrix (Fin 2) (Fin 3) ℝ) (g : ℝ) : Prop :=
  ∀ i, Fits (error W i) g

def factor (x : ℝ) : Matrix (Fin 2) (Fin 3) ℝ := !![x, 0, x; 0, x, -3 * x / 4]

private theorem dot_two (x y : Fin 2 → ℝ) : x ⬝ᵥ y = x 0 * y 0 + x 1 * y 1 := by
  simp [dotProduct, Fin.sum_univ_two]

private theorem energy_pair (a b : ℝ) : energy ![a, b] = a ^ 2 + b ^ 2 := by
  simp only [energy, dot_two, cons_val_zero, cons_val_one]
  ring

private theorem energy_nonneg {n : Type*} [Fintype n] (v : n → ℝ) : 0 ≤ energy v := by
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private theorem vec_two (x : Fin 2 → ℝ) : ![x 0, x 1] = x := by
  funext i
  fin_cases i <;> rfl

private theorem mulVec_two {m : Type*} (A : Matrix m (Fin 2) ℝ) (x : Fin 2 → ℝ) (i : m) :
    (A *ᵥ x) i = A i 0 * x 0 + A i 1 * x 1 := by
  rw [Matrix.mulVec, dot_two]

private theorem mulVec_three {m : Type*} (A : Matrix m (Fin 3) ℝ) (x : Fin 3 → ℝ) (i : m) :
    (A *ᵥ x) i = A i 0 * x 0 + A i 1 * x 1 + A i 2 * x 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]

private def columns (u v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i => ![u i, v i]

private theorem columns_energy (u v : Fin 2 → ℝ) (s t : ℝ) :
    energy (columns u v *ᵥ ![s, t]) =
      s ^ 2 * energy u + 2 * s * t * (u ⬝ᵥ v) + t ^ 2 * energy v := by
  simp only [energy, dot_two, mulVec_two, columns, of_apply, cons_val_zero, cons_val_one]
  ring

private theorem columns_fits {u v : Fin 2 → ℝ} (hu : energy u = 1) :
    Fits (columns u v) 1 ↔ u ⬝ᵥ v = 0 ∧ energy v ≤ 1 := by
  constructor
  · intro fit
    have bound := fit ![0, 1]
    rw [columns_energy, hu, energy_pair] at bound
    norm_num at bound
    refine ⟨?_, bound⟩
    by_contra h
    let s := (2 - energy v) / (2 * (u ⬝ᵥ v))
    have cancel : s * (2 * (u ⬝ᵥ v)) = 2 - energy v :=
      div_mul_cancel₀ _ (mul_ne_zero (by norm_num) h)
    have aligned : 2 * s * (u ⬝ᵥ v) = 2 - energy v := by
      rw [← cancel]
      ring
    have test := fit ![s, 1]
    rw [columns_energy, hu, energy_pair] at test
    simp only [one_pow, mul_one, one_mul, aligned] at test
    linarith only [test]
  · rintro ⟨orthogonal, bound⟩ z
    have tail := mul_nonneg (sq_nonneg (z 1)) (sub_nonneg.mpr bound)
    have henergy : energy z = z 0 ^ 2 + z 1 ^ 2 := by
      simpa only [vec_two] using energy_pair (z 0) (z 1)
    conv_lhs => rw [← vec_two z, columns_energy, hu, orthogonal]
    rw [henergy]
    nlinarith only [tail]

private def secondColumn (W : Matrix (Fin 2) (Fin 3) ℝ) (i : Fin 5) : Fin 2 → ℝ :=
  fun j => (W *ᵥ (shape ℝ i).2) j / 4

private theorem shape_error (W : Matrix (Fin 2) (Fin 3) ℝ) (i : Fin 5) :
    error W (Fin.castAdd 2 i) = columns (shape ℝ i).1 (secondColumn W i) := by
  ext r c
  fin_cases c
  all_goals
    simp [error, observations, targets, columns, secondColumn, Matrix.mul_apply,
      Fin.sum_univ_three, mulVec_three]
    try ring

private theorem shape_unit (i : Fin 5) : energy (shape ℝ i).1 = 1 := by
  fin_cases i <;> norm_num [energy, dot_two, shape]

private theorem forced_shape {W : Matrix (Fin 2) (Fin 3) ℝ} (fit : ReducedFit W 1) :
    W = factor (W 0 0) := by
  have orthogonal (i : Fin 5) : (shape ℝ i).1 ⬝ᵥ secondColumn W i = 0 := by
    have h := fit (Fin.castAdd 2 i)
    rw [shape_error] at h
    exact ((columns_fits (shape_unit i)).mp h).1
  have h0 := orthogonal 0
  have h1 := orthogonal 1
  have h2 := orthogonal 2
  have h3 := orthogonal 3
  have h4 := orthogonal 4
  simp only [dot_two, secondColumn, mulVec_three] at h0 h1 h2 h3 h4
  norm_num [shape, Fin.val_ofNat, cons_val_two] at h0 h1 h2 h3 h4
  ext r c
  fin_cases r <;> fin_cases c
  · rfl
  · exact h0
  · change W 0 2 = W 0 0
    linarith only [h2]
  · exact h1
  · change W 1 1 = W 0 0
    linarith only [h2, h3, h4]
  · change W 1 2 = -3 * W 0 0 / 4
    linarith only [h2, h4]

private def firstTest (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![x, 2; 2, 2 * x]

private def secondTest (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![2, x; x, 1]

private theorem first_test_error (x : ℝ) :
    error (factor x) 5 = 1 - (1 / 4 : ℝ) • firstTest x := by
  have Q : observations ℝ 5 = !![1 / 4, 0; 0, 1 / 2; 0, 0] := rfl
  have F : targets ℝ 5 = !![1, -1 / 2; -1 / 2, 1] := rfl
  rw [error, Q, F]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [factor, firstTest, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three, of_apply] <;>
    norm_num [cons_val_two] <;> ring

private theorem second_test_error (x : ℝ) :
    error (factor x) 6 = 1 - (1 / 4 : ℝ) • secondTest x := by
  have Q : observations ℝ 6 = !![0, 1 / 4; 1 / 4, 0; 0, 0] := rfl
  have F : targets ℝ 6 = !![1 / 2, 0; 0, 3 / 4] := rfl
  rw [error, Q, F]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [factor, secondTest, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three, of_apply] <;>
    norm_num [cons_val_two] <;> ring

private theorem shifted_slack (H : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℝ) :
    energy z - energy ((1 - (1 / 4 : ℝ) • H) *ᵥ z) =
      (z ⬝ᵥ (H *ᵥ z)) / 2 - energy (H *ᵥ z) / 16 := by
  rw [sub_mulVec, one_mulVec, smul_mulVec]
  simp only [energy, dot_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem nonneg_of_shifted_fits {H : Matrix (Fin 2) (Fin 2) ℝ}
    (fit : Fits (1 - (1 / 4 : ℝ) • H) 1) (z : Fin 2 → ℝ) :
    0 ≤ z ⬝ᵥ (H *ᵥ z) := by
  have bound := fit z
  have slack := shifted_slack H z
  nlinarith only [bound, slack, energy_nonneg (H *ᵥ z)]

private theorem forced_sqrt_two {x : ℝ} (fit : ReducedFit (factor x) 1) : x = Real.sqrt 2 := by
  have h1 := fit 5
  have h2 := fit 6
  rw [first_test_error] at h1
  rw [second_test_error] at h2
  have test1 (a b : ℝ) : 0 ≤ x * a ^ 2 + 4 * a * b + 2 * x * b ^ 2 := by
    have h := nonneg_of_shifted_fits h1 ![a, b]
    simp only [dot_two, mulVec_two, firstTest, of_apply, cons_val_zero, cons_val_one] at h
    nlinarith only [h]
  have test2 (a b : ℝ) : 0 ≤ 2 * a ^ 2 + 2 * x * a * b + b ^ 2 := by
    have h := nonneg_of_shifted_fits h2 ![a, b]
    simp only [dot_two, mulVec_two, secondTest, of_apply, cons_val_zero, cons_val_one] at h
    nlinarith only [h]
  have nonneg : 0 ≤ x := by simpa using test1 1 0
  have positive : 0 < x := by
    by_contra! h
    have hz := le_antisymm h nonneg
    have hbad := test1 1 (-1)
    rw [hz] at hbad
    norm_num at hbad
  have lower : 0 ≤ 2 * x * (x ^ 2 - 2) := by nlinarith only [test1 (-2) x]
  have upper : x ^ 2 ≤ 2 := by nlinarith only [test2 (-x) 2]
  have square : x ^ 2 = 2 :=
    le_antisymm upper (sub_nonneg.mp (nonneg_of_mul_nonneg_right lower (by positivity)))
  exact (sq_eq_sq₀ nonneg (Real.sqrt_nonneg 2)).mp (square.trans (Real.sq_sqrt (by norm_num)).symm)

private theorem sqrt_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem shape_attained (i : Fin 5) :
    Fits (error (factor (Real.sqrt 2)) (Fin.castAdd 2 i)) 1 := by
  rw [shape_error, columns_fits (shape_unit i)]
  fin_cases i <;> constructor <;>
    simp only [energy, dot_two, secondColumn, mulVec_three, factor, of_apply] <;>
    norm_num [shape, cons_val_two]
  all_goals nlinarith only [sqrt_sq]

private theorem first_attained : Fits (error (factor (Real.sqrt 2)) 5) 1 := by
  rw [first_test_error]
  intro z
  have sqrt_ge_one : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hcoeff : 0 ≤ (8 * Real.sqrt 2 - 6) / 16 := by linarith only [sqrt_ge_one]
  have slack := shifted_slack (firstTest (Real.sqrt 2)) z
  have formula :
      (z ⬝ᵥ (firstTest (Real.sqrt 2) *ᵥ z)) / 2 -
          energy (firstTest (Real.sqrt 2) *ᵥ z) / 16 =
        ((8 * Real.sqrt 2 - 6) / 16) * (z 0 + Real.sqrt 2 * z 1) ^ 2 := by
    simp only [energy, dot_two, mulVec_two, firstTest, of_apply, cons_val_zero, cons_val_one]
    linear_combination (-(z 0) ^ 2 / 16 - z 0 * z 1 +
      (1 / 8 - Real.sqrt 2 / 2) * (z 1) ^ 2) * sqrt_sq
  rw [formula] at slack
  nlinarith only [slack, mul_nonneg hcoeff (sq_nonneg (z 0 + Real.sqrt 2 * z 1))]

private theorem second_attained : Fits (error (factor (Real.sqrt 2)) 6) 1 := by
  rw [second_test_error]
  intro z
  have slack := shifted_slack (secondTest (Real.sqrt 2)) z
  have formula :
      (z ⬝ᵥ (secondTest (Real.sqrt 2) *ᵥ z)) / 2 -
          energy (secondTest (Real.sqrt 2) *ᵥ z) / 16 =
        (5 / 16) * (Real.sqrt 2 * z 0 + z 1) ^ 2 := by
    simp only [energy, dot_two, mulVec_two, secondTest, of_apply, cons_val_zero, cons_val_one]
    linear_combination (-(6 * (z 0) ^ 2 + (z 1) ^ 2) / 16) * sqrt_sq
  rw [formula] at slack
  nlinarith only [slack, sq_nonneg (Real.sqrt 2 * z 0 + z 1)]

/-- The factor with parameter `√2` attains squared gain one in all seven cases. -/
theorem attained : ReducedFit (factor (Real.sqrt 2)) 1 := by
  intro i
  fin_cases i
  · exact shape_attained 0
  · exact shape_attained 1
  · exact shape_attained 2
  · exact shape_attained 3
  · exact shape_attained 4
  · exact first_attained
  · exact second_attained

/-- The boundary gain is attained by exactly one common factor. -/
theorem reduced_boundary (W : Matrix (Fin 2) (Fin 3) ℝ) :
    ReducedFit W 1 ↔ W = factor (Real.sqrt 2) := by
  constructor
  · intro fit
    have hW := forced_shape fit
    have shapeFit : ReducedFit (factor (W 0 0)) 1 := hW ▸ fit
    rw [hW, forced_sqrt_two shapeFit]
  · rintro rfl
    exact attained

/-- A compatible unit residual with zero observation forces squared gain at least one. -/
theorem reduced_lower_bound {W : Matrix (Fin 2) (Fin 3) ℝ} {g : ℝ}
    (fit : ReducedFit W g) : 1 ≤ g := by
  have h := fit (Fin.castAdd 2 0)
  rw [shape_error] at h
  have test := h ![1, 0]
  rw [columns_energy, shape_unit, energy_pair] at test
  norm_num at test
  exact test

/-- No matrix of rational factor coefficients verifies the attained rational threshold. -/
theorem no_rational_factor (W : Matrix (Fin 2) (Fin 3) ℚ) :
    ¬ ReducedFit (W.map (Rat.castHom ℝ)) 1 := by
  intro fit
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 3) ℝ => A 0 0) ((reduced_boundary _).mp fit)
  exact irrational_sqrt_two ⟨W 0 0, h⟩

/-- The energy of an original-coordinate residual in a declared matrix metric. -/
def quadratic {n : Type*} [Fintype n] (B : Matrix n n ℝ) (v : n → ℝ) : ℝ :=
  v ⬝ᵥ (B *ᵥ v)

private theorem quadratic_pullback {n k : Type*} [Fintype n] [Fintype k]
    (B : Matrix n n ℝ) (J : Matrix n k ℝ) (z : k → ℝ) :
    quadratic B (J *ᵥ z) = quadratic (Jᵀ * B * J) z := by
  unfold quadratic
  rw [← mulVec_mulVec, dotProduct_mulVec z, ← vecMul_vecMul, vecMul_transpose,
    ← dotProduct_mulVec]

private theorem quadratic_one {n : Type*} [Fintype n] [DecidableEq n] (x : n → ℝ) :
    quadratic (1 : Matrix n n ℝ) x = energy x := by
  rw [quadratic, one_mulVec, energy]

private theorem quadratic_sub {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (x : n → ℝ) :
    quadratic (A - B) x = quadratic A x - quadratic B x := by
  simp only [quadratic, sub_mulVec, dotProduct_sub]

private theorem quadratic_smul {n : Type*} [Fintype n] (c : ℝ) (A : Matrix n n ℝ) (x : n → ℝ) :
    quadratic (c • A) x = c * quadratic A x := by
  simp only [quadratic, smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem energy_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix m n ℝ) (x : n → ℝ) : energy (A *ᵥ x) = quadratic (Aᵀ * A) x := by
  unfold energy quadratic
  rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]

/-- The state-space inequality measures the full physical defect in the original residual metric. -/
def OriginalFit {n p o : Type*} [Fintype n] [Fintype p] [Fintype o]
    (B D : Matrix n n ℝ) (T : Matrix p n ℝ) (P : Matrix o n ℝ) (W : Matrix p o ℝ) (g : ℝ) : Prop :=
  ∀ x, energy ((T - W * (P * D)) *ᵥ x) ≤ g * quadratic B (D *ᵥ x)

/-- The projector recipe transfers the gain in both directions. The left inverse supplies a state
for every compatible coordinate vector and the pullback retains the full residual metric. -/
theorem projector_fit_iff {n k p o : Type*} [Fintype n] [Fintype k] [Fintype p] [Fintype o]
    [DecidableEq k] (J : Matrix n k ℝ) (R : Matrix k n ℝ) (B : Matrix n n ℝ)
    (F : Matrix p k ℝ) (P : Matrix o n ℝ) (Q : Matrix o k ℝ) (W : Matrix p o ℝ) (g : ℝ)
    (leftInverse : R * J = 1) (pullback : Jᵀ * B * J = 1) (reader : P * J = Q) :
    OriginalFit B (J * R) (F * R) P W g ↔ Fits (F - W * Q) g := by
  have remainder : F * R - W * (P * (J * R)) = (F - W * Q) * R := by
    rw [← Matrix.mul_assoc P, reader, ← Matrix.mul_assoc W, Matrix.sub_mul]
  have atState (x : n → ℝ) :
      energy ((F * R - W * (P * (J * R))) *ᵥ x) ≤ g * quadratic B ((J * R) *ᵥ x) ↔
        energy ((F - W * Q) *ᵥ (R *ᵥ x)) ≤ g * energy (R *ᵥ x) := by
    rw [remainder, ← mulVec_mulVec, ← mulVec_mulVec, quadratic_pullback, pullback]
    simp only [quadratic, one_mulVec, energy]
  constructor
  · intro h z
    have atImage : R *ᵥ (J *ᵥ z) = z := by rw [mulVec_mulVec, leftInverse, one_mulVec]
    simpa only [atImage] using (atState (J *ᵥ z)).mp (h (J *ᵥ z))
  · intro h x
    exact (atState x).mpr (h (R *ᵥ x))

end

/-- The original rows are ordered as three observed coordinates followed by two lift coordinates. -/
abbrev Original := Fin 3 ⊕ Fin 2

def embedding (i : Fin 7) : Matrix Original (Fin 2) ℚ :=
  Matrix.of (Sum.elim (observations ℚ i) ((2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)))

def originalReader : Matrix (Fin 3) Original ℚ :=
  Matrix.of fun r c => c.elim (fun j => (1 : Matrix (Fin 3) (Fin 3) ℚ) r j) (fun _ => 0)

def gram (i : Fin 7) : Matrix (Fin 2) (Fin 2) ℚ := (embedding i)ᵀ * embedding i

def gramInverse (i : Fin 7) : Matrix (Fin 2) (Fin 2) ℚ :=
  let K := gram i
  (K 0 0 * K 1 1 - K 0 1 * K 1 0)⁻¹ • !![K 1 1, -K 0 1; -K 1 0, K 0 0]

def coordinateReader (i : Fin 7) : Matrix (Fin 2) Original ℚ := gramInverse i * (embedding i)ᵀ

def defect (i : Fin 7) : Matrix Original Original ℚ := embedding i * coordinateReader i

def feedback (i : Fin 7) : Matrix Original Original ℚ := 1 - defect i

def targetReadout (i : Fin 7) : Matrix (Fin 2) Original ℚ := targets ℚ i * coordinateReader i

def residualMetric (i : Fin 7) : Matrix Original Original ℚ :=
  fromBlocks 1 0 0 ((1 / 4 : ℚ) • (1 - (observations ℚ i)ᵀ * observations ℚ i))

theorem gram_inverse (i : Fin 7) : gramInverse i * gram i = 1 := by
  ext r c
  fin_cases i <;> fin_cases r <;> fin_cases c <;> decide +kernel

theorem coordinate_embedding (i : Fin 7) : coordinateReader i * embedding i = 1 := by
  rw [coordinateReader, Matrix.mul_assoc, ← gram, gram_inverse]

theorem reader_embedding (i : Fin 7) : originalReader * embedding i = observations ℚ i := by
  ext r c
  fin_cases i <;> fin_cases r <;> fin_cases c <;> decide +kernel

theorem metric_embedding (i : Fin 7) : (embedding i)ᵀ * residualMetric i * embedding i = 1 := by
  ext r c
  fin_cases i <;> fin_cases r <;> fin_cases c <;> decide +kernel

private theorem gram_inverse_symmetric (i : Fin 7) : (gramInverse i)ᵀ = gramInverse i := by
  ext r c
  fin_cases i <;> fin_cases r <;> fin_cases c <;> decide +kernel

/-- The defect is the Euclidean orthogonal projector onto the compatible residual space. -/
theorem defect_symmetric (i : Fin 7) : (defect i)ᵀ = defect i := by
  simp only [defect, coordinateReader, transpose_mul, transpose_transpose, gram_inverse_symmetric,
    Matrix.mul_assoc]

theorem defect_idempotent (i : Fin 7) : defect i * defect i = defect i := by
  unfold defect
  rw [← Matrix.mul_assoc _ (embedding i) (coordinateReader i), Matrix.mul_assoc (embedding i),
    coordinate_embedding, Matrix.mul_one]

theorem defect_rank (i : Fin 7) : (defect i).rank = 2 := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width (embedding i))
  · have identity : coordinateReader i * defect i * embedding i = 1 := by
      rw [defect, ← Matrix.mul_assoc (coordinateReader i), coordinate_embedding, Matrix.one_mul,
        coordinate_embedding]
    calc
      2 = (coordinateReader i * defect i * embedding i).rank := by simp [identity]
      _ ≤ (coordinateReader i * defect i).rank := rank_mul_le_left _ _
      _ ≤ (defect i).rank := rank_mul_le_right _ _

private theorem passivity_slack (i : Fin 7) :
    1 - (feedback i)ᵀ * feedback i - (targetReadout i)ᵀ * targetReadout i =
      (coordinateReader i)ᵀ * (gram i - (targets ℚ i)ᵀ * targets ℚ i) * coordinateReader i := by
  have returnSlack : 1 - (feedback i)ᵀ * feedback i = defect i := by
    simp [feedback, transpose_sub, defect_symmetric, Matrix.sub_mul, Matrix.mul_sub, defect_idempotent]
  have defectGram : (coordinateReader i)ᵀ * gram i * coordinateReader i = defect i := by
    calc
      _ = (defect i)ᵀ * defect i := by simp only [gram, defect, transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [defect_symmetric, defect_idempotent]
  rw [returnSlack, Matrix.mul_sub, Matrix.sub_mul, defectGram]
  simp only [targetReadout, transpose_mul, Matrix.mul_assoc]

/-- A positive first pivot and a nonnegative determinant suffice for these exact two-column tests. -/
private abbrev HasPivots (M : Matrix (Fin 2) (Fin 2) ℚ) : Prop :=
  M 0 1 = M 1 0 ∧ 0 < M 0 0 ∧ 0 ≤ M 0 0 * M 1 1 - (M 0 1) ^ 2

private theorem passivity_pivots (i : Fin 7) :
    HasPivots (gram i - (targets ℚ i)ᵀ * targets ℚ i) := by
  fin_cases i <;> decide +kernel

private theorem observation_pivots (i : Fin 7) :
    HasPivots ((1 / 4 : ℚ) • 1 - (observations ℚ i)ᵀ * observations ℚ i) := by
  fin_cases i <;> decide +kernel

/-- The rational factor used at norm tolerance `1001/1000`. -/
def marginFactor : Matrix (Fin 2) (Fin 3) ℚ := !![181 / 128, 0, 181 / 128; 0, 181 / 128, -543 / 512]

private def marginSlack (i : Fin 7) : Matrix (Fin 2) (Fin 2) ℚ :=
  let E := targets ℚ i - marginFactor * observations ℚ i
  ((1001 / 1000 : ℚ) ^ 2) • 1 - Eᵀ * E

private theorem margin_pivots (i : Fin 7) : HasPivots (marginSlack i) := by
  fin_cases i <;> decide +kernel

/-- A rational state preimage of a compatible unit residual invisible to the original reader. -/
def invisibleState : Original → ℚ := embedding 0 *ᵥ ![1, 0]

theorem invisible_state_control :
    let r := defect 0 *ᵥ invisibleState
    let t := targetReadout 0 *ᵥ invisibleState
    (∀ j, (originalReader *ᵥ r) j = 0) ∧ r ⬝ᵥ (residualMetric 0 *ᵥ r) = 1 ∧ t ⬝ᵥ t = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable section

def toReal {m n : Type*} (M : Matrix m n ℚ) : Matrix m n ℝ := M.map (Rat.castHom ℝ)

private theorem toReal_mul {m n k : Type*} [Fintype n] (A : Matrix m n ℚ) (B : Matrix n k ℚ) :
    toReal (A * B) = toReal A * toReal B := Matrix.map_mul (f := Rat.castHom ℝ)

private theorem toReal_transpose {m n : Type*} (A : Matrix m n ℚ) :
    toReal Aᵀ = (toReal A)ᵀ := rfl

private theorem toReal_one {n : Type*} [DecidableEq n] :
    toReal (1 : Matrix n n ℚ) = 1 :=
  Matrix.map_one _ (map_zero (Rat.castHom ℝ)) (map_one (Rat.castHom ℝ))

private theorem toReal_sub {m n : Type*} (A B : Matrix m n ℚ) :
    toReal (A - B) = toReal A - toReal B := by
  ext i j
  exact map_sub (Rat.castHom ℝ) (A i j) (B i j)

private theorem toReal_smul {m n : Type*} (c : ℚ) (A : Matrix m n ℚ) :
    toReal (c • A) = (c : ℝ) • toReal A := by
  ext i j
  exact map_mul (Rat.castHom ℝ) c (A i j)

private theorem toReal_zero {m n : Type*} : toReal (0 : Matrix m n ℚ) = 0 := by
  ext i j
  exact map_zero (Rat.castHom ℝ)

private theorem pivot_test_sound (M : Matrix (Fin 2) (Fin 2) ℚ) (h : HasPivots M)
    (z : Fin 2 → ℝ) : 0 ≤ quadratic (toReal M) z := by
  let a := toReal M 0 0
  let b := toReal M 0 1
  let c := toReal M 1 1
  have symmetric : toReal M 1 0 = b := congrArg (fun q : ℚ => (q : ℝ)) h.1.symm
  have positive : 0 < a := by
    change 0 < (M 0 0 : ℝ)
    exact_mod_cast h.2.1
  have determinant : 0 ≤ a * c - b ^ 2 := by
    change 0 ≤ (M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) ^ 2
    exact_mod_cast h.2.2
  have completed : a * quadratic (toReal M) z =
      (a * z 0 + b * z 1) ^ 2 + (a * c - b ^ 2) * (z 1) ^ 2 := by
    simp only [quadratic, dot_two, mulVec_two, symmetric]
    change a * (z 0 * (a * z 0 + b * z 1) + z 1 * (b * z 0 + c * z 1)) = _
    ring
  apply nonneg_of_mul_nonneg_right _ positive
  rw [completed]
  exact add_nonneg (sq_nonneg _) (mul_nonneg determinant (sq_nonneg _))

private theorem observations_real (i : Fin 7) : toReal (observations ℚ i) = observations ℝ i := by
  ext r c
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    norm_num [toReal, observations, shape, vecHead, vecTail]

private theorem targets_real (i : Fin 7) : toReal (targets ℚ i) = targets ℝ i := by
  ext r c
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    norm_num [toReal, targets, shape, vecHead, vecTail]

private theorem metric_blocks_real (i : Fin 7) : toReal (residualMetric i) =
    fromBlocks 1 0 0 ((1 / 4 : ℝ) • (1 - (observations ℝ i)ᵀ * observations ℝ i)) := by
  have h := fromBlocks_map (1 : Matrix (Fin 3) (Fin 3) ℚ) 0 0
    ((1 / 4 : ℚ) • (1 - (observations ℚ i)ᵀ * observations ℚ i)) (Rat.castHom ℝ)
  change toReal (residualMetric i) = fromBlocks (toReal 1) (toReal 0) (toReal 0)
    (toReal ((1 / 4 : ℚ) • (1 - (observations ℚ i)ᵀ * observations ℚ i))) at h
  simpa only [toReal_one, toReal_zero, toReal_smul, toReal_sub, toReal_mul, toReal_transpose,
    observations_real, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h

/-- Every original residual metric is between `3/16` and `1` times the identity. -/
theorem residual_metric_bounds (i : Fin 7) (x : Original → ℝ) :
    (3 / 16) * energy x ≤ quadratic (toReal (residualMetric i)) x ∧
      quadratic (toReal (residualMetric i)) x ≤ energy x := by
  let u := x ∘ Sum.inl
  let v := x ∘ Sum.inr
  have split : Sum.elim u v = x := by
    funext a
    cases a <;> rfl
  have total : energy x = energy u + energy v := by
    rw [← split, energy, sumElim_dotProduct_sumElim]
    rfl
  have bound := pivot_test_sound _ (observation_pivots i) v
  simp only [toReal_sub, toReal_smul, toReal_one, toReal_mul, toReal_transpose, observations_real,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, quadratic_sub, quadratic_smul, quadratic_one,
    ← energy_mulVec] at bound
  have product : toReal (residualMetric i) *ᵥ x = Sum.elim u
      (((1 / 4 : ℝ) • (1 - (observations ℝ i)ᵀ * observations ℝ i)) *ᵥ v) := by
    rw [metric_blocks_real, fromBlocks_mulVec]
    simp only [one_mulVec, zero_mulVec, add_zero, zero_add, u, v]
  have formula : quadratic (toReal (residualMetric i)) x =
      energy u + (1 / 4) * (energy v - energy (observations ℝ i *ᵥ v)) := by
    rw [quadratic, product, ← split, sumElim_dotProduct_sumElim]
    change energy u + quadratic ((1 / 4 : ℝ) • (1 - (observations ℝ i)ᵀ * observations ℝ i)) v = _
    rw [quadratic_smul, quadratic_sub, quadratic_one, ← energy_mulVec]
  constructor
  · linarith only [total, formula, bound, energy_nonneg u]
  · linarith only [total, formula, energy_nonneg v, energy_nonneg (observations ℝ i *ᵥ v)]

/-- On the projector range, the original residual metric keeps a positive gap. -/
theorem residual_gap_on_range (i : Fin 7) (x : Original → ℝ)
    (fixed : toReal (defect i) *ᵥ x = x) :
    (3 / 16 : ℝ) * energy x ≤ quadratic (toReal (residualMetric i)) (toReal (defect i) *ᵥ x) := by
  rw [fixed]
  exact (residual_metric_bounds i x).1

/-- State and target use the unit metric in the joint passivity inequality. -/
theorem jointly_passive (i : Fin 7) (x : Original → ℝ) :
    energy (toReal (feedback i) *ᵥ x) + energy (toReal (targetReadout i) *ᵥ x) ≤ energy x := by
  have h := pivot_test_sound _ (passivity_pivots i) (toReal (coordinateReader i) *ᵥ x)
  rw [quadratic_pullback] at h
  have eq := congrArg (fun B => quadratic (toReal B) x) (passivity_slack i)
  simp only [toReal_sub, toReal_mul, toReal_one, toReal_transpose, quadratic_sub, quadratic_one,
    ← energy_mulVec] at eq
  simp only [toReal_sub, toReal_mul, toReal_transpose] at h
  linarith only [eq, h]

/-- The same common factor applied to the selected original rows of all seven rational models. -/
def PhysicalFit (W : Matrix (Fin 2) (Fin 3) ℝ) (g : ℝ) : Prop :=
  ∀ i, OriginalFit (toReal (residualMetric i)) (toReal (defect i))
    (toReal (targetReadout i)) (toReal originalReader) W g

theorem physical_iff_reduced (W : Matrix (Fin 2) (Fin 3) ℝ) (g : ℝ) :
    PhysicalFit W g ↔ ReducedFit W g := by
  unfold PhysicalFit ReducedFit
  apply forall_congr'
  intro i
  have leftInverse : toReal (coordinateReader i) * toReal (embedding i) = 1 := by
    simpa only [toReal_mul, toReal_one] using congrArg toReal (coordinate_embedding i)
  have pullback : (toReal (embedding i))ᵀ * toReal (residualMetric i) * toReal (embedding i) = 1 := by
    simpa only [toReal_mul, toReal_transpose, toReal_one] using congrArg toReal (metric_embedding i)
  have reader : toReal originalReader * toReal (embedding i) = observations ℝ i := by
    simpa only [toReal_mul, observations_real] using congrArg toReal (reader_embedding i)
  have h := projector_fit_iff (toReal (embedding i)) (toReal (coordinateReader i))
    (toReal (residualMetric i)) (targets ℝ i) (toReal originalReader) (observations ℝ i) W g
    leftInverse pullback reader
  simpa only [error, defect, targetReadout, toReal_mul, targets_real] using h

/-- The seven original-coordinate models attain tolerance one at the unique irrational factor. -/
theorem physical_boundary (W : Matrix (Fin 2) (Fin 3) ℝ) :
    PhysicalFit W 1 ↔ W = factor (Real.sqrt 2) :=
  (physical_iff_reduced W 1).trans (reduced_boundary W)

theorem physical_lower_bound {W : Matrix (Fin 2) (Fin 3) ℝ} {g : ℝ}
    (fit : PhysicalFit W g) : 1 ≤ g :=
  reduced_lower_bound ((physical_iff_reduced W g).mp fit)

theorem no_rational_physical_factor (W : Matrix (Fin 2) (Fin 3) ℚ) :
    ¬ PhysicalFit (toReal W) 1 :=
  fun fit => no_rational_factor W ((physical_iff_reduced _ _).mp fit)

/-- A positive tolerance margin admits the explicit rational factor in the same physical models. -/
theorem rational_margin : PhysicalFit (toReal marginFactor) ((1001 / 1000 : ℝ) ^ 2) := by
  apply (physical_iff_reduced _ _).mpr
  intro i z
  have h := pivot_test_sound _ (margin_pivots i) z
  simp only [marginSlack, toReal_sub, toReal_smul, toReal_one, toReal_mul, toReal_transpose,
    targets_real, observations_real, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, quadratic_sub,
    quadratic_smul, quadratic_one, ← energy_mulVec] at h
  exact sub_nonneg.mp h

end

end Max.VectorTargetRationalThreshold

/-- info: 'Max.VectorTargetRationalThreshold.physical_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.VectorTargetRationalThreshold.physical_boundary

/-- info: 'Max.VectorTargetRationalThreshold.no_rational_physical_factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.VectorTargetRationalThreshold.no_rational_physical_factor

/-- info: 'Max.VectorTargetRationalThreshold.rational_margin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.VectorTargetRationalThreshold.rational_margin
