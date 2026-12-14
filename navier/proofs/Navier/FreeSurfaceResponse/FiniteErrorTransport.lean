import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Finite energy geometry and conditional transport of local errors.

The matrices are real mathematical data. No executable admission, matrix
assembly, finite flow, Taylor estimate, pressure identification or PDE transfer
is asserted here. The energy norm is an explicit function; the default norm on
finite coordinate functions is never used as the energy norm.
-/

namespace Navier.FreeSurfaceResponse.FiniteErrorTransport

open Matrix
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev Velocity (n : ℕ) := Fin n → ℝ
abbrev State (n : ℕ) := Fin n ⊕ Unit → ℝ

def column {n : ℕ} (e : Velocity n) : Matrix (Fin n) Unit ℝ := fun i _ => e i

def energyMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (kappa : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks M 0 0 (kappa⁻¹ • (1 : Matrix Unit Unit ℝ))

def generator {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks (-(M⁻¹ * D)) (-(M⁻¹ * column e)) (kappa • (column e)ᵀ) 0

def energyPair {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (kappa : ℝ)
    (x y : State n) : ℝ := x ⬝ᵥ (energyMatrix M kappa *ᵥ y)

def energyNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (kappa : ℝ)
    (x : State n) : ℝ := Real.sqrt (energyPair M kappa x x)

private theorem column_mulVec {n : ℕ} (e : Velocity n) (z : Unit → ℝ) :
    column e *ᵥ z = z () • e := by
  ext i
  simp [column, Matrix.mulVec, dotProduct, mul_comm]

private theorem transpose_column_mulVec {n : ℕ} (e u : Velocity n) :
    (column e)ᵀ *ᵥ u = fun _ => e ⬝ᵥ u := by
  ext z
  simp [column, Matrix.mulVec, dotProduct]

theorem energy_pair_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (kappa : ℝ)
    (x y : State n) :
    energyPair M kappa x y =
      (x ∘ Sum.inl) ⬝ᵥ (M *ᵥ (y ∘ Sum.inl)) +
        kappa⁻¹ * x (Sum.inr ()) * y (Sum.inr ()) := by
  simp [energyPair, energyMatrix, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib]
  ring

theorem energyMatrix_symmetric {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (kappa : ℝ) (symmetric : Mᵀ = M) : (energyMatrix M kappa)ᵀ = energyMatrix M kappa := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrFun (congrFun symmetric i) j
    | inr j => simp [energyMatrix, Matrix.fromBlocks]
  | inr i =>
    cases j with
    | inl j => simp [energyMatrix, Matrix.fromBlocks]
    | inr j => simp [energyMatrix, Matrix.fromBlocks]

theorem energyMatrix_positive {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (kappa : ℝ) (mass : M.PosDef) (positive : 0 < kappa) :
    (energyMatrix M kappa).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.isHermitian_iff_isSymm.mpr
    exact energyMatrix_symmetric M kappa (Matrix.isHermitian_iff_isSymm.mp mass.isHermitian)
  · intro x nonzero
    change 0 < energyPair M kappa x x
    rw [energy_pair_eq]
    have velocity_nonnegative : 0 ≤ (x ∘ Sum.inl) ⬝ᵥ (M *ᵥ (x ∘ Sum.inl)) := by
      simpa using mass.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have height_nonnegative : 0 ≤ kappa⁻¹ * (x (Sum.inr ()))^2 :=
      mul_nonneg (inv_pos.mpr positive).le (sq_nonneg _)
    by_cases velocity_zero : x ∘ Sum.inl = 0
    · have height_nonzero : x (Sum.inr ()) ≠ 0 := by
        intro height_zero
        apply nonzero
        funext i
        cases i with
        | inl i => exact congrFun velocity_zero i
        | inr i => simpa using height_zero
      have height_positive : 0 < kappa⁻¹ * (x (Sum.inr ()))^2 :=
        mul_pos (inv_pos.mpr positive) (sq_pos_of_ne_zero height_nonzero)
      nlinarith
    · have velocity_positive : 0 < (x ∘ Sum.inl) ⬝ᵥ (M *ᵥ (x ∘ Sum.inl)) := by
        simpa using mass.dotProduct_mulVec_pos velocity_zero
      nlinarith

/-- The exact restoring and kinematic couplings cancel in the energy pairing. -/
theorem energy_generator {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (mass : M.PosDef) (nonzero : kappa ≠ 0) :
    energyMatrix M kappa * generator M D e kappa =
      Matrix.fromBlocks (-D) (-column e) (column e)ᵀ (0 : Matrix Unit Unit ℝ) := by
  letI : Invertible M := mass.isUnit.invertible
  have inverse : M * M⁻¹ = 1 := Matrix.mul_inv_of_invertible M
  have coupling : (kappa⁻¹ • (1 : Matrix Unit Unit ℝ)) *
      (kappa • (column e)ᵀ) = (column e)ᵀ := by
    ext i j
    simp [Matrix.mul_apply, column, nonzero]
  simp only [energyMatrix, generator, Matrix.fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_neg]
  rw [← Matrix.mul_assoc, inverse, Matrix.one_mul,
    ← Matrix.mul_assoc, inverse, Matrix.one_mul, coupling]
  simp only [neg_zero, zero_add]

theorem lyapunov_identity {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (mass : M.PosDef)
    (symmetricD : Dᵀ = D) (nonzero : kappa ≠ 0) :
    (generator M D e kappa)ᵀ * energyMatrix M kappa +
        energyMatrix M kappa * generator M D e kappa =
      Matrix.fromBlocks ((-2 : ℝ) • D) 0 0 (0 : Matrix Unit Unit ℝ) := by
  have symmetricE := energyMatrix_symmetric M kappa
    (Matrix.isHermitian_iff_isSymm.mp mass.isHermitian)
  calc
    _ = (energyMatrix M kappa * generator M D e kappa)ᵀ +
        energyMatrix M kappa * generator M D e kappa := by
      rw [Matrix.transpose_mul, symmetricE]
    _ = _ := by
      rw [energy_generator M D e kappa mass nonzero]
      ext i j
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          have entry := congrFun (congrFun symmetricD i) j
          simp only [Matrix.transpose_apply] at entry
          simp [Matrix.fromBlocks, entry, smul_eq_mul]
          ring
        | inr j => simp [Matrix.fromBlocks]
      | inr i =>
        cases j with
        | inl j => simp [Matrix.fromBlocks]
        | inr j => simp [Matrix.fromBlocks]

theorem generator_pairing {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (mass : M.PosDef) (nonzero : kappa ≠ 0)
    (x : State n) :
    energyPair M kappa x (generator M D e kappa *ᵥ x) =
      -((x ∘ Sum.inl) ⬝ᵥ (D *ᵥ (x ∘ Sum.inl))) := by
  unfold energyPair
  rw [Matrix.mulVec_mulVec, energy_generator M D e kappa mass nonzero]
  have split : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) :=
    (Sum.elim_comp_inl_inr x).symm
  conv_lhs => lhs; rw [split]
  rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  rw [Matrix.neg_mulVec, Matrix.neg_mulVec, column_mulVec, transpose_column_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, dotProduct_add, dotProduct_neg,
    dotProduct_smul, smul_eq_mul]
  have height : (x ∘ Sum.inr) ⬝ᵥ (fun _ : Unit => e ⬝ᵥ (x ∘ Sum.inl)) =
      x (Sum.inr ()) * (e ⬝ᵥ (x ∘ Sum.inl)) := by simp [dotProduct]
  rw [height, dotProduct_comm e (x ∘ Sum.inl)]
  dsimp only [Function.comp_apply]
  ring

theorem generator_dissipative {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ)
    (e : Velocity n) (kappa : ℝ) (mass : M.PosDef) (viscous : D.PosSemidef)
    (positive : 0 < kappa) (x : State n) :
    energyPair M kappa x (generator M D e kappa *ᵥ x) ≤ 0 := by
  rw [generator_pairing M D e kappa mass positive.ne' x]
  have nonnegative : 0 ≤ (x ∘ Sum.inl) ⬝ᵥ (D *ᵥ (x ∘ Sum.inl)) := by
    simpa using viscous.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  linarith

@[implicit_reducible]
private def energyCore {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (kappa : ℝ)
    (mass : M.PosDef) (positive : 0 < kappa) : InnerProductSpace.Core ℝ (State n) where
  inner := energyPair M kappa
  conj_inner_symm x y := by
    change energyPair M kappa y x = energyPair M kappa x y
    have symmetric := energyMatrix_symmetric M kappa
      (Matrix.isHermitian_iff_isSymm.mp mass.isHermitian)
    unfold energyPair
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, symmetric,
      dotProduct_comm]
  re_inner_nonneg x := by
    change 0 ≤ energyPair M kappa x x
    simpa [energyPair] using
      (energyMatrix_positive M kappa mass positive).posSemidef.dotProduct_mulVec_nonneg x
  add_left x y z := by simp [energyPair, add_dotProduct]
  smul_left x y r := by simp [energyPair, smul_dotProduct, smul_eq_mul]
  definite x zero := by
    by_contra nonzero
    have strictly_positive : 0 < energyPair M kappa x x := by
      simpa [energyPair] using
        (energyMatrix_positive M kappa mass positive).dotProduct_mulVec_pos nonzero
    linarith

theorem energyNorm_nonnegative {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (kappa : ℝ) (x : State n) : 0 ≤ energyNorm M kappa x := Real.sqrt_nonneg _

theorem energyNorm_square {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (kappa : ℝ) (mass : M.PosDef) (positive : 0 < kappa) (x : State n) :
    energyNorm M kappa x ^ 2 = energyPair M kappa x x := by
  apply Real.sq_sqrt
  simpa [energyPair] using
    (energyMatrix_positive M kappa mass positive).posSemidef.dotProduct_mulVec_nonneg x

theorem energyNorm_zero_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (kappa : ℝ) (mass : M.PosDef) (positive : 0 < kappa) (x : State n) :
    energyNorm M kappa x = 0 ↔ x = 0 := by
  constructor
  · intro zero
    have square := energyNorm_square M kappa mass positive x
    by_contra nonzero
    have strictly_positive : 0 < energyPair M kappa x x := by
      simpa [energyPair] using
        (energyMatrix_positive M kappa mass positive).dotProduct_mulVec_pos nonzero
    rw [zero] at square
    nlinarith
  · intro zero
    subst x
    simp [energyNorm, energyPair]

theorem energyNorm_triangle {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (kappa : ℝ) (mass : M.PosDef) (positive : 0 < kappa) (x y : State n) :
    energyNorm M kappa (x + y) ≤ energyNorm M kappa x + energyNorm M kappa y := by
  letI : InnerProductSpace.Core ℝ (State n) := energyCore M kappa mass positive
  let weighted : NormedAddCommGroup (State n) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := State n)
  -- Pass the energy group explicitly: typeclass search on this coordinate
  -- type could otherwise select its existing Pi norm.
  let energyGroup : SeminormedAddGroup (State n) := { weighted with }
  exact @norm_add_le (State n) energyGroup x y

theorem energyNorm_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (kappa : ℝ) (x : State n) : energyNorm M kappa (-x) = energyNorm M kappa x := by
  simp [energyNorm, energyPair, Matrix.mulVec_neg]

theorem energyNorm_sub_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (kappa : ℝ) (mass : M.PosDef) (positive : 0 < kappa) (x y : State n) :
    energyNorm M kappa (x - y) ≤ energyNorm M kappa x + energyNorm M kappa y := by
  simpa only [sub_eq_add_neg, energyNorm_neg] using
    energyNorm_triangle M kappa mass positive x (-y)

def affineStep {n : ℕ} (T : State n →ₗ[ℝ] State n) (f x : State n) : State n := T x + f

def localDefect {n : ℕ} (T : State n →ₗ[ℝ] State n) (f y next : State n) : State n :=
  next - affineStep T f y

theorem shared_affine_error {n : ℕ} (T : State n →ₗ[ℝ] State n)
    (f x y next : State n) :
    affineStep T f x - next = T (x - y) - localDefect T f y next := by
  simp only [affineStep, localDefect, map_sub]
  abel

/-- Contractivity of the exact finite step is an explicit remaining flow
obligation. No contractivity of a rounded or affine augmented matrix is used. -/
theorem accumulated_error {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (kappa : ℝ) (mass : M.PosDef) (positive : 0 < kappa)
    (T : ℕ → State n →ₗ[ℝ] State n) (f x y : ℕ → State n)
    (C : ℝ) (epsilon : ℕ → ℝ) (N : ℕ)
    (exactStep : ∀ j < N, x (j + 1) = affineStep (T j) (f j) (x j))
    (contractive : ∀ j < N, ∀ v, energyNorm M kappa (T j v) ≤ energyNorm M kappa v)
    (localBound : ∀ j < N, energyNorm M kappa
      (localDefect (T j) (f j) (y j) (y (j + 1))) ≤ C * epsilon j) :
    energyNorm M kappa (x N - y N) ≤ energyNorm M kappa (x 0 - y 0) +
      C * ∑ j ∈ Finset.range N, epsilon j := by
  have prefixBound : ∀ k, k ≤ N → energyNorm M kappa (x k - y k) ≤
      energyNorm M kappa (x 0 - y 0) + C * ∑ j ∈ Finset.range k, epsilon j := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro inside
      have before : k < N := Nat.lt_of_succ_le inside
      have previous := ih (Nat.le_of_succ_le inside)
      rw [exactStep k before, shared_affine_error]
      calc
        _ ≤ energyNorm M kappa (T k (x k - y k)) + energyNorm M kappa
            (localDefect (T k) (f k) (y k) (y (k + 1))) :=
          energyNorm_sub_le M kappa mass positive _ _
        _ ≤ energyNorm M kappa (x k - y k) + C * epsilon k :=
          add_le_add (contractive k before _) (localBound k before)
        _ ≤ (energyNorm M kappa (x 0 - y 0) +
            C * ∑ j ∈ Finset.range k, epsilon j) + C * epsilon k :=
          add_le_add previous le_rfl
        _ = _ := by rw [Finset.sum_range_succ]; ring
  exact prefixBound N le_rfl

theorem common_feedthrough_error {n : ℕ} (row : State n →ₗ[ℝ] ℝ)
    (feed : ℝ) (x y : State n) :
    (row x + feed) - (row y + feed) = row (x - y) := by
  rw [map_sub]
  ring

/-- Two distinct rows and bounds are retained. Identifying these rows with
original rate-sensitive P and Tzz is not a hypothesis hidden in this theorem. -/
theorem two_outputs_enclosed {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (kappa : ℝ) (mass : M.PosDef) (positive : 0 < kappa)
    (T : ℕ → State n →ₗ[ℝ] State n) (f x y : ℕ → State n)
    (C : ℝ) (epsilon : ℕ → ℝ) (N : ℕ)
    (exactStep : ∀ j < N, x (j + 1) = affineStep (T j) (f j) (x j))
    (contractive : ∀ j < N, ∀ v, energyNorm M kappa (T j v) ≤ energyNorm M kappa v)
    (localBound : ∀ j < N, energyNorm M kappa
      (localDefect (T j) (f j) (y j) (y (j + 1))) ≤ C * epsilon j)
    (row : Fin 2 → State n →ₗ[ℝ] ℝ) (feed lower upper L : Fin 2 → ℝ)
    (nonnegativeL : ∀ c, 0 ≤ L c)
    (rowBound : ∀ c v, |row c v| ≤ L c * energyNorm M kappa v)
    (center : ∀ c, lower c ≤ row c (y N) + feed c ∧
      row c (y N) + feed c ≤ upper c) :
    ∀ c, lower c - L c * (energyNorm M kappa (x 0 - y 0) +
        C * ∑ j ∈ Finset.range N, epsilon j) ≤ row c (x N) + feed c ∧
      row c (x N) + feed c ≤ upper c + L c * (energyNorm M kappa (x 0 - y 0) +
        C * ∑ j ∈ Finset.range N, epsilon j) := by
  have transported := accumulated_error M kappa mass positive T f x y C epsilon N
    exactStep contractive localBound
  intro c
  have estimate := (rowBound c (x N - y N)).trans
    (mul_le_mul_of_nonneg_left transported (nonnegativeL c))
  rw [← common_feedthrough_error (row c) (feed c) (x N) (y N)] at estimate
  have signed := abs_le.mp estimate
  exact ⟨by linarith [(center c).1], by linarith [(center c).2]⟩

namespace Examples

def mass : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
def viscous : Matrix (Fin 1) (Fin 1) ℝ := (3 : ℝ) • 1
def coupling : Velocity 1 := fun _ => 5

theorem mass_positive : mass.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    fin_cases i
    fin_cases j
    rfl
  · intro x nonzero
    have coordinate : x 0 ≠ 0 := by
      intro zero
      apply nonzero
      funext i
      fin_cases i
      exact zero
    simp [mass, Matrix.mulVec, dotProduct, smul_eq_mul]
    nlinarith [sq_pos_of_ne_zero coordinate]

theorem nonunit_energy_positive : (energyMatrix mass 7).PosDef :=
  energyMatrix_positive mass 7 mass_positive (by norm_num)

theorem viscous_nonnegative : viscous.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    fin_cases i
    fin_cases j
    rfl
  · intro x
    simp [viscous, Matrix.mulVec, dotProduct, smul_eq_mul]
    nlinarith [sq_nonneg (x 0)]

theorem nonunit_dissipative (x : State 1) :
    energyPair mass 7 x (generator mass viscous coupling 7 *ᵥ x) ≤ 0 :=
  generator_dissipative mass viscous coupling 7 mass_positive viscous_nonnegative
    (by norm_num) x

theorem nonzero_coupling_blocks :
    energyMatrix mass 7 * generator mass viscous coupling 7 =
      Matrix.fromBlocks (fun _ _ => (-3 : ℝ)) (fun _ _ => (-5 : ℝ))
        (fun _ _ => (5 : ℝ)) (0 : Matrix Unit Unit ℝ) := by
  rw [energy_generator mass viscous coupling 7 mass_positive (by norm_num)]
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => fin_cases i; fin_cases j; norm_num [viscous, Matrix.one_apply]
    | inr j => simp [column, coupling]
  | inr i =>
    cases j with
    | inl j => simp [column, coupling]
    | inr j => simp

def state (a : ℝ) : State 1 := Sum.elim (fun _ => a) (fun _ => 0)

private theorem state_add (a b : ℝ) : state a + state b = state (a + b) := by
  funext i
  cases i <;> simp [state]

private theorem state_sub (a b : ℝ) : state a - state b = state (a - b) := by
  funext i
  cases i <;> simp [state]

theorem shared_forcing_nonzero_initial_error :
    state 3 ≠ 0 ∧ state 2 - state 1 ≠ 0 ∧
      localDefect (LinearMap.id : State 1 →ₗ[ℝ] State 1) (state 3) (state 1) (state 6) =
        state 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro zero
    have at_velocity := congrFun zero (Sum.inl 0)
    norm_num [state] at at_velocity
  · intro zero
    have at_velocity := congrFun zero (Sum.inl 0)
    norm_num [state] at at_velocity
  · norm_num [localDefect, affineStep, state_add, state_sub]

theorem one_step_with_initial_error :
    energyNorm mass 7 (state 5 - state 6) ≤
      energyNorm mass 7 (state 2 - state 1) + energyNorm mass 7 (state 2) := by
  let x : ℕ → State 1 := fun j => if j = 0 then state 2 else state 5
  let y : ℕ → State 1 := fun j => if j = 0 then state 1 else state 6
  have result := accumulated_error mass 7 mass_positive (by norm_num)
    (fun _ => LinearMap.id) (fun _ => state 3) x y 1
    (fun _ => energyNorm mass 7 (state 2)) 1
    (by
      intro j before
      have zero : j = 0 := by omega
      subst j
      norm_num [x, affineStep, state_add])
    (by intro j before v; exact le_rfl)
    (by
      intro j before
      have zero : j = 0 := by omega
      subst j
      simp [y, shared_forcing_nonzero_initial_error.2.2])
  simpa [x, y] using result

end Examples

end
end Navier.FreeSurfaceResponse.FiniteErrorTransport
