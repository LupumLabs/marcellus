import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.EntranceCount
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Gram
import Navier.Semantics.DefiniteCertificate
import Mathlib.Data.Rat.Cast.Order

/-! Inertia certificates for the mode count.

A factor `L : Matrix m n ℝ` and weights `d : m → ℝ` certify a symmetric `A : Matrix n n ℝ`
when the computed residual `R = A - Lᵀ diag(d) L` satisfies `∑_{j ≠ i} |R i j| ≤ R i i` for
each row `i`. On a finite-dimensional space with `QB x - c QR x = (T x)ᵀ A (T x)` for a linear
map `T`, the mode count `modeCount QB QR c` is then at most the number of negative weights
(`InertiaCertificate.modeCount_le`). With zero residual, a right inverse of a square `L` and a
linear equivalence `e` in place of `T`, it equals that number
(`modeCount_eq_card_neg_of_factor`). For rational data the Bool-valued
`RatInertiaCertificate.check` and `checkAttained` decide these hypotheses for the real cast
(`modeCount_le_of_check`, `modeCount_eq_of_checkAttained`); the controls run them through
`decide +kernel` at sizes `2` and `3`.

Relation to `Semantics.DefiniteCertificate`: there `L` is unit lower triangular, `0 ≤ D i`, the
matrix is a Hermitian complex matrix in a box, and `certificate_nonneg` gives
`0 ≤ re (x* A x)`. Here `A` is one real symmetric matrix, `L` is any factor, the weights have
either sign, and the conclusion bounds the negative index. `dominant_form_nonneg` applies its
`hermitian_nonneg_of_dominant` to the complexified residual. `InertiaCertificate.form_nonneg`,
for nonnegative weights, is the real point-matrix analogue of `certificate_nonneg`.

Production certificate, not in the repository: the lane's count theorems assume a source
dimension at most `21 n - 31`, so one threshold needs a rational square matrix of up to that
size, and its Gram data needs the order-`k` assembly, which the repository does not have. If the
entries of `L` have denominators dividing `10 ^ k` and the weights denominators dividing
`10 ^ k'`, the entries of `Lᵀ diag(d) L` have denominators dividing `10 ^ (2k + k')`. The check
evaluates matrix products by their definition; the kernel runs it here at sizes `2` and `3`,
and its cost at production size is not measured. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

noncomputable section

open Finset Matrix

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ### Forms -/

/-- Weighted squares below the shifted form. On a finite-dimensional space, if
`∑ i, d i (ℓ i x)² ≤ QB x - c QR x` for every `x`, the mode count below `c` is at most the number
of negative weights. The negative-weight functionals are the equations of
`modeCount_le_card_of_equations`. -/
theorem modeCount_le_card_neg [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    {QB QR : QuadraticForm ℝ V} {c : ℝ} (ℓ : ι → V →ₗ[ℝ] ℝ) (d : ι → ℝ)
    (h : ∀ x, ∑ i, d i * ℓ i x ^ 2 ≤ QB x - c * QR x) :
    modeCount QB QR c ≤ (univ.filter fun i => d i < 0).card := by
  classical
  have hcount := modeCount_le_card_of_equations (QB := QB) (QR := QR) (c := c)
    (fun i : {i // d i < 0} => ℓ i.1) fun x hx => by
      have hnonneg : 0 ≤ ∑ i, d i * ℓ i x ^ 2 := Finset.sum_nonneg fun i _ => by
        by_cases hi : d i < 0
        · rw [show ℓ i x = 0 from hx ⟨i, hi⟩]
          simp
        · exact mul_nonneg (not_lt.1 hi) (sq_nonneg _)
      linarith [h x]
  rw [Fintype.card_subtype] at hcount
  convert hcount using 2

/-- Weighted squares equal to the shifted form in coordinates. If `e` is a linear equivalence and
`QB x - c QR x = ∑ i, d i (e x i)²`, the mode count below `c` is the number of negative weights:
`modeCount_eq_ncard` for the pair `(QB - c QR, ∑ (e x i)²)` at threshold `0`. -/
theorem modeCount_eq_card_neg {ι : Type*} [Fintype ι] {QB QR : QuadraticForm ℝ V} {c : ℝ}
    (e : V ≃ₗ[ℝ] (ι → ℝ)) (d : ι → ℝ) (h : ∀ x, QB x - c * QR x = ∑ i, d i * e x i ^ 2) :
    modeCount QB QR c = (univ.filter fun i => d i < 0).card := by
  classical
  have : FiniteDimensional ℝ V := LinearEquiv.finiteDimensional e.symm
  let Q1 : QuadraticForm ℝ V :=
    (QuadraticMap.weightedSumSquares ℝ fun _ : ι => (1 : ℝ)).comp e.toLinearMap
  have hshift : modeCount QB QR c = modeCount (QB - c • QR) Q1 0 := by
    simp [modeCount]
  rw [hshift, modeCount_eq_ncard e d (fun x => by rw [shifted_apply]; exact h x)
    (fun x => by simp [Q1, QuadraticMap.weightedSumSquares_apply, sq]) 0,
    Set.ncard_eq_toFinset_card', Set.toFinset_setOf]

/-! ### Real matrices -/

section Matrix

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Weak diagonal dominance of every row: `∑_{j ≠ i} |R i j| ≤ R i i`. -/
def RowDominant (R : Matrix n n ℝ) : Prop :=
  ∀ i, ∑ j ∈ univ.erase i, |R i j| ≤ R i i

/-- A symmetric row-dominant real matrix has a nonnegative form, by
`Semantics.DefiniteCertificate.hermitian_nonneg_of_dominant` applied to its complexification. -/
theorem dominant_form_nonneg {R : Matrix n n ℝ} (hR : R.IsSymm) (hdom : RowDominant R)
    (x : n → ℝ) : 0 ≤ x ⬝ᵥ R *ᵥ x := by
  have hH : (R.map ((↑) : ℝ → ℂ)).IsHermitian := by
    ext i j
    simp [hR.apply i j]
  have h := Navier.Semantics.DefiniteCertificate.hermitian_nonneg_of_dominant _ hH
    (fun i => by simpa [Complex.norm_real] using hdom i) (fun i => (x i : ℂ))
  have e : star (fun i => (x i : ℂ)) ⬝ᵥ (R.map ((↑) : ℝ → ℂ) *ᵥ fun i => (x i : ℂ)) =
      ((x ⬝ᵥ R *ᵥ x : ℝ) : ℂ) := by
    simp [dotProduct, mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
  rwa [e, Complex.ofReal_re] at h

omit [DecidableEq n] in
/-- The form of a congruence is a weighted sum of squares, through
`FiniteComparison.dotProduct_transpose_mul`. -/
theorem congruence_form (L : Matrix m n ℝ) (d : m → ℝ) (x : n → ℝ) :
    x ⬝ᵥ (Lᵀ * diagonal d * L) *ᵥ x = ∑ k, d k * (L *ᵥ x) k ^ 2 := by
  rw [Matrix.mul_assoc, dotProduct_transpose_mul, ← Matrix.mulVec_mulVec]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Residual `A - Lᵀ diag(d) L` of a factor `L` and weights `d`. -/
def congruenceResidual (A : Matrix n n ℝ) (L : Matrix m n ℝ) (d : m → ℝ) : Matrix n n ℝ :=
  A - Lᵀ * diagonal d * L

/-- `L` and `d` certify `A`: `A` is symmetric and the computed residual
`A - Lᵀ diag(d) L` is row dominant. -/
structure InertiaCertificate (A : Matrix n n ℝ) (L : Matrix m n ℝ) (d : m → ℝ) : Prop where
  symm : A.IsSymm
  dominant : RowDominant (congruenceResidual A L d)

namespace InertiaCertificate

variable {A : Matrix n n ℝ} {L : Matrix m n ℝ} {d : m → ℝ}

/-- The weighted squares of a certificate lie below the form of `A`. -/
theorem squares_le_form (hc : InertiaCertificate A L d) (x : n → ℝ) :
    ∑ k, d k * (L *ᵥ x) k ^ 2 ≤ x ⬝ᵥ A *ᵥ x := by
  have hP : (Lᵀ * diagonal d * L).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc]
  have hR := dominant_form_nonneg (R := congruenceResidual A L d) (hc.symm.sub hP) hc.dominant x
  have e : x ⬝ᵥ A *ᵥ x =
      x ⬝ᵥ (Lᵀ * diagonal d * L) *ᵥ x + x ⬝ᵥ congruenceResidual A L d *ᵥ x := by
    rw [← dotProduct_add, ← add_mulVec, congruenceResidual, add_sub_cancel]
  rw [e, congruence_form]
  linarith

/-- Certificate count. On a finite-dimensional space, if `QB x - c QR x = (T x)ᵀ A (T x)` for a
linear map `T` and `L, d` certify `A`, the mode count below `c` is at most the number of negative
weights. -/
theorem modeCount_le [FiniteDimensional ℝ V] {QB QR : QuadraticForm ℝ V} {c : ℝ}
    (hc : InertiaCertificate A L d) (T : V →ₗ[ℝ] (n → ℝ))
    (hT : ∀ x, QB x - c * QR x = T x ⬝ᵥ A *ᵥ T x) :
    modeCount QB QR c ≤ (univ.filter fun k => d k < 0).card :=
  modeCount_le_card_neg (fun k => (LinearMap.proj k).comp (L.mulVecLin.comp T)) d fun x => by
    rw [hT]
    exact hc.squares_le_form (T x)

/-- With no negative weight the form of `A` is nonnegative. -/
theorem form_nonneg (hc : InertiaCertificate A L d) (hd : ∀ k, 0 ≤ d k) (x : n → ℝ) :
    0 ≤ x ⬝ᵥ A *ᵥ x :=
  (Finset.sum_nonneg fun k _ => mul_nonneg (hd k) (sq_nonneg _)).trans (hc.squares_le_form x)

end InertiaCertificate

/-- Attained count. If `QB x - c QR x = (e x)ᵀ A (e x)` for a linear equivalence `e`, the
residual `A - Lᵀ diag(d) L` is zero and the square factor `L` has a right inverse `M`, the mode
count below `c` is the number of negative weights. -/
theorem modeCount_eq_card_neg_of_factor {QB QR : QuadraticForm ℝ V} {c : ℝ}
    {A L M : Matrix n n ℝ} {d : n → ℝ} (e : V ≃ₗ[ℝ] (n → ℝ))
    (hT : ∀ x, QB x - c * QR x = e x ⬝ᵥ A *ᵥ e x) (hR : congruenceResidual A L d = 0)
    (hLM : L * M = 1) :
    modeCount QB QR c = (univ.filter fun k => d k < 0).card := by
  have hML : M * L = 1 := mul_eq_one_comm.mp hLM
  let f : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) := LinearEquiv.ofLinear L.mulVecLin M.mulVecLin
    (LinearMap.ext fun x => by simp [Matrix.mulVec_mulVec, hLM])
    (LinearMap.ext fun x => by simp [Matrix.mulVec_mulVec, hML])
  have hA : A = Lᵀ * diagonal d * L := sub_eq_zero.mp hR
  refine modeCount_eq_card_neg (e.trans f) d fun x => ?_
  rw [hT, hA, congruence_form]
  rfl

end Matrix

/-! ### Rational data -/

/-- Rational data of an inertia certificate in dimension `n`: the matrix `A`, the factor `L`,
the weights `d` and an optional right inverse of `L`. The residual is computed, not
submitted. -/
structure RatInertiaCertificate (n : ℕ) where
  A : Matrix (Fin n) (Fin n) ℚ
  L : Matrix (Fin n) (Fin n) ℚ
  d : Fin n → ℚ
  inverse : Option (Matrix (Fin n) (Fin n) ℚ) := none

namespace RatInertiaCertificate

variable {n : ℕ} (κ : RatInertiaCertificate n)

/-- The rational residual `A - Lᵀ diag(d) L`. -/
def residual : Matrix (Fin n) (Fin n) ℚ :=
  κ.A - κ.Lᵀ * diagonal κ.d * κ.L

/-- Number of negative weights. -/
def negCount : ℕ :=
  (univ.filter fun k => κ.d k < 0).card

/-- The count check: `A` is symmetric and the residual is row dominant. -/
def check : Bool :=
  decide (∀ i j, κ.A i j = κ.A j i) &&
    decide (∀ i, ∑ j ∈ univ.erase i, |κ.residual i j| ≤ κ.residual i i)

/-- The attainment check: a right inverse `M` is supplied, the residual is zero and
`L * M = 1`. -/
def checkAttained : Bool :=
  match κ.inverse with
  | none => false
  | some M => decide (∀ i j, κ.residual i j = 0) &&
      decide (∀ i j, (κ.L * M) i j = (1 : Matrix (Fin n) (Fin n) ℚ) i j)

/-- Real cast of `A`. -/
def realA : Matrix (Fin n) (Fin n) ℝ := κ.A.map (↑)

/-- Real cast of `L`. -/
def realL : Matrix (Fin n) (Fin n) ℝ := κ.L.map (↑)

/-- Real cast of the weights. -/
def realD (k : Fin n) : ℝ := κ.d k

/-- The real cast of the rational residual is the residual of the real casts. -/
theorem residual_cast :
    κ.residual.map ((↑) : ℚ → ℝ) = congruenceResidual κ.realA κ.realL κ.realD := by
  let f : Matrix (Fin n) (Fin n) ℚ →+* Matrix (Fin n) (Fin n) ℝ := (Rat.castHom ℝ).mapMatrix
  have h : f κ.residual = f κ.A - (f κ.L)ᵀ * f (diagonal κ.d) * f κ.L := by
    rw [residual, map_sub, map_mul, map_mul]
    rfl
  rw [show f (diagonal κ.d) = diagonal κ.realD by
    ext i j
    by_cases hij : i = j <;> simp [f, realD, hij]] at h
  exact h

/-- Casting the weights to `ℝ` keeps the number of negative weights. -/
theorem negCount_cast : (univ.filter fun k => κ.realD k < 0).card = κ.negCount := by
  rw [negCount]
  congr 1
  exact Finset.filter_congr fun k _ => by simp [realD]

/-- Soundness of `check` for the real cast of the rational data. -/
theorem inertiaCertificate_of_check (h : κ.check = true) :
    InertiaCertificate κ.realA κ.realL κ.realD := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hsymm, hdom⟩ := h
  refine ⟨?_, fun i => ?_⟩
  · ext i j
    simp [realA, hsymm j i]
  · rw [← residual_cast]
    have := hdom i
    simp only [Matrix.map_apply]
    exact_mod_cast this

/-- Certificate count for rational data: on a finite-dimensional space, if `check` accepts and
`QB x - c QR x = (T x)ᵀ A (T x)` with `A` cast to `ℝ`, the mode count below `c` is at most the
number of negative weights. -/
theorem modeCount_le_of_check [FiniteDimensional ℝ V] {QB QR : QuadraticForm ℝ V} {c : ℝ}
    (h : κ.check = true) (T : V →ₗ[ℝ] (Fin n → ℝ))
    (hT : ∀ x, QB x - c * QR x = T x ⬝ᵥ κ.realA *ᵥ T x) :
    modeCount QB QR c ≤ κ.negCount := by
  rw [← negCount_cast]
  exact (κ.inertiaCertificate_of_check h).modeCount_le T hT

/-- Attained count for rational data: if `checkAttained` accepts and
`QB x - c QR x = (e x)ᵀ A (e x)` with `A` cast to `ℝ` and `e` a linear equivalence, the mode
count below `c` is the number of negative weights. -/
theorem modeCount_eq_of_checkAttained {QB QR : QuadraticForm ℝ V} {c : ℝ}
    (h : κ.checkAttained = true) (e : V ≃ₗ[ℝ] (Fin n → ℝ))
    (hT : ∀ x, QB x - c * QR x = e x ⬝ᵥ κ.realA *ᵥ e x) :
    modeCount QB QR c = κ.negCount := by
  rw [← negCount_cast]
  rcases hM : κ.inverse with _ | M
  · simp [checkAttained, hM] at h
  simp only [checkAttained, hM, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hR, hLM⟩ := h
  refine modeCount_eq_card_neg_of_factor (L := κ.realL) (M := M.map (↑)) e hT ?_ ?_
  · rw [← residual_cast]
    ext i j
    simp [hR i j]
  · have hLM' : κ.L * M = 1 := Matrix.ext hLM
    have h := congrArg (Rat.castHom ℝ).mapMatrix hLM'
    rw [map_mul, map_one] at h
    exact h

end RatInertiaCertificate

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount
