import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Canonical
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pure-algebraic ordered-field `L D L^T` matrix duality (zero `Complex`, zero spectral theory)

Mechanizes the complete positive-semidefinite matrix duality stack over an arbitrary
strictly ordered field `K` (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`)
and arbitrary dimension `n : ℕ` without square roots, eigenvalues, spectral theorems,
or `Complex` imports:

- `zero_qf_iff_mulVec_zero`: for symmetric PSD `A`, `x^T A x = 0 ↔ A x = 0`.
- `zero_diagonal_row`: `A i i = 0 → ∀ j, A i j = 0` (zero pivots need no permutations).
- `exists_unitLower_ldl`: `A = L * diagonal d * Lᵀ` with unit lower-triangular `L`
  (`det L = 1`) and `d i ≥ 0` (proved directly by Schur induction with zero matrix inversion).
- `exists_unitUpper_congruence_diagonal`: `Pᵀ * A * P = diagonal d` with unit
  upper-triangular `P` (`det P = 1`) and `d i ≥ 0`.
- `exists_weighted_rankOne`: `A i j = ∑ k, d k * V k i * V k j` with `d k ≥ 0`.
- `det_nonneg`: `0 ≤ A.det` for all `n`.
- `principal_det_nonneg`: `0 ≤ (A.submatrix e e).det` for any index map `e : Fin k → Fin n`.
- `algPSD_of_all_principal_minors_nonneg`: full ordered-field converse (all injective
  principal minors nonnegative implies `AlgPSD A`).
- `trace_mul_nonneg` & `trace_mul_eq_zero_iff`: Fejér's trace duality `0 ≤ tr(S A)`
  and the exact facial-reduction kernel characterization `tr(S A) = 0 ↔ S * A = 0`.
- `hadamard_psd`: Schur product theorem `AlgPSD S → AlgPSD A → AlgPSD (S ∘ A)`.
-/

namespace Max.Arithmetic.OrderedFieldPSD

open scoped BigOperators Matrix

set_option autoImplicit false

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Quadratic form `x^T A x = ∑ i, ∑ j, x i * A i j * x j`. -/
def qf {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) : K :=
  ∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j

/-- Purely algebraic symmetric positive semidefiniteness over an ordered field `K`. -/
def AlgPSD {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i j, A i j = A j i) ∧ ∀ x : Fin n → K, 0 ≤ qf A x

/-- Unit lower-triangular matrix: `1` on the diagonal, `0` strictly above. -/
def UnitLower {n : ℕ} (L : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i, L i i = 1) ∧ ∀ i j, i < j → L i j = 0

/-- Unit upper-triangular matrix: `1` on the diagonal, `0` strictly below. -/
def UnitUpper {n : ℕ} (P : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i, P i i = 1) ∧ ∀ i j, j < i → P i j = 0

omit [IsStrictOrderedRing K] in
lemma AlgPSD.symm {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : AlgPSD A) (i j : Fin n) :
    A i j = A j i :=
  hA.1 i j

omit [IsStrictOrderedRing K] in
lemma AlgPSD.transpose_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : AlgPSD A) :
    Aᵀ = A := by
  ext i j
  exact hA.1 j i

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma qf_eq_dotProduct_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    qf A x = ∑ i : Fin n, x i * A.mulVec x i := by
  unfold qf
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma qf_basis {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    qf A (Pi.single (M := fun _ => K) i 1) = A i i := by
  rw [qf_eq_dotProduct_mulVec]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, one_mul, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma qf_add_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hsym : ∀ i j, A i j = A j i)
    (u v : Fin n → K) (t : K) :
    qf A (fun i => u i + t * v i) =
      qf A u + 2 * t * (∑ i : Fin n, u i * A.mulVec v i) + t ^ 2 * qf A v := by
  have hcross :
      ∑ i : Fin n, ∑ j : Fin n, v i * A i j * u j =
      ∑ i : Fin n, ∑ j : Fin n, u i * A i j * v j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]
    ring
  have hmul :
      ∑ i : Fin n, u i * A.mulVec v i = ∑ i : Fin n, ∑ j : Fin n, u i * A i j * v j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold qf
  have hexpand :
      ∑ i : Fin n, ∑ j : Fin n, (u i + t * v i) * A i j * (u j + t * v j) =
      (∑ i : Fin n, ∑ j : Fin n, u i * A i j * u j) +
      t * (∑ i : Fin n, ∑ j : Fin n, u i * A i j * v j) +
      t * (∑ i : Fin n, ∑ j : Fin n, v i * A i j * u j) +
      t ^ 2 * (∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hexpand, hcross, hmul]
  ring

/-- Exact kernel characterization over any ordered field: `x^T A x = 0 ↔ A x = 0`.
Works even over non-Archimedean ordered fields using `t = -(A j j + 1) / (2 b)`. -/
theorem zero_qf_iff_mulVec_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : AlgPSD A)
    (v : Fin n → K) :
    qf A v = 0 ↔ A.mulVec v = 0 := by
  constructor
  · intro hv0
    ext j
    by_contra hne
    set b := A.mulVec v j
    have hb : b ≠ 0 := hne
    have h2b : (2 : K) * b ≠ 0 := mul_ne_zero two_ne_zero hb
    set t : K := -(A j j + 1) / (2 * b)
    have hge := hA.2 (fun i => Pi.single (M := fun _ => K) j 1 i + t * v i)
    rw [qf_add_smul hA.1, qf_basis, hv0] at hge
    have hsum : ∑ i : Fin n, Pi.single (M := fun _ => K) j 1 i * A.mulVec v i = b := by
      rw [Finset.sum_eq_single j]
      · simp [b]
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hsum] at hge
    have hval : A j j + 2 * t * b + t ^ 2 * 0 = -1 := by
      dsimp only [t]
      field_simp [h2b]
      ring
    linarith
  · intro hAv
    rw [qf_eq_dotProduct_mulVec, hAv]
    simp

/-- A zero diagonal entry of a PSD matrix forces its entire row (and column) to vanish. -/
theorem zero_diagonal_row {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : AlgPSD A)
    {i : Fin n} (hii : A i i = 0) :
    ∀ j : Fin n, A i j = 0 := by
  have hqf : qf A (Pi.single i 1) = 0 := by rw [qf_basis, hii]
  have hmul : A.mulVec (Pi.single i 1) = 0 := (zero_qf_iff_mulVec_zero hA _).mp hqf
  intro j
  have hj := congr_fun hmul j
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hj
  rw [Finset.sum_eq_single i] at hj
  · simp only [Pi.single_eq_same, mul_one] at hj
    rw [hA.1 i j]
    exact hj
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

omit [IsStrictOrderedRing K] in
/-- Congruence `Qᵀ * A * Q` preserves `AlgPSD` for any matrix `Q : Matrix (Fin n) (Fin m) K`. -/
lemma AlgPSD.congruence {n m : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : AlgPSD A)
    (Q : Matrix (Fin n) (Fin m) K) :
    AlgPSD (Qᵀ * A * Q) := by
  constructor
  · intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    calc
      ∑ k : Fin n, (∑ l : Fin n, Q l i * A l k) * Q k j
          = ∑ k : Fin n, ∑ l : Fin n, Q l i * A l k * Q k j := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_mul ..
      _ = ∑ l : Fin n, ∑ k : Fin n, Q l i * A l k * Q k j := Finset.sum_comm
      _ = ∑ l : Fin n, (∑ k : Fin n, Q k j * A k l) * Q l i := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hA.1 l k]
            ring
  · intro x
    have hEq : qf (Qᵀ * A * Q) x = qf A (Q.mulVec x) := by
      unfold qf
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      calc
        ∑ i : Fin m, ∑ j : Fin m, x i * (∑ k : Fin n, (∑ l : Fin n, Q l i * A l k) * Q k j) * x j
            = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin n,
                (Q l i * x i) * A l k * (Q k j * x j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              simp only [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              ring
        _ = ∑ l : Fin n, ∑ k : Fin n, ∑ i : Fin m, ∑ j : Fin m,
              (Q l i * x i) * A l k * (Q k j * x j) := by
              calc
                ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin n,
                    (Q l i * x i) * A l k * (Q k j * x j)
                    = ∑ i : Fin m, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin n,
                        (Q l i * x i) * A l k * (Q k j * x j) := by
                      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ k : Fin n, ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin n,
                      (Q l i * x i) * A l k * (Q k j * x j) := Finset.sum_comm
                _ = ∑ k : Fin n, ∑ i : Fin m, ∑ l : Fin n, ∑ j : Fin m,
                      (Q l i * x i) * A l k * (Q k j * x j) := by
                      refine Finset.sum_congr rfl fun k _ =>
                        Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin m, ∑ j : Fin m,
                      (Q l i * x i) * A l k * (Q k j * x j) := by
                      refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
                _ = ∑ l : Fin n, ∑ k : Fin n, ∑ i : Fin m, ∑ j : Fin m,
                      (Q l i * x i) * A l k * (Q k j * x j) := Finset.sum_comm
        _ = ∑ l : Fin n, ∑ k : Fin n,
              (∑ i : Fin m, Q l i * x i) * A l k * (∑ j : Fin m, Q k j * x j) := by
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
              simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
    rw [hEq]
    exact hA.2 (Q.mulVec x)

omit [IsStrictOrderedRing K] in
/-- Principal submatrix `A.submatrix e e` preserves `AlgPSD` for *any* index map `e`
(injectivity is not required). -/
lemma AlgPSD.submatrix {n k : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : AlgPSD A)
    (e : Fin k → Fin n) :
    AlgPSD (A.submatrix e e) := by
  let Q : Matrix (Fin n) (Fin k) K := Matrix.of fun i j => if e j = i then 1 else 0
  have hQ : Qᵀ * A * Q = A.submatrix e e := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, Q, Matrix.of_apply]
    rw [Finset.sum_eq_single (e j)]
    · rw [Finset.sum_eq_single (e i)]
      · simp
      · intro l _ hl
        simp [hl.symm]
      · intro hi
        exact absurd (Finset.mem_univ (e i)) hi
    · intro r _ hr
      simp [hr.symm]
    · intro hj
      exact absurd (Finset.mem_univ (e j)) hj
  rw [← hQ]
  exact hA.congruence Q

/-- Helper: building a unit lower-triangular `(n + 1) x (n + 1)` matrix from a first-column
tail `c : Fin n → K` and a trailing `n x n` matrix `L_tail`. -/
private def consLower {n : ℕ} (c : Fin n → K) (Ltail : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cases (Fin.cases 1 fun _ => 0) fun i => Fin.cases (c i) fun j => Ltail i j)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma consLower_unitLower {n : ℕ} (c : Fin n → K) {Ltail : Matrix (Fin n) (Fin n) K}
    (hL : UnitLower Ltail) :
    UnitLower (consLower c Ltail) := by
  constructor
  · intro i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro i'
      exact hL.1 i'
  · intro i j
    refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
    · intro hij
      exact absurd hij (lt_irrefl _)
    · intro _ _
      rfl
    · intro i' hij
      exact absurd hij (Nat.not_lt_zero _)
    · intro j' i' hij
      exact hL.2 i' j' (Fin.succ_lt_succ_iff.mp hij)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma consLower_det {n : ℕ} (c : Fin n → K) (Ltail : Matrix (Fin n) (Fin n) K) :
    (consLower c Ltail).det = Ltail.det := by
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · have hsub : (consLower c Ltail).submatrix Fin.succ (Fin.succAbove 0) = Ltail := by
      ext i j
      simp [consLower]
    simp only [Fin.val_zero, pow_zero, one_mul, hsub]
    simp [consLower]
  · intro j _ hj
    obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj
    simp [consLower]
  · intro h0
    exact absurd (Finset.mem_univ 0) h0

/-- Helper: building a unit upper-triangular `(n + 1) x (n + 1)` matrix from a first-row
tail `r : Fin n → K` and a trailing `n x n` matrix `P_tail`. -/
private def consUpper {n : ℕ} (r : Fin n → K) (Ptail : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  (consLower r Ptailᵀ)ᵀ

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma consUpper_unitUpper {n : ℕ} (r : Fin n → K) {Ptail : Matrix (Fin n) (Fin n) K}
    (hP : UnitUpper Ptail) :
    UnitUpper (consUpper r Ptail) := by
  have hL : UnitLower Ptailᵀ := ⟨hP.1, fun i j hij => hP.2 j i hij⟩
  have hCL := consLower_unitLower r hL
  exact ⟨hCL.1, fun i j hij => hCL.2 j i hij⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma consUpper_det {n : ℕ} (r : Fin n → K) (Ptail : Matrix (Fin n) (Fin n) K) :
    (consUpper r Ptail).det = Ptail.det := by
  unfold consUpper
  rw [Matrix.det_transpose, consLower_det, Matrix.det_transpose]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Exact block multiplication identity for `consLower c Ltail * diagonal (Fin.cons a d) * (consLower c Ltail)ᵀ`. -/
private lemma consLower_mul_diag_mul_transpose {n : ℕ}
    (a : K) (c : Fin n → K) (d : Fin n → K) (Ltail : Matrix (Fin n) (Fin n) K) :
    let M := consLower c Ltail * Matrix.diagonal (Fin.cons a d) * (consLower c Ltail)ᵀ
    M 0 0 = a ∧
    (∀ i : Fin n, M i.succ 0 = c i * a) ∧
    (∀ j : Fin n, M 0 j.succ = a * c j) ∧
    (∀ i j : Fin n,
      M i.succ j.succ = c i * a * c j + (Ltail * Matrix.diagonal d * Ltailᵀ) i j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.mul_apply, Matrix.diagonal_apply, consLower, Fin.sum_univ_succ]
  · intro i
    simp [Matrix.mul_apply, Matrix.diagonal_apply, consLower, Fin.sum_univ_succ]
  · intro j
    simp [Matrix.mul_apply, Matrix.diagonal_apply, consLower, Fin.sum_univ_succ]
  · intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      consLower, Matrix.of_apply, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
      Fin.cons_zero, Fin.cons_succ]
    simp only [Fin.succ_ne_zero, ↓reduceIte, mul_zero, add_zero, Finset.sum_const_zero]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have h0k : (0 : Fin (n + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    simp only [h0k, ↓reduceIte, mul_zero, zero_add]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      simp [Fin.succ_inj, hl]
    · intro hk
      exact absurd (Finset.mem_univ k) hk

/-- Core Schur-complement step: if `A : Matrix (Fin (n + 1)) (Fin (n + 1)) K` is `AlgPSD`
with `a = A 0 0 > 0`, then its Schur complement `S i j = A i.succ j.succ - a⁻¹ * (b i * b j)`
is `AlgPSD`. -/
private lemma schur_complement_algPSD {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hA : AlgPSD A) (ha_pos : 0 < A 0 0) :
    let a := A 0 0
    let b : Fin n → K := fun i => A i.succ 0
    let S : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun i j => A i.succ j.succ - a⁻¹ * (b i * b j)
    AlgPSD S := by
  intro a b S
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  constructor
  · intro i j
    simp only [S, Matrix.of_apply, b]
    rw [hA.1 i.succ j.succ]
    ring
  · intro z
    set s : K := ∑ j : Fin n, b j * z j
    set x : Fin (n + 1) → K := Fin.cons (-a⁻¹ * s) z
    have hx_nn : 0 ≤ qf A x := hA.2 x
    have hqf_eq : qf S z = qf A x := by
      unfold qf
      rw [Fin.sum_univ_succ]
      simp only [Fin.sum_univ_succ, x, Fin.cons_zero, Fin.cons_succ]
      have h0j : ∀ j : Fin n, A 0 j.succ = b j := fun j => hA.1 0 j.succ
      have hrow0 :
          ∑ j : Fin n, (-a⁻¹ * s) * A 0 j.succ * z j = (-a⁻¹ * s) * s := by
        change ∑ j : Fin n, (-a⁻¹ * s) * A 0 j.succ * z j =
            (-a⁻¹ * s) * ∑ j : Fin n, b j * z j
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h0j j]
        ring
      have hcol0 :
          ∑ i : Fin n, z i * A i.succ 0 * (-a⁻¹ * s) = (-a⁻¹ * s) * s := by
        have : ∑ i : Fin n, z i * b i * (-a⁻¹ * s) = (∑ i : Fin n, b i * z i) * (-a⁻¹ * s) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        simpa [b, mul_comm, s] using this
      have hSchur :
          ∑ i : Fin n, ∑ j : Fin n, z i * S i j * z j =
          (∑ i : Fin n, ∑ j : Fin n, z i * A i.succ j.succ * z j) - a⁻¹ * (s * s) := by
        have houter :
            ∑ i : Fin n, ∑ j : Fin n, z i * (a⁻¹ * (b i * b j)) * z j = a⁻¹ * (s * s) := by
          calc
            ∑ i : Fin n, ∑ j : Fin n, z i * (a⁻¹ * (b i * b j)) * z j
                = a⁻¹ * ∑ i : Fin n, (b i * z i) * (∑ j : Fin n, b j * z j) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  ring
            _ = a⁻¹ * (s * s) := by
                  rw [← Finset.sum_mul]
        calc
          ∑ i : Fin n, ∑ j : Fin n, z i * S i j * z j
              = ∑ i : Fin n, ∑ j : Fin n,
                  (z i * A i.succ j.succ * z j - z i * (a⁻¹ * (b i * b j)) * z j) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                simp only [S, Matrix.of_apply]
                ring
          _ = (∑ i : Fin n, ∑ j : Fin n, z i * A i.succ j.succ * z j) -
                ∑ i : Fin n, ∑ j : Fin n, z i * (a⁻¹ * (b i * b j)) * z j := by
                simp only [Finset.sum_sub_distrib]
          _ = (∑ i : Fin n, ∑ j : Fin n, z i * A i.succ j.succ * z j) - a⁻¹ * (s * s) := by
                rw [houter]
      rw [hSchur, hrow0]
      have htail :
          ∑ i : Fin n,
            (z i * A i.succ 0 * (-a⁻¹ * s) + ∑ j : Fin n, z i * A i.succ j.succ * z j) =
          (-a⁻¹ * s) * s + ∑ i : Fin n, ∑ j : Fin n, z i * A i.succ j.succ * z j := by
        rw [Finset.sum_add_distrib, hcol0]
      rw [htail]
      have hcancel : (-a⁻¹ * s) * a * (-a⁻¹ * s) + (-a⁻¹ * s) * s + (-a⁻¹ * s) * s =
          -(a⁻¹ * (s * s)) := by
        field_simp [ha_ne]
        ring
      change _ = (-a⁻¹ * s) * a * (-a⁻¹ * s) + (-a⁻¹ * s) * s +
        ((-a⁻¹ * s) * s + ∑ i : Fin n, ∑ j : Fin n, z i * A i.succ j.succ * z j)
      linarith [hcancel]
    rw [hqf_eq]
    exact hx_nn

/-- **Theorem H4a (Direct Ordered-Field `L D L^T` Decomposition):**
Every symmetric PSD `n x n` matrix `A` over an arbitrary ordered field `K` admits
a unit lower-triangular factor `L` (`det L = 1`) and nonnegative diagonal `d : Fin n → K`
such that `A = L * Matrix.diagonal d * Lᵀ`. Zero pivots need no permutations and
no matrix inversions are used. -/
theorem exists_unitLower_ldl :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) K}, AlgPSD A →
      ∃ (L : Matrix (Fin n) (Fin n) K) (d : Fin n → K),
        UnitLower L ∧ L.det = 1 ∧ (∀ i, 0 ≤ d i) ∧
        A = L * Matrix.diagonal d * Lᵀ := by
  intro n
  induction n with
  | zero =>
    intro A _
    refine ⟨1, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, Matrix.det_one,
      fun i => i.elim0, ?_⟩
    ext i
    exact i.elim0
  | succ n ih =>
    intro A hA
    set a := A 0 0
    have ha_nn : 0 ≤ a := by
      have h0 := hA.2 (Pi.single 0 1)
      rwa [qf_basis] at h0
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · have ha_eq : A 0 0 = 0 := ha0.symm
      have hrow0 : ∀ j : Fin (n + 1), A 0 j = 0 := zero_diagonal_row hA ha_eq
      have hB_psd : AlgPSD (A.submatrix Fin.succ Fin.succ) := hA.submatrix Fin.succ
      rcases ih hB_psd with ⟨Ltail, dtail, hLtail, hdet_tail, hd_tail, hB_eq⟩
      refine ⟨consLower (fun _ => 0) Ltail, Fin.cons 0 dtail,
        consLower_unitLower _ hLtail, by rw [consLower_det, hdet_tail], ?_, ?_⟩
      · intro i
        exact Fin.cases le_rfl hd_tail i
      · have hM := consLower_mul_diag_mul_transpose (0 : K) (fun _ => 0) dtail Ltail
        ext i j
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · rw [hM.1, ha_eq]
        · intro j'
          rw [hM.2.2.1 j', zero_mul, hrow0 j'.succ]
        · intro i'
          rw [hM.2.1 i', mul_zero, hA.1 i'.succ 0, hrow0 i'.succ]
        · intro j' i'
          rw [hM.2.2.2 i' j', mul_zero, zero_add]
          exact congr_fun (congr_fun hB_eq i') j'
    · set b : Fin n → K := fun i => A i.succ 0
      set S : Matrix (Fin n) (Fin n) K :=
        Matrix.of fun i j => A i.succ j.succ - a⁻¹ * (b i * b j)
      have hS_psd : AlgPSD S := schur_complement_algPSD hA ha_pos
      rcases ih hS_psd with ⟨Ltail, dtail, hLtail, hdet_tail, hd_tail, hS_eq⟩
      set c : Fin n → K := fun i => a⁻¹ * b i
      refine ⟨consLower c Ltail, Fin.cons a dtail,
        consLower_unitLower c hLtail, by rw [consLower_det, hdet_tail], ?_, ?_⟩
      · intro i
        exact Fin.cases ha_nn hd_tail i
      · have hM := consLower_mul_diag_mul_transpose a c dtail Ltail
        have ha_ne : a ≠ 0 := ne_of_gt ha_pos
        ext i j
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · exact hM.1.symm
        · intro j'
          rw [hM.2.2.1 j']
          dsimp only [c, b]
          rw [hA.1 0 j'.succ]
          field_simp [ha_ne]
        · intro i'
          rw [hM.2.1 i']
          dsimp only [c, b]
          field_simp [ha_ne]
        · intro j' i'
          rw [hM.2.2.2 i' j', ← hS_eq]
          simp only [S, Matrix.of_apply, c, b]
          field_simp [ha_ne]
          ring

/-- **Weighted Rank-One Decomposition over an Ordered Field (zero square roots):**
`A i j = ∑ k, d k * V k i * V k j` with `d k ≥ 0`. -/
theorem exists_weighted_rankOne {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : AlgPSD A) :
    ∃ (d : Fin n → K) (V : Fin n → Fin n → K),
      (∀ k, 0 ≤ d k) ∧
      ∀ i j, A i j = ∑ k : Fin n, d k * V k i * V k j := by
  rcases exists_unitLower_ldl hA with ⟨L, d, _, _, hd, hLDL⟩
  refine ⟨d, fun k i => L i k, hd, fun i j => ?_⟩
  rw [hLDL]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte]; ring
  · intro l _ hl; simp [hl]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- **Dual Unit-Upper Congruence Form:** `Pᵀ * A * P = Matrix.diagonal d` with
unit upper-triangular `P` (`det P = 1`) and `d i ≥ 0`. -/
theorem exists_unitUpper_congruence_diagonal :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) K}, AlgPSD A →
      ∃ (P : Matrix (Fin n) (Fin n) K) (d : Fin n → K),
        UnitUpper P ∧ P.det = 1 ∧ (∀ i, 0 ≤ d i) ∧
        Pᵀ * A * P = Matrix.diagonal d := by
  intro n
  induction n with
  | zero =>
    intro A _
    refine ⟨1, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, Matrix.det_one,
      fun i => i.elim0, ?_⟩
    ext i
    exact i.elim0
  | succ n ih =>
    intro A hA
    set a := A 0 0
    have ha_nn : 0 ≤ a := by
      have h0 := hA.2 (Pi.single 0 1)
      rwa [qf_basis] at h0
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · have ha_eq : A 0 0 = 0 := ha0.symm
      have hrow0 : ∀ j : Fin (n + 1), A 0 j = 0 := zero_diagonal_row hA ha_eq
      have hB_psd : AlgPSD (A.submatrix Fin.succ Fin.succ) := hA.submatrix Fin.succ
      rcases ih hB_psd with ⟨Ptail, dtail, hPtail, hdet_tail, hd_tail, hB_eq⟩
      refine ⟨consUpper (fun _ => 0) Ptail, Fin.cons 0 dtail,
        consUpper_unitUpper _ hPtail, by rw [consUpper_det, hdet_tail], ?_, ?_⟩
      · intro i
        exact Fin.cases le_rfl hd_tail i
      · ext i j
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · simp [Matrix.mul_apply, Matrix.transpose_apply, consUpper, consLower,
            Fin.sum_univ_succ, ha_eq]
        · intro j'
          simp [Matrix.mul_apply, Matrix.transpose_apply,
            consUpper, consLower, Fin.sum_univ_succ, hrow0, (Fin.succ_ne_zero j').symm]
        · intro i'
          simp [Matrix.mul_apply, Matrix.transpose_apply,
            consUpper, consLower, Fin.sum_univ_succ, hA.1 _ 0, hrow0]
        · intro j' i'
          have hsub := congr_fun (congr_fun hB_eq i') j'
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
            Matrix.submatrix_apply, consUpper, consLower, Matrix.of_apply,
            Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Fin.cons_succ, Fin.succ_inj]
            at hsub ⊢
          simpa [hrow0, hA.1 _ 0] using hsub
    · set b : Fin n → K := fun i => A i.succ 0
      set S : Matrix (Fin n) (Fin n) K :=
        Matrix.of fun i j => A i.succ j.succ - a⁻¹ * (b i * b j)
      have hS_psd : AlgPSD S := schur_complement_algPSD hA ha_pos
      rcases ih hS_psd with ⟨Ptail, dtail, hPtail, hdet_tail, hd_tail, hS_eq⟩
      -- `P = P_0 * diag(1, Ptail)` has first row `(1, r)` where `r j = -a⁻¹ * ∑ k, b k * Ptail k j`
      set r : Fin n → K := fun j => -a⁻¹ * ∑ k : Fin n, b k * Ptail k j
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      refine ⟨consUpper r Ptail, Fin.cons a dtail,
        consUpper_unitUpper r hPtail, by rw [consUpper_det, hdet_tail], ?_, ?_⟩
      · intro i
        exact Fin.cases ha_nn hd_tail i
      · ext i j
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · simp [Matrix.mul_apply, Matrix.transpose_apply, consUpper, consLower,
            Fin.sum_univ_succ, a]
        · intro j'
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
            consUpper, consLower, Matrix.of_apply, Fin.sum_univ_succ, Fin.cases_zero,
            Fin.cases_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
          simp only [zero_mul, Finset.sum_const_zero, add_zero, one_mul]
          have h0k : ∀ k : Fin n, A 0 k.succ = b k := fun k => hA.1 0 k.succ
          simp only [h0k]
          dsimp only [r]
          change a * (-a⁻¹ * ∑ k : Fin n, b k * Ptail k j') + ∑ k : Fin n, b k * Ptail k j' = 0
          field_simp [ha_ne]
          ring
        · intro i'
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
            consUpper, consLower, Matrix.of_apply, Fin.sum_univ_succ, Fin.cases_zero,
            Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte]
          simp only [mul_zero, Finset.sum_const_zero, add_zero, mul_one]
          have hk0 : ∀ k : Fin n, A k.succ 0 = b k := fun _ => rfl
          simp only [hk0]
          dsimp only [r]
          have hcomm : ∑ k : Fin n, Ptail k i' * b k = ∑ k : Fin n, b k * Ptail k i' :=
            Finset.sum_congr rfl fun k _ => mul_comm _ _
          rw [hcomm]
          change (-a⁻¹ * ∑ k : Fin n, b k * Ptail k i') * a + ∑ k : Fin n, b k * Ptail k i' = 0
          field_simp [ha_ne]
          ring
        · intro j' i'
          have hsub := congr_fun (congr_fun hS_eq i') j'
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
            consUpper, consLower, Matrix.of_apply, Fin.sum_univ_succ, Fin.cases_zero,
            Fin.cases_succ, Fin.cons_succ, Fin.succ_inj] at hsub ⊢
          have h0k : ∀ k : Fin n, A 0 k.succ = b k := fun k => hA.1 0 k.succ
          have hk0 : ∀ k : Fin n, A k.succ 0 = b k := fun _ => rfl
          set si : K := ∑ k : Fin n, b k * Ptail k i'
          set sj : K := ∑ k : Fin n, b k * Ptail k j'
          have h1 : r i' * a + ∑ k : Fin n, Ptail k i' * A k.succ 0 = 0 := by
            simp only [hk0]
            have hcomm : ∑ k : Fin n, Ptail k i' * b k = si :=
              Finset.sum_congr rfl fun k _ => mul_comm _ _
            rw [hcomm]
            dsimp only [r]
            field_simp [ha_ne]
            ring
          have h2 :
              ∑ k : Fin n, (r i' * A 0 k.succ + ∑ l : Fin n, Ptail l i' * A l.succ k.succ) *
                Ptail k j' =
              ∑ k : Fin n, (∑ l : Fin n, Ptail l i' * S l k) * Ptail k j' := by
            have hleft :
                ∑ k : Fin n, r i' * A 0 k.succ * Ptail k j' = -a⁻¹ * (si * sj) := by
              have hstep : ∑ k : Fin n, r i' * A 0 k.succ * Ptail k j' =
                  r i' * ∑ k : Fin n, b k * Ptail k j' := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [h0k k]
                ring
              rw [hstep]
              dsimp only [r, si, sj]
              ring
            have hS_expand :
                ∑ k : Fin n, (∑ l : Fin n, Ptail l i' * S l k) * Ptail k j' =
                (∑ k : Fin n, (∑ l : Fin n, Ptail l i' * A l.succ k.succ) * Ptail k j') -
                  a⁻¹ * (si * sj) := by
              have hrank :
                  ∑ k : Fin n, (∑ l : Fin n, Ptail l i' * (a⁻¹ * (b l * b k))) * Ptail k j' =
                  a⁻¹ * (si * sj) := by
                calc
                  ∑ k : Fin n, (∑ l : Fin n, Ptail l i' * (a⁻¹ * (b l * b k))) * Ptail k j'
                      = a⁻¹ * ((∑ l : Fin n, b l * Ptail l i') * (∑ k : Fin n, b k * Ptail k j')) := by
                        simp only [Finset.sum_mul, Finset.mul_sum]
                        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
                        ring
                  _ = a⁻¹ * (si * sj) := rfl
              calc
                ∑ k : Fin n, (∑ l : Fin n, Ptail l i' * S l k) * Ptail k j'
                    = ∑ k : Fin n,
                        ((∑ l : Fin n, Ptail l i' * A l.succ k.succ) * Ptail k j' -
                         (∑ l : Fin n, Ptail l i' * (a⁻¹ * (b l * b k))) * Ptail k j') := by
                      refine Finset.sum_congr rfl fun k _ => ?_
                      have : ∑ l : Fin n, Ptail l i' * S l k =
                          (∑ l : Fin n, Ptail l i' * A l.succ k.succ) -
                          ∑ l : Fin n, Ptail l i' * (a⁻¹ * (b l * b k)) := by
                        rw [← Finset.sum_sub_distrib]
                        refine Finset.sum_congr rfl fun l _ => ?_
                        simp only [S, Matrix.of_apply]
                        ring
                      rw [this, sub_mul]
                _ = (∑ k : Fin n, (∑ l : Fin n, Ptail l i' * A l.succ k.succ) * Ptail k j') -
                      ∑ k : Fin n, (∑ l : Fin n, Ptail l i' * (a⁻¹ * (b l * b k))) * Ptail k j' := by
                      rw [Finset.sum_sub_distrib]
                _ = _ := by rw [hrank]
            rw [hS_expand]
            have hsplit :
                ∑ k : Fin n, (r i' * A 0 k.succ + ∑ l : Fin n, Ptail l i' * A l.succ k.succ) *
                  Ptail k j' =
                (∑ k : Fin n, r i' * A 0 k.succ * Ptail k j') +
                ∑ k : Fin n, (∑ l : Fin n, Ptail l i' * A l.succ k.succ) * Ptail k j' := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              ring
            rw [hsplit, hleft]
            ring
          change (r i' * a + ∑ k : Fin n, Ptail k i' * A k.succ 0) * r j' + _ = _
          rw [h1, zero_mul, zero_add, h2, hsub]

/-- **Payoff 1 (`det A ≥ 0` for all `n`):** Purely algebraic determinant nonnegativity
over any ordered field. -/
theorem det_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : AlgPSD A) :
    0 ≤ A.det := by
  rcases exists_unitLower_ldl hA with ⟨L, d, _, hLdet, hd, hLDL⟩
  rw [hLDL, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hLdet, one_mul, mul_one,
    Matrix.det_diagonal]
  exact Finset.prod_nonneg fun i _ => hd i

/-- **Payoff 2 (`det A_I ≥ 0` for every principal submatrix, no injectivity needed):** -/
theorem principal_det_nonneg {n k : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : AlgPSD A)
    (e : Fin k → Fin n) :
    0 ≤ (A.submatrix e e).det :=
  det_nonneg (hA.submatrix e)

/-- **Payoff 2 Converse (Ordered-Field Sylvester / All-Principal-Minors Characterization):**
If `A` is symmetric and every injective principal submatrix has nonnegative determinant,
then `AlgPSD A`. -/
theorem algPSD_of_all_principal_minors_nonneg :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) K},
      (∀ i j, A i j = A j i) →
      (∀ (k : ℕ) (e : Fin k → Fin n), Function.Injective e → 0 ≤ (A.submatrix e e).det) →
      AlgPSD A := by
  intro n
  induction n with
  | zero =>
    intro A hsym _
    exact ⟨hsym, fun x => by simp [qf]⟩
  | succ n ih =>
    intro A hsym hmin
    have ha_nn : 0 ≤ A 0 0 := by
      have h1 := hmin 1 (fun _ => (0 : Fin (n + 1))) (fun a b _ => Subsingleton.elim a b)
      simpa [Matrix.det_fin_one] using h1
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · have ha_eq : A 0 0 = 0 := ha0.symm
      have hrow0 : ∀ j : Fin n, A 0 j.succ = 0 := by
        intro j
        let e : Fin 2 → Fin (n + 1) := ![0, j.succ]
        have he : Function.Injective e := by
          intro p q hpq
          fin_cases p <;> fin_cases q
          · rfl
          · exfalso; exact Fin.succ_ne_zero j hpq.symm
          · exfalso; exact Fin.succ_ne_zero j hpq
          · rfl
        have h2 := hmin 2 e he
        rw [Matrix.det_fin_two] at h2
        simp only [Matrix.submatrix_apply, e, Matrix.cons_val_zero, Matrix.cons_val_one,
          ha_eq, zero_mul, zero_sub] at h2
        rw [hsym j.succ 0] at h2
        have hsq : 0 ≤ A 0 j.succ ^ 2 := sq_nonneg _
        have hsq0 : A 0 j.succ ^ 2 = 0 := by nlinarith
        exact sq_eq_zero_iff.mp hsq0
      have hB_psd : AlgPSD (A.submatrix Fin.succ Fin.succ) := by
        refine ih (fun i j => hsym i.succ j.succ) fun k e he => ?_
        have hcomp : (A.submatrix Fin.succ Fin.succ).submatrix e e =
            A.submatrix (Fin.succ ∘ e) (Fin.succ ∘ e) := rfl
        rw [hcomp]
        exact hmin k (Fin.succ ∘ e) ((Fin.succ_injective n).comp he)
      refine ⟨hsym, fun x => ?_⟩
      have hqf : qf A x = qf (A.submatrix Fin.succ Fin.succ) (fun i => x i.succ) := by
        unfold qf
        rw [Fin.sum_univ_succ]
        simp only [Fin.sum_univ_succ, ha_eq, mul_zero, zero_mul, zero_add]
        have h1 : ∑ j : Fin n, x 0 * A 0 j.succ * x j.succ = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hrow0 j, mul_zero, zero_mul]
        have h2 : ∀ i : Fin n, x i.succ * A i.succ 0 * x 0 = 0 := fun i => by
          rw [hsym i.succ 0, hrow0 i, mul_zero, zero_mul]
        simp [h1, h2]
      rw [hqf]
      exact hB_psd.2 _
    · set a := A 0 0
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      set b : Fin n → K := fun i => A i.succ 0
      set S : Matrix (Fin n) (Fin n) K :=
        Matrix.of fun i j => A i.succ j.succ - a⁻¹ * (b i * b j)
      have hS_sym : ∀ i j, S i j = S j i := by
        intro i j
        simp only [S, Matrix.of_apply, b]
        rw [hsym i.succ j.succ]
        ring
      have hS_min : ∀ (k : ℕ) (e : Fin k → Fin n), Function.Injective e →
          0 ≤ (S.submatrix e e).det := by
        intro k e he
        let e' : Fin (k + 1) → Fin (n + 1) := Fin.cases 0 fun i => (e i).succ
        have he' : Function.Injective e' := by
          intro p q
          refine Fin.cases ?_ ?_ p <;> refine Fin.cases ?_ ?_ q
          · intro _; rfl
          · intro q' hpq; exfalso; exact Fin.succ_ne_zero (e q') hpq.symm
          · intro p' hpq; exfalso; exact Fin.succ_ne_zero (e p') hpq
          · intro p' q' hpq'
            exact congr_arg Fin.succ (he (Fin.succ_injective n hpq'))
        have hdet_ext : 0 ≤ (A.submatrix e' e').det := hmin (k + 1) e' he'
        -- Factor `A.submatrix e' e' = L0 * blockDiag(a, S.submatrix e e) * L0ᵀ` with `det L0 = 1`.
        let L0 : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
          consLower (fun i => a⁻¹ * b (e i)) 1
        let Dblock : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
          Matrix.of (Fin.cases (Fin.cases a fun _ => 0)
            fun i => Fin.cases 0 fun j => (S.submatrix e e) i j)
        have hfac : A.submatrix e' e' = L0 * Dblock * L0ᵀ := by
          ext i j
          refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
          · simp [L0, Dblock, consLower, e', Matrix.mul_apply, Matrix.transpose_apply,
              Fin.sum_univ_succ, a]
          · intro j'
            simp only [L0, Dblock, consLower, e', Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.submatrix_apply, Matrix.of_apply, Fin.sum_univ_succ, Fin.cases_zero,
              Fin.cases_succ, zero_mul, add_zero, Finset.sum_const_zero, one_mul]
            rw [hsym 0 (e j').succ]
            dsimp only [b]
            field_simp [ha_ne]
          · intro i'
            simp only [L0, Dblock, consLower, e', Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.submatrix_apply, Matrix.of_apply, Fin.sum_univ_succ, Fin.cases_zero,
              Fin.cases_succ, mul_zero, add_zero, Finset.sum_const_zero, mul_one]
            dsimp only [b]
            field_simp [ha_ne]
          · intro j' i'
            simp only [L0, Dblock, consLower, e', Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.submatrix_apply, Matrix.of_apply, Fin.sum_univ_succ, Fin.cases_zero,
              Fin.cases_succ, mul_zero, zero_add]
            have hsum_id :
                ∑ k1 : Fin k, (∑ k2 : Fin k, (1 : Matrix (Fin k) (Fin k) K) i' k2 *
                  S (e k2) (e k1)) * (1 : Matrix (Fin k) (Fin k) K) j' k1 =
                S (e i') (e j') := by
              rw [Finset.sum_eq_single j']
              · rw [Finset.sum_eq_single i']
                · simp
                · intro l _ hl; simp [hl.symm]
                · intro hi; exact absurd (Finset.mem_univ i') hi
              · intro l _ hl; simp [hl.symm]
              · intro hj; exact absurd (Finset.mem_univ j') hj
            rw [hsum_id]
            simp only [S, Matrix.of_apply, b, Finset.sum_const_zero, add_zero]
            field_simp [ha_ne]
            ring
        have hdetL0 : L0.det = 1 := by
          dsimp only [L0]
          rw [consLower_det, Matrix.det_one]
        have hdetD : Dblock.det = a * (S.submatrix e e).det := by
          rw [Matrix.det_succ_row_zero]
          rw [Finset.sum_eq_single (0 : Fin (k + 1))]
          · have hsub : Dblock.submatrix Fin.succ (Fin.succAbove 0) = S.submatrix e e := by
              ext i j
              simp [Dblock]
            simp only [Fin.val_zero, pow_zero, one_mul, hsub]
            simp [Dblock]
          · intro j _ hj
            obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj
            simp [Dblock]
          · intro h0
            exact absurd (Finset.mem_univ 0) h0
        rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetL0, one_mul, mul_one,
          hdetD] at hdet_ext
        exact nonneg_of_mul_nonneg_right hdet_ext ha_pos
      have hS_psd : AlgPSD S := ih hS_sym hS_min
      refine ⟨hsym, fun x => ?_⟩
      set z : Fin n → K := fun i => x i.succ
      set s : K := ∑ i : Fin n, b i * z i
      have hsplit : qf A x = a * (x 0 + a⁻¹ * s) ^ 2 + qf S z := by
        unfold qf
        rw [Fin.sum_univ_succ]
        simp only [Fin.sum_univ_succ]
        have h0j : ∀ j : Fin n, A 0 j.succ = b j := fun j => hsym 0 j.succ
        have hrow0 : ∑ j : Fin n, x 0 * A 0 j.succ * x j.succ = x 0 * s := by
          simp only [h0j, mul_assoc, ← Finset.mul_sum, z, s]
        have hcol0 : ∑ i : Fin n, x i.succ * A i.succ 0 * x 0 = x 0 * s := by
          have : ∑ i : Fin n, z i * b i * x 0 = x 0 * ∑ i : Fin n, b i * z i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          simpa [b, z, s] using this
        have hS_sum :
            ∑ i : Fin n, ∑ j : Fin n, z i * S i j * z j =
            (∑ i : Fin n, ∑ j : Fin n, x i.succ * A i.succ j.succ * x j.succ) -
              a⁻¹ * (s * s) := by
          have houter :
              ∑ i : Fin n, ∑ j : Fin n, z i * (a⁻¹ * (b i * b j)) * z j = a⁻¹ * (s * s) := by
            calc
              ∑ i : Fin n, ∑ j : Fin n, z i * (a⁻¹ * (b i * b j)) * z j
                  = a⁻¹ * ∑ i : Fin n, (b i * z i) * (∑ j : Fin n, b j * z j) := by
                    simp only [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                    ring
              _ = a⁻¹ * (s * s) := by rw [← Finset.sum_mul]
          calc
            ∑ i : Fin n, ∑ j : Fin n, z i * S i j * z j
                = ∑ i : Fin n, ∑ j : Fin n,
                    (z i * A i.succ j.succ * z j - z i * (a⁻¹ * (b i * b j)) * z j) := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                  simp only [S, Matrix.of_apply]
                  ring
            _ = (∑ i : Fin n, ∑ j : Fin n, z i * A i.succ j.succ * z j) -
                  ∑ i : Fin n, ∑ j : Fin n, z i * (a⁻¹ * (b i * b j)) * z j := by
                  simp only [Finset.sum_sub_distrib]
            _ = _ := by
                  rw [houter]
        rw [hrow0, Finset.sum_add_distrib, hcol0, hS_sum]
        have hsq : a * (x 0 + a⁻¹ * s) ^ 2 = x 0 * a * x 0 + 2 * x 0 * s + a⁻¹ * (s * s) := by
          field_simp [ha_ne]
          ring
        change x 0 * a * x 0 + x 0 * s + (x 0 * s + _) = _
        linarith [hsq]
      rw [hsplit]
      exact add_nonneg (mul_nonneg ha_nn (sq_nonneg _)) (hS_psd.2 z)

/-- **Payoff 3a (Fejér's Trace Duality over an Ordered Field):**
`AlgPSD S → AlgPSD A → 0 ≤ tr(S * A)`. -/
theorem trace_mul_nonneg {n : ℕ} {S A : Matrix (Fin n) (Fin n) K}
    (hS : AlgPSD S) (hA : AlgPSD A) :
    0 ≤ Matrix.trace (S * A) := by
  rcases exists_weighted_rankOne hS with ⟨d, V, hd, hV⟩
  have htr : Matrix.trace (S * A) = ∑ k : Fin n, d k * qf A (V k) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, qf]
    calc
      ∑ i : Fin n, ∑ j : Fin n, S i j * A j i
          = ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, d k * V k i * V k j) * A j i := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hV i j]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, d k * (V k i * A i j * V k j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hA.1 j i]
            ring
      _ = ∑ k : Fin n, d k * ∑ i : Fin n, ∑ j : Fin n, V k i * A i j * V k j := by
            conv_lhs =>
              arg 2; ext i
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Finset.mul_sum]
  rw [htr]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hd k) (hA.2 (V k))

/-- **Payoff 3b (Facial-Reduction Kernel Theorem over an Ordered Field):**
`AlgPSD S → AlgPSD A → (tr(S * A) = 0 ↔ S * A = 0)`. -/
theorem trace_mul_eq_zero_iff {n : ℕ} {S A : Matrix (Fin n) (Fin n) K}
    (hS : AlgPSD S) (hA : AlgPSD A) :
    Matrix.trace (S * A) = 0 ↔ S * A = 0 := by
  constructor
  · intro htr0
    rcases exists_weighted_rankOne hS with ⟨d, V, hd, hV⟩
    have htr : Matrix.trace (S * A) = ∑ k : Fin n, d k * qf A (V k) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, qf]
      calc
        ∑ i : Fin n, ∑ j : Fin n, S i j * A j i
            = ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, d k * V k i * V k j) * A j i := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hV i j]
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, d k * (V k i * A i j * V k j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hA.1 j i]
              ring
        _ = ∑ k : Fin n, d k * ∑ i : Fin n, ∑ j : Fin n, V k i * A i j * V k j := by
              conv_lhs =>
                arg 2; ext i
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [Finset.mul_sum]
    rw [htr] at htr0
    have hall0 : ∀ k : Fin n, d k * qf A (V k) = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hd j) (hA.2 (V j)))).mp htr0
        k (Finset.mem_univ k)
    have hAS : A * S = 0 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.zero_apply]
      calc
        ∑ l : Fin n, A i l * S l j
            = ∑ l : Fin n, A i l * ∑ k : Fin n, d k * V k l * V k j := by
              refine Finset.sum_congr rfl fun l _ => by rw [hV l j]
        _ = ∑ k : Fin n, (d k * A.mulVec (V k) i) * V k j := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ => ?_
              ring
        _ = 0 := by
              refine Finset.sum_eq_zero fun k _ => ?_
              rcases mul_eq_zero.mp (hall0 k) with hdk | hqf0
              · rw [hdk, zero_mul, zero_mul]
              · have hAv : A.mulVec (V k) = 0 := (zero_qf_iff_mulVec_zero hA (V k)).mp hqf0
                rw [hAv, Pi.zero_apply, mul_zero, zero_mul]
    calc
      S * A = Sᵀ * Aᵀ := by rw [hS.transpose_eq, hA.transpose_eq]
      _ = (A * S)ᵀ := (Matrix.transpose_mul A S).symm
      _ = 0 := by rw [hAS, Matrix.transpose_zero]
  · intro hSA0
    rw [hSA0, Matrix.trace_zero]

/-- **Payoff 4 (Schur / Hadamard Product Theorem over an Ordered Field):**
`AlgPSD S → AlgPSD A → AlgPSD (S ∘ A)`. Single-decomposition proof, zero eigenvalues. -/
theorem hadamard_psd {n : ℕ} {S A : Matrix (Fin n) (Fin n) K}
    (hS : AlgPSD S) (hA : AlgPSD A) :
    AlgPSD (Matrix.of fun i j => S i j * A i j) := by
  rcases exists_weighted_rankOne hS with ⟨d, V, hd, hV⟩
  constructor
  · intro i j
    simp only [Matrix.of_apply, hS.1 i j, hA.1 i j]
  · intro x
    have hqf_eq :
        qf (Matrix.of fun i j => S i j * A i j) x =
        ∑ k : Fin n, d k * qf A (fun i => V k i * x i) := by
      unfold qf
      calc
        ∑ i : Fin n, ∑ j : Fin n, x i * (S i j * A i j) * x j
            = ∑ i : Fin n, ∑ j : Fin n,
                x i * ((∑ k : Fin n, d k * V k i * V k j) * A i j) * x j := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hV i j]
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              d k * ((V k i * x i) * A i j * (V k j * x j)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              simp only [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              ring
        _ = ∑ k : Fin n, d k * ∑ i : Fin n, ∑ j : Fin n,
              (V k i * x i) * A i j * (V k j * x j) := by
              conv_lhs =>
                arg 2; ext i
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [Finset.mul_sum]
    rw [hqf_eq]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hd k) (hA.2 _)

end OrderedField

end Max.Arithmetic.OrderedFieldPSD
