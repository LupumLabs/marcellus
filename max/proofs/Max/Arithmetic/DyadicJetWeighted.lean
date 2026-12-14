import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Ring

/-!
# Symmetric elimination after a weighted perturbation

After clearing a common denominator, the input relation is
M W = W (I + 2A) D with Wᵢᵢ = wⁱ. Eliminate the leading column directly.
No inverse of w or of a scalar pivot is required in the coefficient ring.
-/

namespace Max.Arithmetic.DyadicJetWeighted

open Matrix

set_option autoImplicit false

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The lower factor stays integral after conjugation by the geometric weights. -/
structure Lower (w : R) (L : Matrix (Fin n) (Fin n) R) : Prop where
  above : ∀ i j, i < j → L i j = 0
  diag : ∀ i, L i i = 1
  weight : ∀ i j, w ^ (i.val - j.val) ∣ L i j

private def extend (c : Fin n → R) (L : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun k => Fin.cases (c k) (L k) j) i

private theorem Lower.extend {w : R} {L : Matrix (Fin n) (Fin n) R}
    (lower : Lower w L) (c : Fin n → R) (div : ∀ i, w^(i.val+1) ∣ c i) :
    Lower w (DyadicJetWeighted.extend c L) := by
  constructor
  · intro i j lt
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [DyadicJetWeighted.extend] at *
    exact lower.above _ _ lt
  · intro i
    cases i using Fin.cases <;> simp [DyadicJetWeighted.extend, lower.diag]
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [DyadicJetWeighted.extend, div, lower.weight]

private theorem reconstruct (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (sym : M.IsSymm) (a : R) (c : Fin n → R)
    (head : M 0 0 = a) (col : ∀ i, M i.succ 0 = c i * a)
    (L : Matrix (Fin n) (Fin n) R) (v : Fin n → R)
    (tail : ∀ i j : Fin n, M i.succ j.succ - c i * M 0 j.succ =
      (L * diagonal v * Lᵀ) i j) :
    M = extend c L * diagonal (Fin.cases a v) * (extend c L)ᵀ := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Matrix.mul_diagonal, transpose_apply, extend, of_apply,
      Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, one_mul, mul_one,
      Finset.sum_const_zero, add_zero]
  · exact head
  · rw [sym.apply, col, mul_comm]
  · exact col _
  rename_i i j
  have h := tail i j
  simp only [Matrix.mul_apply, transpose_apply, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [sym.apply j.succ 0, col] at h
  rw [← h]
  ring

/-- A weighted perturbation of the identity leaves every scalar pivot
unchanged up to a unit. The diagonal entries may even be zero. -/
theorem factor [IsDomain R] (units : ∀ x : R, IsUnit (1 + 2*x)) {w : R} (hw : w ≠ 0)
    (M A : Matrix (Fin n) (Fin n) R) (d : Fin n → R) (sym : M.IsSymm)
    (scaled : ∀ i j, w^j.val * M i j = w^i.val * ((if i = j then 1 else 0) + 2*A i j) * d j) :
    ∃ (L : Matrix (Fin n) (Fin n) R) (u : Fin n → Rˣ),
      Lower w L ∧ M = L * diagonal (fun i => (u i).val * d i) * Lᵀ := by
  induction n with
  | zero =>
    exact ⟨1, fun _ => 1, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩, by ext i; exact Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := units (A 0 0)
    let b (i : Fin n) := 2 * A i.succ 0 * a⁻¹.val
    let c (i : Fin n) := w^(i.val+1) * b i
    have head : M 0 0 = a.val * d 0 := by simpa [ha] using scaled 0 0
    have col (i : Fin n) : M i.succ 0 = c i * (a.val * d 0) := by
      simpa [c, b, mul_assoc] using scaled i.succ 0
    let S : Matrix (Fin n) (Fin n) R := Matrix.of fun i j =>
      M i.succ j.succ - c i * M 0 j.succ
    let B : Matrix (Fin n) (Fin n) R := Matrix.of fun i j =>
      A i.succ j.succ - b i * A 0 j.succ
    have symmetric : S.IsSymm := by
      ext i j
      simp only [S, of_apply, transpose_apply, sym.apply i.succ j.succ,
        sym.apply i.succ 0, sym.apply j.succ 0, col]
      ring
    have bound (i j : Fin n) :
        w^j.val * S i j = w^i.val * ((if i = j then 1 else 0) + 2*B i j) * d j.succ := by
      have top := scaled 0 j.succ
      simp only [Fin.val_zero, pow_zero, one_mul, if_neg (Fin.succ_ne_zero j).symm,
        zero_add] at top
      apply mul_left_cancel₀ hw
      simp only [S, of_apply]
      rw [← mul_assoc, ← pow_succ', mul_sub, mul_left_comm _ (c i),
        ← Fin.val_succ, top, scaled]
      simp only [B, of_apply, c, Fin.val_succ, pow_succ, Fin.succ_inj]
      ring
    obtain ⟨L, u, low, eq⟩ := ih S B (fun i => d i.succ) symmetric bound
    refine ⟨extend c L, Fin.cases a u, low.extend c (fun i => dvd_mul_right _ _), ?_⟩
    have split : (fun i => (Fin.cases (motive := fun _ => Rˣ) a u i).val * d i) =
        (Fin.cases (motive := fun _ => R) (a.val * d 0)
          (fun i => (u i).val * d i.succ) : Fin (n+1) → R) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [split]
    exact reconstruct M sym _ c head col L _ (fun i j => congrFun (congrFun eq i) j)


variable {w c : R} {L T : Matrix (Fin n) (Fin n) R}

/-- In the lower basis, multiplication by c + z satisfies this identity
after reversing the output rows of the truncated series. -/
def Shift (c : R) (L T : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j, (L * T) i j = c * L i j +
    if h : i.val+1 < n then L ⟨i.val+1, h⟩ j else 0

private theorem first_above (low : Lower w L) (shift : Shift c L T)
    (i j : Fin n) (lt : i < j) : T i j = if i.val+1 = j.val then 1 else 0 := by
  have eq := shift i j
  have prod : (L * T) i j = T i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i, low.diag, one_mul]
    · intro k _ ne
      rcases lt_or_gt_of_ne ne with small | large
      · rw [first_above low shift k j (small.trans lt), if_neg (by omega), mul_zero]
      rw [low.above _ _ large, zero_mul]
    simp
  rw [prod, low.above _ _ lt, mul_zero, zero_add, dif_pos (by omega)] at eq
  rw [eq]
  split
  next e =>
    have same : (⟨i.val+1, by omega⟩ : Fin n) = j := Fin.ext e
    rw [same, low.diag]
  exact low.above _ _ (by change i.val+1 < j.val; omega)
termination_by i.val

private theorem diag_shift (low : Lower w L) (shift : Shift c L T) (i : Fin n) :
    w ∣ T i i - c := by
  have extra : w ∣ (L*T) i i - T i i := by
    rw [Matrix.mul_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), low.diag,
      one_mul, add_sub_cancel_right]
    apply Finset.dvd_sum
    intro j hj
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with small | large
    · exact dvd_mul_of_dvd_left ((dvd_pow_self w (by omega : i.val - j.val ≠ 0)).trans
        (low.weight i j)) _
    rw [low.above _ _ large, zero_mul]
    exact dvd_zero _
  have head : w ∣ (L*T) i i - c := by
    rw [shift i i, low.diag, mul_one, add_sub_cancel_left]
    split
    next h => simpa using low.weight ⟨i.val+1, h⟩ i
    exact dvd_zero _
  simpa using dvd_sub head extra

/-- Symmetry determines the lower couplings from the unit superdiagonal.
Each diagonal multiplier keeps the prescribed residue modulo w. -/
theorem tridiagonal (low : Lower w L) (shift : Shift c L T) (d : Fin n → R)
    (sym : (T * diagonal d).IsSymm) :
    (∀ i, w ∣ T i i - c) ∧ ∀ i j, (T * diagonal d) i j =
      if i = j then T i i * d i
      else if i.val+1 = j.val then d j
      else if j.val+1 = i.val then d i else 0 := by
  refine ⟨diag_shift low shift, fun i j => ?_⟩
  rcases lt_trichotomy i j with lt | rfl | gt
  · rw [mul_diagonal, first_above low shift _ _ lt, if_neg lt.ne,
      if_neg (by omega : j.val+1 ≠ i.val)]
    split <;> simp
  · simp [mul_diagonal]
  rw [sym.apply j i, mul_diagonal, first_above low shift _ _ gt, if_neg gt.ne',
    if_neg (by omega : i.val+1 ≠ j.val)]
  split <;> simp

/-- Rows of the truncated multiplication matrix in reverse order. -/
def hankel (n : ℕ) (f : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i.val+j.val < n then f (n-1-(i.val+j.val)) else 0

/-- Left multiplication by c + z with the coefficient rows reversed. -/
def shifted (c : R) (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => c * M i j + if h : i.val+1 < n then M ⟨i.val+1, h⟩ j else 0

private theorem shifted_mul (c : R) (A B : Matrix (Fin n) (Fin n) R) :
    shifted c (A * B) = shifted c A * B := by
  ext i j
  simp only [shifted, of_apply, Matrix.mul_apply]
  by_cases h : i.val+1 < n
  · simp only [dif_pos h, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  simp only [dif_neg h, add_zero, Finset.mul_sum, mul_assoc]

theorem shifted_hankel (c : R) (f : ℕ → R) :
    shifted c (hankel n f) =
      hankel n (fun j => c * f j + if j = 0 then 0 else f (j-1)) := by
  ext i j
  simp only [shifted, hankel, of_apply]
  split_ifs <;> first | omega | rfl | simp only [mul_zero, add_zero] | skip
  congr 2
  omega

private theorem shifted_symm (c : R) (f : ℕ → R) :
    (shifted c (hankel n f)).IsSymm := by
  rw [shifted_hankel]
  ext i j
  simp only [transpose_apply, hankel, of_apply, add_comm j.val i.val]

/-- The same integral basis that diagonalizes a reversed scalar block
turns multiplication by c + z into the symmetric tridiagonal coupling. -/
theorem hankel_shift (low : Lower w L) (d : Fin n → R) (f : ℕ → R) (c : R)
    (ldl : hankel n f = L * diagonal d * Lᵀ) :
    ∃ u : Fin n → R, (∀ i, w ∣ u i - c) ∧
      ∀ i j, (L⁻¹ * shifted c (hankel n f) * L⁻¹ᵀ) i j =
        if i = j then u i * d i
        else if i.val+1 = j.val then d j
        else if j.val+1 = i.val then d i else 0 := by
  have unit : IsUnit L.det := by
    rw [det_of_lowerTriangular L (fun i j lt => low.above i j lt)]
    simp [low.diag]
  let T := L⁻¹ * shifted c L
  have shift : Shift c L T := by
    intro i j
    rw [show L * T = shifted c L by
      unfold T
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ unit, Matrix.one_mul]]
    rfl
  have eq : L⁻¹ * shifted c (hankel n f) * L⁻¹ᵀ = T * diagonal d := by
    have cancel : Lᵀ * L⁻¹ᵀ = 1 := by
      rw [← transpose_mul, Matrix.nonsing_inv_mul _ unit, transpose_one]
    rw [ldl, shifted_mul, shifted_mul, Matrix.mul_assoc L⁻¹, Matrix.mul_assoc _ Lᵀ,
      cancel, Matrix.mul_one, ← Matrix.mul_assoc]
  have sym : (T * diagonal d).IsSymm := by
    rw [← eq]
    unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose,
      show (shifted c (hankel n f))ᵀ = _ from shifted_symm c f, Matrix.mul_assoc]
  obtain ⟨diag, chain⟩ := tridiagonal low shift d sym
  rw [eq]
  exact ⟨fun i => T i i, diag, chain⟩

end Max.Arithmetic.DyadicJetWeighted
