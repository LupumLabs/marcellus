import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certified Integer Reduction, Adjugate Separation, and Arbitrary-Modulus Rank

Mechanizes:
1. `inhom_dp_gap_bound`: exact inhomogeneous Dujella-Petho distance bound with
   sharp factor `M`.
2. `hom_bezout_gap_bound`: homogeneous Bezout determinant lower bound requiring
   zero continued-fraction expansion.
3. `adjugate_lattice_separation`: pure-integer 3x3 adjugate shortest-vector
   bound paired with unreduced first-column and sublattice counterexamples.
4. `modular_right_inverse_det_ne_zero`: arbitrary-modulus (`m > 1`) rank proof.
-/

namespace Max.Hypotheses.Diophantine.IntegerLatticeReduction

open scoped BigOperators Matrix

set_option autoImplicit false

noncomputable section

/-- H6a: exact inhomogeneous Dujella-Petho distance lemma with sharp
factor `M` (not `2 M`). If `|q * kappa - p| <= E`, `dist(q * mu, Z) >= D`,
`G = D - M * E > 0`, and `0 <= m <= M`, then `|m * kappa + mu - n| >= G / q`
for every integer `n : ℤ`. -/
theorem inhom_dp_gap_bound {kappa mu E D M : ℝ} {q p m n : ℤ}
    (hq : 0 < q)
    (hm_lo : 0 ≤ m) (hm_hi : (m : ℝ) ≤ M)
    (happrox : |(q : ℝ) * kappa - (p : ℝ)| ≤ E)
    (hdist : ∀ k : ℤ, D ≤ |(q : ℝ) * mu - (k : ℝ)|) :
    (D - M * E) / (q : ℝ) ≤ |(m : ℝ) * kappa + mu - (n : ℝ)| := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
  have hD : D ≤ |(q : ℝ) * mu - ((q * n - m * p : ℤ) : ℝ)| := hdist (q * n - m * p)
  have hsplit :
      (q : ℝ) * mu - ((q * n - m * p : ℤ) : ℝ) =
      (q : ℝ) * ((m : ℝ) * kappa + mu - (n : ℝ)) - (m : ℝ) * ((q : ℝ) * kappa - (p : ℝ)) := by
    push_cast
    ring
  rw [hsplit] at hD
  have htri :
      |(q : ℝ) * ((m : ℝ) * kappa + mu - (n : ℝ)) - (m : ℝ) * ((q : ℝ) * kappa - (p : ℝ))| ≤
      |(q : ℝ) * ((m : ℝ) * kappa + mu - (n : ℝ))| + |(m : ℝ) * ((q : ℝ) * kappa - (p : ℝ))| :=
    abs_sub _ _
  have hterm1 :
      |(q : ℝ) * ((m : ℝ) * kappa + mu - (n : ℝ))| =
      (q : ℝ) * |(m : ℝ) * kappa + mu - (n : ℝ)| := by
    rw [abs_mul, abs_of_pos hqR]
  have hterm2 : |(m : ℝ) * ((q : ℝ) * kappa - (p : ℝ))| ≤ M * E := by
    rw [abs_mul, abs_of_nonneg hmR]
    exact mul_le_mul hm_hi happrox (abs_nonneg _) (le_trans hmR hm_hi)
  have hbound : D - M * E ≤ (q : ℝ) * |(m : ℝ) * kappa + mu - (n : ℝ)| := by
    linarith
  exact (div_le_iff₀ hqR).mpr (by linarith)

/-- H6b: homogeneous Bezout determinant lower bound requiring only
`u * p + v * q = 1` (zero continued-fraction expansion). -/
theorem hom_bezout_gap_bound {theta E M : ℝ} {p q u v a b : ℤ}
    (hbez : u * p + v * q = 1)
    (ha_lo : 1 ≤ a) (ha_hi : (a : ℝ) ≤ M) (hq_gt : a < q)
    (happrox : |(q : ℝ) * theta - (p : ℝ)| ≤ E) :
    (1 - M * E) / (q : ℝ) ≤ |(a : ℝ) * theta - (b : ℝ)| := by
  have hq_pos : 0 < q := lt_trans (lt_of_lt_of_le (by omega) ha_lo) hq_gt
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (le_trans (by omega : (0 : ℤ) ≤ 1) ha_lo)
  have hne : a * p - b * q ≠ 0 := by
    intro hzero
    have hqdvd : q ∣ a * p := ⟨b, by linarith⟩
    have hqdvd_a : q ∣ a := by
      have hid : a = u * (a * p) + (v * a) * q := by
        calc
          a = a * (u * p + v * q) := by rw [hbez, mul_one]
          _ = u * (a * p) + (v * a) * q := by ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right hqdvd u) (dvd_mul_left q (v * a))
    have ha_pos : 0 < a := by omega
    have hq_le_a : q ≤ a := Int.le_of_dvd ha_pos hqdvd_a
    omega
  have habs_ge1 : (1 : ℝ) ≤ |((a * p - b * q : ℤ) : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |a * p - b * q| := Int.one_le_abs hne
    exact_mod_cast h1
  have hsplit :
      ((a * p - b * q : ℤ) : ℝ) =
      (q : ℝ) * ((a : ℝ) * theta - (b : ℝ)) - (a : ℝ) * ((q : ℝ) * theta - (p : ℝ)) := by
    push_cast
    ring
  rw [hsplit] at habs_ge1
  have htri :
      |(q : ℝ) * ((a : ℝ) * theta - (b : ℝ)) - (a : ℝ) * ((q : ℝ) * theta - (p : ℝ))| ≤
      |(q : ℝ) * ((a : ℝ) * theta - (b : ℝ))| + |(a : ℝ) * ((q : ℝ) * theta - (p : ℝ))| :=
    abs_sub _ _
  have hterm1 : |(q : ℝ) * ((a : ℝ) * theta - (b : ℝ))| = (q : ℝ) * |(a : ℝ) * theta - (b : ℝ)| := by
    rw [abs_mul, abs_of_pos hqR]
  have hterm2 : |(a : ℝ) * ((q : ℝ) * theta - (p : ℝ))| ≤ M * E := by
    rw [abs_mul, abs_of_nonneg haR]
    exact mul_le_mul ha_hi happrox (abs_nonneg _) (le_trans haR ha_hi)
  have hbound : 1 - M * E ≤ (q : ℝ) * |(a : ℝ) * theta - (b : ℝ)| := by linarith
  exact (div_le_iff₀ hqR).mpr (by linarith)

/-- Infinity norm of an integer vector `v : Fin 3 → ℤ`. -/
def vecInfNorm3 (v : Fin 3 → ℤ) : ℤ :=
  max (|v 0|) (max (|v 1|) (|v 2|))

lemma abs_entry_le_vecInfNorm3 (v : Fin 3 → ℤ) (i : Fin 3) :
    |v i| ≤ vecInfNorm3 v := by
  unfold vecInfNorm3
  fin_cases i
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- Infinity operator norm `max_i sum_j |M_{ij}|` of a 3x3 integer matrix. -/
def matInfNorm3 (M : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  max (∑ j : Fin 3, |M 0 j|) (max (∑ j : Fin 3, |M 1 j|) (∑ j : Fin 3, |M 2 j|))

lemma row_l1_le_matInfNorm3 (M : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 3) :
    ∑ j : Fin 3, |M i j| ≤ matInfNorm3 M := by
  unfold matInfNorm3
  fin_cases i
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- H6c: pure-integer adjugate lattice separation theorem!
If `T * V = 1` (unimodular basis change), `R = L * T`, and `det R ≠ 0`, then EVERY
nonzero integer vector `z : Fin 3 → ℤ` satisfies `|det R| <= matInfNorm3 (adjugate R) * ‖L z‖_∞`.
Zero `ZLattice`, zero Gram-Schmidt, zero `Complex`! -/
theorem adjugate_lattice_separation
    {L T V R : Matrix (Fin 3) (Fin 3) ℤ}
    (hTV : T * V = 1)
    (hR : R = L * T)
    (hdet : R.det ≠ 0)
    {z : Fin 3 → ℤ} (hz : z ≠ 0) :
    |R.det| ≤ matInfNorm3 (Matrix.adjugate R) * vecInfNorm3 (L.mulVec z) := by
  set y : Fin 3 → ℤ := V.mulVec z
  have hTy : T.mulVec y = z := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, hTV, Matrix.one_mulVec]
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hz
    rw [← hTy, hy0, Matrix.mulVec_zero]
  have hRy : R.mulVec y = L.mulVec z := by
    rw [hR, ← Matrix.mulVec_mulVec, hTy]
  have hexists : ∃ i : Fin 3, y i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hy_ne (funext hall)
  rcases hexists with ⟨i, hi⟩
  have hadj_mul : (Matrix.adjugate R).mulVec (R.mulVec y) = R.det • y := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcoord : (Matrix.adjugate R).mulVec (L.mulVec z) i = R.det * y i := by
    rw [← hRy, hadj_mul]
    simp
  have h1_le_yi : (1 : ℤ) ≤ |y i| := Int.one_le_abs hi
  have hdet_le : |R.det| ≤ |R.det * y i| := by
    rw [abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) h1_le_yi
  have hrow_bound :
      |(Matrix.adjugate R).mulVec (L.mulVec z) i| ≤
      (∑ j : Fin 3, |Matrix.adjugate R i j|) * vecInfNorm3 (L.mulVec z) := by
    calc
      |(Matrix.adjugate R).mulVec (L.mulVec z) i|
          = |∑ j : Fin 3, Matrix.adjugate R i j * (L.mulVec z) j| := by
            simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : Fin 3, |Matrix.adjugate R i j * (L.mulVec z) j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 3, |Matrix.adjugate R i j| * |(L.mulVec z) j| := by
            refine Finset.sum_congr rfl (fun j _ => abs_mul _ _)
      _ ≤ ∑ j : Fin 3, |Matrix.adjugate R i j| * vecInfNorm3 (L.mulVec z) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            exact mul_le_mul_of_nonneg_left (abs_entry_le_vecInfNorm3 _ j) (abs_nonneg _)
      _ = (∑ j : Fin 3, |Matrix.adjugate R i j|) * vecInfNorm3 (L.mulVec z) := by
            rw [Finset.sum_mul]
  have hnorm_nn : 0 ≤ vecInfNorm3 (L.mulVec z) :=
    le_trans (abs_nonneg _) (abs_entry_le_vecInfNorm3 _ 0)
  have hrow_le_mat := row_l1_le_matInfNorm3 (Matrix.adjugate R) i
  have hstep :
      (∑ j : Fin 3, |Matrix.adjugate R i j|) * vecInfNorm3 (L.mulVec z) ≤
      matInfNorm3 (Matrix.adjugate R) * vecInfNorm3 (L.mulVec z) :=
    mul_le_mul_of_nonneg_right hrow_le_mat hnorm_nn
  have _ := hdet
  rw [hcoord] at hrow_bound
  exact le_trans hdet_le (le_trans hrow_bound hstep)

/-- H6c trap 1: unreduced first column norm fails to lower-bound the shortest vector:
`R = diag(100, 1, 1)` has `‖R e_0‖_∞ = 100` yet `‖R e_1‖_∞ = 1`. -/
theorem unreduced_first_col_trap :
    let R : Matrix (Fin 3) (Fin 3) ℤ := !![100, 0, 0; 0, 1, 0; 0, 0, 1]
    vecInfNorm3 (R.mulVec ![1, 0, 0]) = 100 ∧ vecInfNorm3 (R.mulVec ![0, 1, 0]) = 1 := by
  constructor <;>
    (simp [vecInfNorm3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])

/-- H6c trap 2: sublattice `T = diag(2, 1, 1)` has `det T = 2` and NO integer
right inverse `V` (`T * V = 1` is impossible), so certifying `R = L * T` without
`T * V = 1` would unsoundly inflate the shortest-vector bound on `L`. -/
theorem sublattice_trap_no_right_inverse :
    let T : Matrix (Fin 3) (Fin 3) ℤ := !![2, 0, 0; 0, 1, 0; 0, 0, 1]
    ∀ V : Matrix (Fin 3) (Fin 3) ℤ, T * V ≠ 1 := by
  intro T V hTV
  have h00 := congr_fun (congr_fun hTV 0) 0
  simp [T, Matrix.mul_apply, Fin.sum_univ_three] at h00
  omega

/-- H6d: arbitrary-modulus right-inverse rank theorem (`m > 1`, prime
or composite!). If `(A mod m) * (V mod m) = I` over `ZMod m`, then `det A ≠ 0` over `ℤ`. -/
theorem modular_right_inverse_det_ne_zero {n m : ℕ} (hm : 1 < m)
    {A V : Matrix (Fin n) (Fin n) ℤ}
    (hinv : A.map (Int.castRingHom (ZMod m)) * V.map (Int.castRingHom (ZMod m)) = 1) :
    A.det ≠ 0 := by
  haveI : NeZero m := ⟨by omega⟩
  haveI : Nontrivial (ZMod m) := (ZMod.nontrivial_iff).mpr (by omega)
  intro hdet0
  have hdet_mul := congr_arg Matrix.det hinv
  rw [Matrix.det_mul, Matrix.det_one] at hdet_mul
  have hmap : (A.map (Int.castRingHom (ZMod m))).det = (0 : ZMod m) := by
    change ((Int.castRingHom (ZMod m)).mapMatrix A).det = (0 : ZMod m)
    rw [← RingHom.map_det, hdet0, map_zero]
  rw [hmap, zero_mul] at hdet_mul
  exact zero_ne_one hdet_mul

end

end Max.Hypotheses.Diophantine.IntegerLatticeReduction
