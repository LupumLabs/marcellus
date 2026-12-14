import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Irrational-Normal 4x4 LMI, Pure-Integer `M_min` Refutation, and Khachiyan-Dual Separation

Mechanizes the sharp separation results for LMI infeasibility certificates over
linearly ordered fields (zero `Complex`, zero spectral theorems, zero `Real`):

1. `irrational_normal_cone_no_nonzero_rational_psd`: the 2-parameter 4x4
   subspace `U = {S(t, x) = [[2t, x, 0, 0], [x, t, 0, 0], [0, 0, x, 2t], [0, 0, 2t, 2x]]}`
   satisfies `U ∩ S_+^4(ℚ) = {0}` (proved purely from the irrationality of `√2`).
2. `irrational_normal_no_rational_fr_exposure`: for `A(a, e, d, j) = P(a, e, d, j) - I_4`
   (`P ∈ U^⊥`), every rational PSD separator `Y ∈ U` with `⟨Y, -I_4⟩ ≥ 0` is zero,
   so NO rational facial-reduction exposure or chain exists.
3. `irrational_normal_algebraic_separator`: over any linearly ordered field `K`
   containing `α > 0` with `α^2 = 2`, `2 S(1, α) = u u^T + 2 α v v^T` is PSD and
   pairs with `A` to `-3(1 + α) < 0`.
4. `irrational_normal_mmin_integer_identity` and `irrational_normal_infeasible_via_mmin`
   **(original discovery extending):** proves the exact degree-2 pure-integer
   single-minor `M_min(A)` refutation
   `(2 d_1 - d_2)^2 + 2 (d_3 - 2 d_4)^2 + 8 m_{12} + 16 m_{34} + 12 d_1 + 6 d_2 + 12 d_3 + 24 d_4 = -27`,
   showing that pure-integer `M_min` strictly beats rational facial reduction already
   at `n = 4`.
5. `khachiyan_dual_exponential_ratio`: for the Khachiyan-dual chain `x_j * t ≥ x_{j+1}^2`
   with `x_q ≥ 2 t`, proves `x_1 ≥ 2^(2^(q - 1)) * t` over every linearly ordered field.
-/

namespace Max.Hypotheses.Lmi.IrrationalNormalAndMmin

open scoped BigOperators Matrix

set_option autoImplicit false

/-! ## Section 1: 4x4 Irrational-Normal LMI `U ∩ S_+^4(ℚ) = {0}` -/

/-- Quadratic form `v^T S(t, x) v` for the 4x4 irrational-normal pencil
`S(t, x) = [[2t, x, 0, 0], [x, t, 0, 0], [0, 0, x, 2t], [0, 0, 2t, 2x]]`. -/
def sQuad {R : Type*} [CommRing R] (t x : R) (v : Fin 4 → R) : R :=
  2 * t * v 0 ^ 2 + 2 * x * v 0 * v 1 + t * v 1 ^ 2 +
  x * v 2 ^ 2 + 4 * t * v 2 * v 3 + 2 * x * v 3 ^ 2

/-- Pure-`ℕ` irrationality of `√2`: no coprime `(p, q)` with `q > 0` satisfies `p^2 = 2 q^2`. -/
private lemma no_nat_sq_eq_two_mul_sq : ∀ p q : ℕ, 0 < q → p ^ 2 ≠ 2 * q ^ 2 := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro q hq heq
    have hp_even : 2 ∣ p := by
      have h2 : 2 ∣ p ^ 2 := ⟨q ^ 2, heq⟩
      exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    obtain ⟨p', rfl⟩ := hp_even
    have hq_sq : q ^ 2 = 2 * p' ^ 2 := by
      have : 4 * p' ^ 2 = 2 * q ^ 2 := by linarith
      omega
    have hq_even : 2 ∣ q := by
      have h2 : 2 ∣ q ^ 2 := ⟨p' ^ 2, hq_sq⟩
      exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    obtain ⟨q', rfl⟩ := hq_even
    have hp'_sq : p' ^ 2 = 2 * q' ^ 2 := by
      have : 4 * q' ^ 2 = 2 * p' ^ 2 := by linarith
      omega
    have hq'_pos : 0 < q' := by omega
    have hp'_lt : p' < 2 * p' := by
      have : 0 < p' := by nlinarith
      omega
    exact ih p' hp'_lt q' hq'_pos hp'_sq

private lemma no_rat_sq_eq_two (r : ℚ) : r ^ 2 ≠ 2 := by
  intro h
  have hnum : (r.num ^ 2 : ℤ) = 2 * (r.den : ℤ) ^ 2 := by
    have hq : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
    rw [← hq, div_pow] at h
    have hden_ne : ((r.den : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr r.den_nz)
    have hmul : ((r.num : ℚ) ^ 2) = 2 * ((r.den : ℚ) ^ 2) := (div_eq_iff hden_ne).mp h
    exact_mod_cast hmul
  have hnat : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
    have hcast : ((r.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * r.den ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, hnum]
    exact Int.ofNat.inj hcast
  exact no_nat_sq_eq_two_mul_sq r.num.natAbs r.den r.den_pos hnat

/-- ** H1b Rational Cone Collapse (`U ∩ S_+^4(ℚ) = {0}`):**
If `S(t, x)` is positive semidefinite over `ℚ`, then `t = 0` and `x = 0`. -/
theorem irrational_normal_cone_no_nonzero_rational_psd (t x : ℚ)
    (hpsd : ∀ v : Fin 4 → ℚ, 0 ≤ sQuad t x v) :
    t = 0 ∧ x = 0 := by
  have ht0 : 0 ≤ t := by
    have h := hpsd ![1, 0, 0, 0]
    simp only [sQuad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    linarith
  have hx0 : 0 ≤ x := by
    have h := hpsd ![0, 0, 1, 0]
    simp only [sQuad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    linarith
  by_cases ht_eq : t = 0
  · subst ht_eq
    have hx_le : x ≤ 0 := by
      have h := hpsd ![1, -1, 0, 0]
      simp only [sQuad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linarith
    exact ⟨rfl, le_antisymm hx_le hx0⟩
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
    have hx_ne : x ≠ 0 := by
      intro hx_eq
      subst hx_eq
      have h := hpsd ![0, 0, 1, -1]
      simp only [sQuad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linarith
    have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_ne)
    have h1 : 0 ≤ 2 * t * (2 * t ^ 2 - x ^ 2) := by
      have h := hpsd ![x, -2 * t, 0, 0]
      simp only [sQuad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linarith
    have h2 : 0 ≤ 2 * x * (x ^ 2 - 2 * t ^ 2) := by
      have h := hpsd ![0, 0, -2 * t, x]
      simp only [sQuad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linarith
    have hle : x ^ 2 ≤ 2 * t ^ 2 := by nlinarith
    have hge : 2 * t ^ 2 ≤ x ^ 2 := by nlinarith
    have heq : x ^ 2 = 2 * t ^ 2 := le_antisymm hle hge
    have hrat : (x / t) ^ 2 = 2 := by
      rw [div_pow, heq]
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht_eq
      field_simp [ht2]
    exact False.elim (no_rat_sq_eq_two (x / t) hrat)

/-- Matrix form `S(t, x) = [[2t, x, 0, 0], [x, t, 0, 0], [0, 0, x, 2t], [0, 0, 2t, 2x]]`. -/
def sMat {R : Type*} [CommRing R] (t x : R) : Matrix (Fin 4) (Fin 4) R :=
  ![![2 * t, x, 0, 0],
    ![x, t, 0, 0],
    ![0, 0, x, 2 * t],
    ![0, 0, 2 * t, 2 * x]]

/-- Full 8-parameter symmetric 4x4 affine pencil `A(a, e, d, j, b, c, f, g) = P - I_4`
from H1b (orthogonal complement of `U = {S(t, x)}` shifted by `-I_4`). -/
def irrPencil {R : Type*} [CommRing R] (a e d j b c f g : R) : Matrix (Fin 4) (Fin 4) R :=
  ![![a - 1, e, b, c],
    ![e, -2 * a - 4 * j - 1, f, g],
    ![b, f, -2 * e - 2 * d - 1, j],
    ![c, g, j, d - 1]]

/-- Linear (homogeneous) direction part `P(a, e, d, j, b, c, f, g)` of `irrPencil`. -/
def irrDir {R : Type*} [CommRing R] (a e d j b c f g : R) : Matrix (Fin 4) (Fin 4) R :=
  ![![a, e, b, c],
    ![e, -2 * a - 4 * j, f, g],
    ![b, f, -2 * e - 2 * d, j],
    ![c, g, j, d]]

/-- Frobenius inner product `⟨Y, M⟩ = ∑_{i, j} Y_{ij} M_{ij}` on 4x4 matrices. -/
def frob4 {R : Type*} [CommRing R] (Y M : Matrix (Fin 4) (Fin 4) R) : R :=
  ∑ i : Fin 4, ∑ j : Fin 4, Y i j * M i j

/-- **Exact Orthogonal-Complement Characterization (`U = (span irrDir)^⊥`):**
A symmetric 4x4 matrix `Y` over a field of characteristic zero is Frobenius-orthogonal
to every linear direction `irrDir a e d j b c f g` of `irrPencil` IF AND ONLY IF
`Y = sMat (Y 1 1) (Y 0 1)` (whose quadratic form is `sQuad (Y 1 1) (Y 0 1)`). -/
theorem symm_orthogonal_to_irrDir_iff {K : Type*} [Field K] [CharZero K]
    (Y : Matrix (Fin 4) (Fin 4) K) (hY : ∀ i j : Fin 4, Y j i = Y i j) :
    (∀ a e d j b c f g : K, frob4 Y (irrDir a e d j b c f g) = 0) ↔
      Y = sMat (Y 1 1) (Y 0 1) := by
  have hsym := hY
  constructor
  · intro horth
    have ha := horth 1 0 0 0 0 0 0 0
    have he := horth 0 1 0 0 0 0 0 0
    have hd := horth 0 0 1 0 0 0 0 0
    have hj := horth 0 0 0 1 0 0 0 0
    have hb := horth 0 0 0 0 1 0 0 0
    have hc := horth 0 0 0 0 0 1 0 0
    have hf := horth 0 0 0 0 0 0 1 0
    have hg := horth 0 0 0 0 0 0 0 1
    simp only [frob4, irrDir, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, mul_one, add_zero, zero_add] at ha he hd hj hb hc hf hg
    have h2ne : (2 : K) ≠ 0 := two_ne_zero
    have h01 := hsym 0 1; have h02 := hsym 0 2; have h03 := hsym 0 3
    have h12 := hsym 1 2; have h13 := hsym 1 3; have h23 := hsym 2 3
    have hy00 : Y 0 0 = 2 * Y 1 1 := by linear_combination ha
    have hy22 : Y 2 2 = Y 0 1 := by
      apply mul_left_cancel₀ h2ne
      linear_combination -he + h01
    have hy33 : Y 3 3 = 2 * Y 0 1 := by linear_combination hd + 2 * hy22
    have hy23 : Y 2 3 = 2 * Y 1 1 := by
      apply mul_left_cancel₀ h2ne
      linear_combination hj - h23
    have hy02 : Y 0 2 = 0 := by
      apply mul_left_cancel₀ h2ne
      linear_combination hb - h02
    have hy03 : Y 0 3 = 0 := by
      apply mul_left_cancel₀ h2ne
      linear_combination hc - h03
    have hy12 : Y 1 2 = 0 := by
      apply mul_left_cancel₀ h2ne
      linear_combination hf - h12
    have hy13 : Y 1 3 = 0 := by
      apply mul_left_cancel₀ h2ne
      linear_combination hg - h13
    ext i j
    fin_cases i <;> fin_cases j
    · exact hy00
    · rfl
    · exact hy02
    · exact hy03
    · exact h01
    · rfl
    · exact hy12
    · exact hy13
    · exact h02.trans hy02
    · exact h12.trans hy12
    · exact hy22
    · exact hy23
    · exact h03.trans hy03
    · exact h13.trans hy13
    · exact h23.trans hy23
    · exact hy33
  · rintro heq a e d j b c f g
    rw [heq]
    simp only [frob4, sMat, irrDir, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring

/-- **Exact Matrix-Level Absence of Rational Facial-Reduction Exposure for `irrPencil`:**
Every symmetric 4x4 rational PSD matrix `Y` orthogonal to all 8 linear direction
matrices of `irrPencil` is identically zero (`Y = 0`), proving NO rational
separator and NO nonterminal rational facial-reduction exposure exists for
`irrPencil`. -/
theorem irrational_normal_no_rational_fr_exposure
    (Y : Matrix (Fin 4) (Fin 4) ℚ) (hY : ∀ i j : Fin 4, Y j i = Y i j)
    (hpsd : ∀ v : Fin 4 → ℚ, 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, v i * Y i j * v j)
    (horth : ∀ a e d j b c f g : ℚ, frob4 Y (irrDir a e d j b c f g) = 0) :
    Y = 0 := by
  have hmat : Y = sMat (Y 1 1) (Y 0 1) := (symm_orthogonal_to_irrDir_iff Y hY).mp horth
  have hqpsd : ∀ v : Fin 4 → ℚ, 0 ≤ sQuad (Y 1 1) (Y 0 1) v := by
    intro v
    have hv := hpsd v
    rw [hmat] at hv
    have heq : ∑ i : Fin 4, ∑ j : Fin 4, v i * sMat (Y 1 1) (Y 0 1) i j * v j =
        sQuad (Y 1 1) (Y 0 1) v := by
      simp only [sQuad, sMat, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    linarith
  obtain ⟨ht, hx⟩ := irrational_normal_cone_no_nonzero_rational_psd (Y 1 1) (Y 0 1) hqpsd
  rw [hmat, ht, hx]
  ext i j
  fin_cases i <;> fin_cases j <;> change sMat (0 : ℚ) 0 _ _ = 0 <;> simp only [sMat] <;> norm_num

/-- **Degree-2 Algebraic Separator over `K[α]/(α^2 - 2)`:**
Over any linearly ordered field `K` containing `α > 0` with `α^2 = 2`:
1. `sMat 1 α` is PSD (`2 * sQuad 1 α v = (2 v_0 + α v_1)^2 + 2 α (v_2 + α v_3)^2 ≥ 0`),
2. for EVERY 8-tuple of pencil parameters `(a, e, d, j, b, c, f, g)`, the Frobenius
   pairing `⟨sMat 1 α, irrPencil a e d j b c f g⟩` equals `-3 (1 + α)` identically
   (so the doubled form `2 * sMat 1 α` pairs to `-6 (1 + α)`), and
3. `-3 (1 + α) < 0`, certifying strict LMI infeasibility of `irrPencil` over `ℚ(√2)`. -/
theorem irrational_normal_algebraic_separator
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : K} (hα_pos : 0 < α) (hα_sq : α ^ 2 = 2) :
    (∀ v : Fin 4 → K, 0 ≤ sQuad 1 α v) ∧
    (∀ a e d j b c f g : K, frob4 (sMat 1 α) (irrPencil a e d j b c f g) = -(3 * (1 + α))) ∧
    -(3 * (1 + α)) < 0 := by
  refine ⟨?_, ?_, by linarith⟩
  · intro v
    have h2 : 2 * sQuad 1 α v = (2 * v 0 + α * v 1) ^ 2 + 2 * α * (v 2 + α * v 3) ^ 2 := by
      unfold sQuad
      have hα3 : α ^ 3 = 2 * α := by calc α ^ 3 = α ^ 2 * α := by ring
        _ = 2 * α := by rw [hα_sq]
      linear_combination -(v 1 ^ 2) * hα_sq - (4 * v 2 * v 3) * hα_sq - (2 * v 3 ^ 2) * hα3
    have hnn : 0 ≤ 2 * sQuad 1 α v := by
      rw [h2]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
    linarith
  · intro a e d j b c f g
    simp only [frob4, sMat, irrPencil, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring

/-! ## Section 2: Original Discovery: Pure-Integer Degree-2 `M_min(A)` Refutation `= -27` -/

/-- The four diagonal entries `(d1, d2, d3, d4)` of `A(a, e, d, j) = P(a, e, d, j) - I_4`. -/
def irrDiag1 {R : Type*} [CommRing R] (a : R) : R := a - 1
def irrDiag2 {R : Type*} [CommRing R] (a j : R) : R := -2 * a - 4 * j - 1
def irrDiag3 {R : Type*} [CommRing R] (e d : R) : R := -2 * e - 2 * d - 1
def irrDiag4 {R : Type*} [CommRing R] (d : R) : R := d - 1

/-- **Pure-Integer Degree-2 Single-Minor `M_min(A)` Refutation Identity (Original Discovery):**
Over every commutative ring `R`, the explicit nonnegative combination of two
squares, two 2x2 principal minors (`m_{12} = d_1 d_2 - e^2`, `m_{34} = d_3 d_4 - j^2`),
and the four 1x1 principal minors (`d_1, d_2, d_3, d_4`) equals `-27` identically. -/
theorem irrational_normal_mmin_integer_identity {R : Type*} [CommRing R] (a e d j : R) :
    let d1 := irrDiag1 a
    let d2 := irrDiag2 a j
    let d3 := irrDiag3 e d
    let d4 := irrDiag4 d
    let m12 := d1 * d2 - e ^ 2
    let m34 := d3 * d4 - j ^ 2
    (2 * d1 - d2) ^ 2 + 2 * (d3 - 2 * d4) ^ 2 +
      8 * m12 + 16 * m34 + 12 * d1 + 6 * d2 + 12 * d3 + 24 * d4 = -27 := by
  dsimp only [irrDiag1, irrDiag2, irrDiag3, irrDiag4]
  ring

/-- **`M_min(irrPencil)` Over `ℤ` Strictly Beats Rational Facial Reduction at `n = 4`:**
Over EVERY linearly ordered field `K` (including `ℚ` and non-Archimedean ordered
fields), NO `(a, e, d, j, b, c, f, g)` makes `irrPencil a e d j b c f g` positive
semidefinite (its 1x1 and 2x2 diagonal-block principal minors cannot all be
nonnegative), proved directly from the pure-integer degree-2 `M_min` identity
`= -27 < 0` on the EXACT SAME 4x4 8-parameter pencil for which
`irrational_normal_no_rational_fr_exposure` proves zero rational FR exposures exist. -/
theorem irrational_normal_infeasible_via_mmin
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a e d j b c f g : K)
    (hpsd : ∀ v : Fin 4 → K,
      0 ≤ ∑ i : Fin 4, ∑ k : Fin 4, v i * irrPencil a e d j b c f g i k * v k) :
    False := by
  have hdiag : ∀ idx : Fin 4, 0 ≤ irrPencil a e d j b c f g idx idx := fun idx => by
    have h := hpsd (fun k => if k = idx then 1 else 0)
    have hsimp : ∑ i : Fin 4, ∑ k : Fin 4,
        (if i = idx then (1 : K) else 0) * irrPencil a e d j b c f g i k *
        (if k = idx then 1 else 0) = irrPencil a e d j b c f g idx idx := by
      rw [Finset.sum_eq_single idx]
      · rw [Finset.sum_eq_single idx]
        · simp
        · intro k _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ idx))
      · intro i _ hne; exact Finset.sum_eq_zero fun k _ => by simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ idx))
    linarith
  have hd1 : 0 ≤ irrDiag1 a := hdiag 0
  have hd2 : 0 ≤ irrDiag2 a j := hdiag 1
  have hd3 : 0 ≤ irrDiag3 e d := hdiag 2
  have hd4 : 0 ≤ irrDiag4 d := hdiag 3
  have hm12 : 0 ≤ irrDiag1 a * irrDiag2 a j - e ^ 2 := by
    by_cases h1 : irrDiag1 a = 0
    · have he0 : e = 0 := by
        by_contra hne
        have hv_big := hpsd ![irrDiag2 a j + 1, -e, 0, 0]
        simp only [irrPencil, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hv_big
        have hstep : 0 ≤ irrDiag1 a * (irrDiag2 a j + 1) ^ 2 -
            2 * e ^ 2 * (irrDiag2 a j + 1) + irrDiag2 a j * e ^ 2 := by
          have heq : irrDiag1 a * (irrDiag2 a j + 1) ^ 2 -
              2 * e ^ 2 * (irrDiag2 a j + 1) + irrDiag2 a j * e ^ 2 =
              (irrDiag2 a j + 1) * (a - 1) * (irrDiag2 a j + 1) +
              (irrDiag2 a j + 1) * e * -e + (irrDiag2 a j + 1) * b * 0 +
              (irrDiag2 a j + 1) * c * 0 +
              (-e * e * (irrDiag2 a j + 1) + -e * (-2 * a - 4 * j - 1) * -e +
              -e * f * 0 + -e * g * 0) +
              (0 * b * (irrDiag2 a j + 1) + 0 * f * -e +
              0 * (-2 * e - 2 * d - 1) * 0 + 0 * j * 0) +
              (0 * c * (irrDiag2 a j + 1) + 0 * g * -e + 0 * j * 0 + 0 * (d - 1) * 0) := by
            dsimp only [irrDiag1, irrDiag2]; ring
          linarith
        rw [h1, zero_mul, zero_sub] at hstep
        have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero hne
        nlinarith
      rw [h1, he0]; norm_num
    · have h1_pos : 0 < irrDiag1 a := lt_of_le_of_ne hd1 (Ne.symm h1)
      have hv := hpsd ![-e, irrDiag1 a, 0, 0]
      simp only [irrPencil, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hv
      have hmul : 0 ≤ irrDiag1 a * (irrDiag1 a * irrDiag2 a j - e ^ 2) := by
        have heq : irrDiag1 a * (irrDiag1 a * irrDiag2 a j - e ^ 2) =
            -e * (a - 1) * -e + -e * e * irrDiag1 a + -e * b * 0 + -e * c * 0 +
            (irrDiag1 a * e * -e + irrDiag1 a * (-2 * a - 4 * j - 1) * irrDiag1 a +
            irrDiag1 a * f * 0 + irrDiag1 a * g * 0) +
            (0 * b * -e + 0 * f * irrDiag1 a + 0 * (-2 * e - 2 * d - 1) * 0 + 0 * j * 0) +
            (0 * c * -e + 0 * g * irrDiag1 a + 0 * j * 0 + 0 * (d - 1) * 0) := by
          dsimp only [irrDiag1, irrDiag2]; ring
        linarith
      exact nonneg_of_mul_nonneg_right hmul h1_pos
  have hm34 : 0 ≤ irrDiag3 e d * irrDiag4 d - j ^ 2 := by
    by_cases h4 : irrDiag4 d = 0
    · have hj0 : j = 0 := by
        by_contra hne
        have hv_big := hpsd ![0, 0, -j, irrDiag3 e d + 1]
        simp only [irrPencil, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hv_big
        have hstep : 0 ≤ irrDiag3 e d * j ^ 2 -
            2 * j ^ 2 * (irrDiag3 e d + 1) + irrDiag4 d * (irrDiag3 e d + 1) ^ 2 := by
          have heq : irrDiag3 e d * j ^ 2 -
              2 * j ^ 2 * (irrDiag3 e d + 1) + irrDiag4 d * (irrDiag3 e d + 1) ^ 2 =
              0 * (a - 1) * 0 + 0 * e * 0 + 0 * b * -j + 0 * c * (irrDiag3 e d + 1) +
              (0 * e * 0 + 0 * (-2 * a - 4 * j - 1) * 0 + 0 * f * -j +
              0 * g * (irrDiag3 e d + 1)) +
              (-j * b * 0 + -j * f * 0 + -j * (-2 * e - 2 * d - 1) * -j +
              -j * j * (irrDiag3 e d + 1)) +
              ((irrDiag3 e d + 1) * c * 0 + (irrDiag3 e d + 1) * g * 0 +
              (irrDiag3 e d + 1) * j * -j + (irrDiag3 e d + 1) * (d - 1) * (irrDiag3 e d + 1)) := by
            dsimp only [irrDiag3, irrDiag4]; ring
          linarith
        rw [h4, zero_mul, add_zero] at hstep
        have hj2 : 0 < j ^ 2 := sq_pos_of_ne_zero hne
        nlinarith
      rw [h4, hj0]; norm_num
    · have h4_pos : 0 < irrDiag4 d := lt_of_le_of_ne hd4 (Ne.symm h4)
      have hv := hpsd ![0, 0, irrDiag4 d, -j]
      simp only [irrPencil, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hv
      have hmul : 0 ≤ irrDiag4 d * (irrDiag3 e d * irrDiag4 d - j ^ 2) := by
        have heq : irrDiag4 d * (irrDiag3 e d * irrDiag4 d - j ^ 2) =
            0 * (a - 1) * 0 + 0 * e * 0 + 0 * b * irrDiag4 d + 0 * c * -j +
            (0 * e * 0 + 0 * (-2 * a - 4 * j - 1) * 0 + 0 * f * irrDiag4 d + 0 * g * -j) +
            (irrDiag4 d * b * 0 + irrDiag4 d * f * 0 +
            irrDiag4 d * (-2 * e - 2 * d - 1) * irrDiag4 d + irrDiag4 d * j * -j) +
            (-j * c * 0 + -j * g * 0 + -j * j * irrDiag4 d + -j * (d - 1) * -j) := by
          dsimp only [irrDiag3, irrDiag4]; ring
        linarith
      exact nonneg_of_mul_nonneg_right hmul h4_pos
  have hid := irrational_normal_mmin_integer_identity a e d j
  dsimp only at hid
  have hs1 : 0 ≤ (2 * irrDiag1 a - irrDiag2 a j) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ 2 * (irrDiag3 e d - 2 * irrDiag4 d) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  linarith

/-! ## Section 3: Khachiyan-Dual Doubly-Exponential Coordinate Ratio -/

/-- **Khachiyan-Dual Chain Lower Bound:**
If `t ≥ 0` and `x : ℕ → K` satisfies `x_k ≥ 0`, `x_k * t ≥ x_{k + 1}^2` for all
`k < m`, and `x_m ≥ 2 * t` over a linearly ordered field `K`, then
`x_0 ≥ 2^(2^m) * t` (so ordinary LMI separators require coordinate ratio
`2^(2^(q - 1))`, i.e., singly-exponential bit-length `Ω(2^(q - 1))`, whereas
facial reduction solves the pencil in `q + 1` steps with entries in `{-2, 0, 1}`). -/
theorem khachiyan_dual_exponential_ratio
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {t : K} (ht : 0 ≤ t) :
    ∀ (m : ℕ) (x : ℕ → K),
      (∀ k ≤ m, 0 ≤ x k) →
      (∀ k < m, x (k + 1) ^ 2 ≤ x k * t) →
      2 * t ≤ x m →
      (2 : K) ^ (2 ^ m) * t ≤ x 0 := by
  intro m
  induction m with
  | zero =>
    intro x _ _ hlast
    simpa using hlast
  | succ m ih =>
    intro x hnn hstep hlast
    have hsub : (2 : K) ^ (2 ^ m) * t ≤ x 1 := by
      refine ih (fun k => x (k + 1)) (fun k hk => hnn (k + 1) (by omega))
        (fun k hk => hstep (k + 1) (by omega)) hlast
    by_cases ht0 : t = 0
    · subst ht0
      simpa using hnn 0 (by omega)
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hsq : ((2 : K) ^ (2 ^ m) * t) ^ 2 ≤ x 1 ^ 2 := by
        have hlhs_nn : 0 ≤ (2 : K) ^ (2 ^ m) * t := by positivity
        nlinarith
      have hchain : ((2 : K) ^ (2 ^ m) * t) ^ 2 ≤ x 0 * t :=
        le_trans hsq (hstep 0 (by omega))
      have hpow : ((2 : K) ^ (2 ^ m) * t) ^ 2 = ((2 : K) ^ (2 ^ (m + 1)) * t) * t := by
        rw [mul_pow, ← pow_mul, pow_succ]
        ring
      rw [hpow] at hchain
      exact le_of_mul_le_mul_right hchain ht_pos

end Max.Hypotheses.Lmi.IrrationalNormalAndMmin
