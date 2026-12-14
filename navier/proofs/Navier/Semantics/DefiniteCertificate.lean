import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Definiteness of an interval Hermitian matrix from a proposed factor.

A Hermitian `R` with `∑_{j ≠ i} ‖R i j‖ ≤ re (R i i)` on every row has
`0 ≤ re (x* R x)`: each cross term is at least `-‖R i j‖ (|x i|² + |x j|²) / 2`,
and the two halves of their sum agree because `‖R i j‖ = ‖R j i‖`.

The kernel row reads a box (a floor of each diagonal entry, real and imaginary
intervals of each strictly lower entry) and a proposal `L D L*`: `L` unit
lower triangular, `D` real. With `P = L D L*` it checks `0 ≤ D i` and
`demand i ≤ floor i - P i i`, where `demand i` adds, over the strictly lower
entries of row `i` and of column `i`, the spread of each interval around the
matching part of `P`. Every `A` in the box then has a dominant residual
`A - P`, and `x* A x = x* (A - P) x + ∑ k, D k |(L* x) k|² ≥ 0`. With
`A = λ M - B` this is the pencil bound `x* B x ≤ λ x* M x`. Indices are
natural numbers and sums run over `Finset.range`, in the order of the row. -/

namespace Navier.Semantics.DefiniteCertificate

open Matrix Finset ComplexConjugate
open scoped ComplexOrder

set_option autoImplicit false

noncomputable section

/-! ### Dominant Hermitian matrices -/

/-- `re (conj a * z * b) ≥ -‖z‖ (‖a‖² + ‖b‖²) / 2`. -/
theorem cross_re_ge (a z b : ℂ) :
    -(‖z‖ * (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2) ≤ (star a * z * b).re := by
  have h1 : -‖star a * z * b‖ ≤ (star a * z * b).re := by
    have := Complex.abs_re_le_norm (star a * z * b)
    linarith [neg_abs_le (star a * z * b).re]
  have h2 : ‖star a * z * b‖ = ‖a‖ * ‖z‖ * ‖b‖ := by
    rw [norm_mul, norm_mul, Complex.star_def, Complex.norm_conj]
  have h3 : ‖a‖ * ‖z‖ * ‖b‖ ≤ ‖z‖ * (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
    have hz : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), mul_nonneg hz (sq_nonneg (‖a‖ - ‖b‖))]
  linarith

/-- `re (conj a * z * a) = re z * ‖a‖²`. -/
theorem diagonal_re (a z : ℂ) : (star a * z * a).re = z.re * ‖a‖ ^ 2 := by
  have h : star a * z * a = z * (conj a * a) := by
    rw [Complex.star_def]; ring
  rw [h, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_mul_ofReal]

/-- **Diagonal dominance.** A Hermitian matrix whose every diagonal entry is
at least the sum of the norms of the other entries of its row has a
nonnegative quadratic form. Mathlib has the Gershgorin disc theorem
(`eigenvalue_mem_ball`) but not this form; the proof is elementary. -/
theorem hermitian_nonneg_of_dominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℂ) (hR : R.IsHermitian)
    (hdom : ∀ i, ∑ j ∈ univ.erase i, ‖R i j‖ ≤ (R i i).re) (x : ι → ℂ) :
    0 ≤ (star x ⬝ᵥ (R *ᵥ x)).re := by
  set w : ι → ℝ := fun i => ‖x i‖ ^ 2 with hw
  set a : ι → ι → ℝ := fun i j => ‖R i j‖ with ha
  have symm : ∀ i j, a i j = a j i := by
    intro i j
    simp only [ha]
    rw [← hR.apply i j, Complex.star_def, Complex.norm_conj]
  have expand : (star x ⬝ᵥ (R *ᵥ x)).re = ∑ i, ∑ j, (star (x i) * R i j * x j).re := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum, mul_assoc]
  have row : ∀ i, (R i i).re * w i - ∑ j ∈ univ.erase i, a i j * (w i + w j) / 2 ≤
      ∑ j, (star (x i) * R i j * x j).re := by
    intro i
    rw [← Finset.add_sum_erase _ _ (mem_univ i), diagonal_re]
    have hsum : -∑ j ∈ univ.erase i, a i j * (w i + w j) / 2 ≤
        ∑ j ∈ univ.erase i, (star (x i) * R i j * x j).re := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => cross_re_ge (x i) (R i j) (x j)
    linarith
  have swap : ∑ i, ∑ j ∈ univ.erase i, a i j * w j =
      ∑ i, w i * ∑ j ∈ univ.erase i, a i j := by
    have left : ∀ i, ∑ j ∈ univ.erase i, a i j * w j = ∑ j, a i j * w j - a i i * w i :=
      fun i => Finset.sum_erase_eq_sub (mem_univ i)
    have right : ∀ i, w i * ∑ j ∈ univ.erase i, a i j = ∑ j, w i * a i j - w i * a i i := by
      intro i
      rw [Finset.sum_erase_eq_sub (mem_univ i), mul_sub, Finset.mul_sum]
    simp only [left, right, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [symm i j]; ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have split : ∀ i, ∑ j ∈ univ.erase i, a i j * (w i + w j) / 2 =
      (w i * ∑ j ∈ univ.erase i, a i j + ∑ j ∈ univ.erase i, a i j * w j) / 2 := by
    intro i
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have total : ∑ i, ((R i i).re * w i - ∑ j ∈ univ.erase i, a i j * (w i + w j) / 2) =
      ∑ i, w i * ((R i i).re - ∑ j ∈ univ.erase i, a i j) := by
    have e1 : ∀ i, (R i i).re * w i - ∑ j ∈ univ.erase i, a i j * (w i + w j) / 2 =
        ((R i i).re * w i - (w i * ∑ j ∈ univ.erase i, a i j) / 2) -
          (∑ j ∈ univ.erase i, a i j * w j) / 2 := by
      intro i; rw [split i]; ring
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_sub_distrib, ← Finset.sum_div, swap,
      Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have nonneg : 0 ≤ ∑ i, w i * ((R i i).re - ∑ j ∈ univ.erase i, a i j) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hdom i))
  rw [expand]
  calc 0 ≤ _ := nonneg
    _ = _ := total.symm
    _ ≤ _ := Finset.sum_le_sum fun i _ => row i

/-! ### The words of the row -/

/-- Real part of `(L D L*) i j` for `j < i`: the term `D j L i j` of the unit
diagonal and the terms `D k L i k conj (L j k)`, `k < j`. -/
def crossRe (Lr Li : ℕ → ℕ → ℝ) (D : ℕ → ℝ) (i j : ℕ) : ℝ :=
  D j * Lr i j + ∑ k ∈ range j, D k * (Lr i k * Lr j k + Li i k * Li j k)

/-- Imaginary part of `(L D L*) i j` for `j < i`. -/
def crossIm (Lr Li : ℕ → ℕ → ℝ) (D : ℕ → ℝ) (i j : ℕ) : ℝ :=
  D j * Li i j + ∑ k ∈ range j, D k * (Li i k * Lr j k - Lr i k * Li j k)

/-- `(L D L*) i i`. -/
def gram (Lr Li : ℕ → ℕ → ℝ) (D : ℕ → ℝ) (i : ℕ) : ℝ :=
  D i + ∑ k ∈ range i, D k * (Lr i k ^ 2 + Li i k ^ 2)

/-- Largest distance from `c` to a point of `[lo, hi]`. -/
def spread (lo hi c : ℝ) : ℝ := max (hi - c) (c - lo)

/-- A point of `[lo, hi]` lies within the spread of `c`. -/
theorem abs_sub_le_spread {lo hi c v : ℝ} (hlo : lo ≤ v) (hhi : v ≤ hi) :
    |v - c| ≤ spread lo hi c := by
  unfold spread
  rcases le_total c v with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact le_max_of_le_left (by linarith)
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; exact le_max_of_le_right (by linarith)

/-- The words the row reads: the box of `A` (diagonal floors, real and
imaginary intervals of the strictly lower entries) and the proposal (real and
imaginary parts of the strictly lower multipliers of `L`, the diagonal `D`).
Entries on or above the diagonal of the lower words are not read. -/
structure Certificate where
  floor : ℕ → ℝ
  reLo : ℕ → ℕ → ℝ
  reHi : ℕ → ℕ → ℝ
  imLo : ℕ → ℕ → ℝ
  imHi : ℕ → ℕ → ℝ
  Lr : ℕ → ℕ → ℝ
  Li : ℕ → ℕ → ℝ
  D : ℕ → ℝ

namespace Certificate

variable (c : Certificate)

/-- Bound of `‖(A - L D L*) i j‖` for `j < i`, by `|re| + |im|`. -/
def off (i j : ℕ) : ℝ :=
  spread (c.reLo i j) (c.reHi i j) (crossRe c.Lr c.Li c.D i j) +
    spread (c.imLo i j) (c.imHi i j) (crossIm c.Lr c.Li c.D i j)

/-- Off-diagonal demand of row `i` in dimension `n`: the bounds of row `i`
left of the diagonal and of column `i` below it. -/
def demand (n i : ℕ) : ℝ :=
  ∑ j ∈ range i, c.off i j + ∑ j ∈ Ico (i + 1) n, c.off j i

/-- Floor of `(A - L D L*) i i`. -/
def residualFloor (i : ℕ) : ℝ := c.floor i - gram c.Lr c.Li c.D i

/-- The row's acceptance in dimension `n`. -/
def Checks (n : ℕ) : Prop := ∀ i < n, 0 ≤ c.D i ∧ c.demand n i ≤ c.residualFloor i

/-- `A` lies in the box. -/
def Encloses {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i : Fin n, c.floor i ≤ (A i i).re) ∧
    ∀ i j : Fin n, j < i → c.reLo i j ≤ (A i j).re ∧ (A i j).re ≤ c.reHi i j ∧
      c.imLo i j ≤ (A i j).im ∧ (A i j).im ≤ c.imHi i j

/-- Strictly lower multiplier `L i j`. -/
def multiplier (i j : ℕ) : ℂ := ⟨c.Lr i j, c.Li i j⟩

/-- Entry `(i, k)` of the unit lower triangular `L`. -/
def unit (i k : ℕ) : ℂ := if k < i then c.multiplier i k else if i = k then 1 else 0

/-- Unit lower triangular `L`. -/
def factor (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun i k => c.unit i k

/-- `L D L*`. -/
def product (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  c.factor n * diagonal (fun k : Fin n => (c.D k : ℂ)) * (c.factor n)ᴴ

/-- Entry `(i, j)` of `L D L*` as a sum over `range n`. -/
theorem product_apply (n : ℕ) (i j : Fin n) :
    c.product n i j = ∑ k ∈ range n, c.unit i k * c.D k * conj (c.unit j k) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => c.unit i k * c.D k * conj (c.unit j k)) n]
  simp only [product, factor, mul_apply, diagonal, of_apply, conjTranspose_apply,
    Complex.star_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- A sum over `range n` of terms that vanish past `j < n`. -/
theorem sum_range_of_vanish {n j : ℕ} (hj : j < n) (f : ℕ → ℂ) (hf : ∀ k, j < k → f k = 0) :
    ∑ k ∈ range n, f k = ∑ k ∈ range j, f k + f j := by
  have tail : ∑ k ∈ Ico (j + 1) n, f k = 0 :=
    Finset.sum_eq_zero fun k hk => hf k (by have := (Finset.mem_Ico.mp hk).1; omega)
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hj), tail, add_zero,
    Finset.sum_range_succ]

/-- `L` vanishes above the diagonal. -/
theorem unit_vanish {j k : ℕ} (c : Certificate) (h : j < k) : c.unit j k = 0 := by
  simp [unit, show ¬ k < j by omega, show j ≠ k by omega]

/-- `(L D L*) i j` for `j < i`, in the order of the row. -/
theorem product_lower (n : ℕ) (i j : Fin n) (hji : j < i) :
    c.product n i j = ⟨crossRe c.Lr c.Li c.D i j, crossIm c.Lr c.Li c.D i j⟩ := by
  have hji' : (j : ℕ) < i := hji
  rw [product_apply, sum_range_of_vanish j.isLt _ (fun k hk => by
    rw [c.unit_vanish hk, map_zero, mul_zero])]
  have head : ∀ k ∈ range (j : ℕ), c.unit i k * c.D k * conj (c.unit j k) =
      c.multiplier i k * c.D k * conj (c.multiplier j k) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    simp [unit, hk', show k < (i : ℕ) by omega]
  rw [Finset.sum_congr rfl head]
  have last : c.unit i j * c.D j * conj (c.unit j j) = c.multiplier i j * c.D j := by
    simp [unit, hji']
  rw [last]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.re_sum, crossRe, multiplier, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [add_comm]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  · simp only [Complex.add_im, Complex.im_sum, crossIm, multiplier, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [add_comm]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring

/-- `re ((L D L*) i i)`. -/
theorem product_diagonal (n : ℕ) (i : Fin n) :
    (c.product n i i).re = gram c.Lr c.Li c.D i := by
  rw [product_apply, sum_range_of_vanish i.isLt _ (fun k hk => by
    rw [c.unit_vanish hk, map_zero, mul_zero])]
  have head : ∀ k ∈ range (i : ℕ), c.unit i k * c.D k * conj (c.unit i k) =
      c.multiplier i k * c.D k * conj (c.multiplier i k) := by
    intro k hk
    simp [unit, Finset.mem_range.mp hk]
  rw [Finset.sum_congr rfl head]
  have last : c.unit i i * c.D i * conj (c.unit i i) = c.D i := by simp [unit]
  rw [last]
  simp only [Complex.add_re, Complex.re_sum, gram, multiplier, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A nonnegative `D` makes `L D L*` positive semidefinite. -/
theorem product_posSemidef (n : ℕ) (hD : ∀ i < n, 0 ≤ c.D i) : (c.product n).PosSemidef := by
  unfold product
  apply PosSemidef.mul_mul_conjTranspose_same
  apply PosSemidef.diagonal
  intro k
  exact Complex.zero_le_real.mpr (hD k k.isLt)

/-- Each strictly lower residual entry is bounded by its word bound. -/
theorem residual_lower_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hbox : c.Encloses A)
    (i j : Fin n) (hji : j < i) : ‖(A - c.product n) i j‖ ≤ c.off i j := by
  obtain ⟨h1, h2, h3, h4⟩ := hbox.2 i j hji
  rw [Matrix.sub_apply, c.product_lower n i j hji]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im]
  exact add_le_add (abs_sub_le_spread h1 h2) (abs_sub_le_spread h3 h4)

/-- The row demand is the sum over `range n` of the bound of each entry of row
`i` off the diagonal. -/
theorem demand_eq {n : ℕ} (i : ℕ) (hi : i < n) :
    c.demand n i =
      ∑ j ∈ range n, (if j < i then c.off i j else if i < j then c.off j i else 0) := by
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hi), Finset.sum_range_succ]
  have head : ∑ j ∈ range i, (if j < i then c.off i j else if i < j then c.off j i else 0) =
      ∑ j ∈ range i, c.off i j :=
    Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
  have tail :
      ∑ j ∈ Ico (i + 1) n, (if j < i then c.off i j else if i < j then c.off j i else 0) =
        ∑ j ∈ Ico (i + 1) n, c.off j i :=
    Finset.sum_congr rfl fun j hj => by
      have := (Finset.mem_Ico.mp hj).1
      simp [show ¬ j < i by omega, show i < j by omega]
  rw [head, tail, demand]
  simp

/-- **Certificate.** If `A` is Hermitian and lies in the box, and the row's
inequalities hold for the proposal, then `0 ≤ re (x* A x)` for every `x`. -/
theorem certificate_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hbox : c.Encloses A) (hcheck : c.Checks n) (x : Fin n → ℂ) :
    0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re := by
  have hP := c.product_posSemidef n (fun i hi => (hcheck i hi).1)
  set R := A - c.product n with hRdef
  have hR : R.IsHermitian := hA.sub hP.isHermitian
  have hdom : ∀ i, ∑ j ∈ univ.erase i, ‖R i j‖ ≤ (R i i).re := by
    intro i
    have hdiag : c.residualFloor i ≤ (R i i).re := by
      rw [hRdef, Matrix.sub_apply, Complex.sub_re, c.product_diagonal n i]
      unfold residualFloor
      linarith [hbox.1 i]
    set g : ℕ → ℝ := fun j => if j < i then c.off i j else if i < j then c.off j i else 0
      with hg
    have entry : ∀ j ∈ univ.erase i, ‖R i j‖ ≤ g j := by
      intro j hj
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : (j : ℕ) < i := hlt
        simp only [hg, hlt', if_true]
        exact c.residual_lower_le A hbox i j hlt
      · have hgt' : (i : ℕ) < j := hgt
        simp only [hg, show ¬ (j : ℕ) < i by omega, hgt', if_true, if_false]
        rw [← hR.apply i j, Complex.star_def, Complex.norm_conj]
        exact c.residual_lower_le A hbox j i hgt
    have gi : g i = 0 := by simp [hg]
    have hsum : ∑ j ∈ univ.erase i, ‖R i j‖ ≤ c.demand n i := by
      calc ∑ j ∈ univ.erase i, ‖R i j‖ ≤ ∑ j ∈ univ.erase i, g j := Finset.sum_le_sum entry
        _ = ∑ j : Fin n, g j := Finset.sum_erase univ (f := fun j : Fin n => g j) gi
        _ = ∑ j ∈ range n, g j := Fin.sum_univ_eq_sum_range g n
        _ = c.demand n i := (c.demand_eq i i.isLt).symm
    linarith [(hcheck i i.isLt).2]
  have hRx := hermitian_nonneg_of_dominant R hR hdom x
  have hPx : 0 ≤ (star x ⬝ᵥ (c.product n *ᵥ x)).re :=
    (Complex.nonneg_iff.mp ((posSemidef_iff_dotProduct_mulVec.mp hP).2 x)).1
  have hsplit : A = R + c.product n := by rw [hRdef, sub_add_cancel]
  rw [hsplit, add_mulVec, dotProduct_add, Complex.add_re]
  linarith

/-- The box of an accepted certificate holds only positive semidefinite
Hermitian matrices. -/
theorem certificate_posSemidef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hbox : c.Encloses A) (hcheck : c.Checks n) : A.PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hA, fun x => ?_⟩
  have hre := c.certificate_nonneg A hA hbox hcheck x
  have him : (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
    have h : star x ⬝ᵥ (A *ᵥ x) = star (star x ⬝ᵥ (A *ᵥ x)) := by
      conv_lhs => rw [star_dotProduct, star_mulVec, ← dotProduct_mulVec, hA.eq]
    exact Complex.conj_eq_iff_im.mp h.symm
  exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

/-- **Pencil.** A certificate of `λ M - B`, with `M` and `B` Hermitian and
`λ` real, gives `re (x* B x) ≤ λ re (x* M x)` for every `x`. In the scalar
drift relaxation, `M` and `K` are the mass and derivative matrices of the
hats, `G = -i (H - Hᵀ) / 2` is the Galerkin matrix of the shear form `A0`,
`B = a G - b K`, and the row reads `λ M + b K + i a (H - Hᵀ) / 2`. -/
theorem pencil_le_of_certificate {n : ℕ} (M B : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.IsHermitian) (hB : B.IsHermitian) (lam : ℝ)
    (hbox : c.Encloses ((lam : ℂ) • M - B)) (hcheck : c.Checks n) (x : Fin n → ℂ) :
    (star x ⬝ᵥ (B *ᵥ x)).re ≤ lam * (star x ⬝ᵥ (M *ᵥ x)).re := by
  have hA : ((lam : ℂ) • M - B).IsHermitian :=
    (hM.smul (Complex.conj_ofReal lam)).sub hB
  have h := c.certificate_nonneg _ hA hbox hcheck x
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
    smul_eq_mul, Complex.re_ofReal_mul] at h
  linarith

end Certificate

end

end Navier.Semantics.DefiniteCertificate
