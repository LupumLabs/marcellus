import Navier.Semantics.FreeSurfaceExposureCovarianceCross
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The omitted field `b₀ + Σ zᵢ φᵢ` with `Σ zᵢ² ≤ 1` changes the
exposure by `q(z) = zᵀ Q z + 2 gᵀ z + c₀`, `Q` the Gram of the generators, `gᵢ = ⟪a + b₀, φᵢ⟫`,
`c₀ = 2⟪a, b₀⟫ + ‖b₀‖²`. The easy direction of the S-lemma turns a positive semidefinite bordered
matrix into an endpoint. Positivity is certified by a factor residual dominant by rows, over an
entrywise data box. The decision rejects empty and inconsistent boxes and failed sides; with
`eps ≥ 0` and checked sides a rejection means that no source has its terms in the box. A centered
class never proves a violation. -/

namespace Navier.Semantics.FreeSurfaceExposureCovariance

open Set Matrix
open scoped BigOperators InnerProductSpace

set_option autoImplicit false

noncomputable section

/-! ### Positivity from a factor residual -/

section Positivity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem quadForm_eq (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = ∑ i, ∑ j, x i * x j * M i j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem posSemidef_of_form {M : Matrix ι ι ℝ} (symm : Mᵀ = M)
    (form : ∀ x : ι → ℝ, 0 ≤ ∑ i, ∑ j, x i * x j * M i j) : M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, symm]
  · rw [star_trivial, quadForm_eq]
    exact form x

theorem form_nonneg_of_posSemidef {M : Matrix ι ι ℝ} (h : M.PosSemidef) (x : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * x j * M i j := by
  rw [← quadForm_eq]
  simpa only [star_trivial] using h.dotProduct_mulVec_nonneg x

/-- A symmetric matrix whose diagonal dominates the absolute off-diagonal row sums is positive
semidefinite. -/
theorem posSemidef_of_rowDominant [DecidableEq ι] {A : Matrix ι ι ℝ} (symm : Aᵀ = A)
    (dominant : ∀ i, ∑ j, (if j = i then 0 else |A i j|) ≤ A i i) : A.PosSemidef := by
  refine posSemidef_of_form symm fun x => ?_
  set off : ι → ι → ℝ := fun i j => if j = i then 0 else |A i j| with hoff
  have sym : ∀ i j, off i j = off j i := by
    intro i j
    have hA : A j i = A i j := by rw [← transpose_apply A j i, symm]
    by_cases h : j = i
    · rw [h]
    · simp only [hoff, if_neg h, if_neg (Ne.symm h), hA]
  have term : ∀ i j, (if j = i then x i ^ 2 * A i i else 0) - off i j * (x i ^ 2 + x j ^ 2) / 2 ≤
      x i * x j * A i j := by
    intro i j
    by_cases h : j = i
    · rw [h]
      simp [hoff, sq]
    · simp only [hoff, if_neg h, zero_sub]
      have h1 : |x i * x j * A i j| ≤ |A i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
        rw [abs_mul, abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      linarith [neg_abs_le (x i * x j * A i j)]
  have row : ∀ i, ∑ j, ((if j = i then x i ^ 2 * A i i else 0) -
      off i j * (x i ^ 2 + x j ^ 2) / 2) =
      x i ^ 2 * A i i - (x i ^ 2 * ∑ j, off i j + ∑ j, off i j * x j ^ 2) / 2 := by
    intro i
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have swap : ∑ i, ∑ j, off i j * x j ^ 2 = ∑ i, x i ^ 2 * ∑ j, off i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [sym]; ring
  have total : ∑ i, ∑ j, ((if j = i then x i ^ 2 * A i i else 0) -
      off i j * (x i ^ 2 + x j ^ 2) / 2) = ∑ i, x i ^ 2 * (A i i - ∑ j, off i j) := by
    simp only [row, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, swap,
      mul_sub]
    ring
  have nonneg : 0 ≤ ∑ i, x i ^ 2 * (A i i - ∑ j, off i j) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (dominant i))
  rw [← total] at nonneg
  exact nonneg.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => term i j)

/-- Factor residual: if `M - C Cᵀ` is dominant by rows, the symmetric `M` is positive
semidefinite, for any real `C`. -/
theorem posSemidef_of_factor_residual [DecidableEq ι] {M : Matrix ι ι ℝ} (C : Matrix ι κ ℝ) (symm : Mᵀ = M)
    (dominant : ∀ i, ∑ j, (if j = i then 0 else |(M - C * Cᵀ) i j|) ≤ (M - C * Cᵀ) i i) :
    M.PosSemidef := by
  have hres : (M - C * Cᵀ).PosSemidef :=
    posSemidef_of_rowDominant (by rw [transpose_sub, symm, transpose_mul, transpose_transpose])
      dominant
  have hcc : (C * Cᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose C
  simpa using hres.add hcc

/-- Weighted rows: a symmetric `A` with `∑_(j ≠ i) d j |A i j| ≤ d i A i i` for some `d > 0` is
positive semidefinite. This is row dominance of `D A D`, `D = diag d`; the substitution
`x = D y` carries the form of `D A D` back to `A`. -/
theorem posSemidef_of_weighted_rowDominant [DecidableEq ι] {A : Matrix ι ι ℝ} (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (symm : Aᵀ = A)
    (dominant : ∀ i, ∑ j, (if j = i then 0 else d j * |A i j|) ≤ d i * A i i) :
    A.PosSemidef := by
  set S : Matrix ι ι ℝ := Matrix.of fun i j => d i * A i j * d j with hS
  have hA : ∀ i j, A j i = A i j := fun i j => by rw [← transpose_apply A j i, symm]
  have Ssymm : Sᵀ = S := by
    ext i j
    simp only [hS, transpose_apply, of_apply, hA]
    ring
  have Sdom : ∀ i, ∑ j, (if j = i then 0 else |S i j|) ≤ S i i := by
    intro i
    have e : ∑ j, (if j = i then 0 else |S i j|) =
        d i * ∑ j, (if j = i then 0 else d j * |A i j|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · simp
      · simp only [hS, of_apply, abs_mul, abs_of_pos (hd i), abs_of_pos (hd j)]
        ring
    rw [e]
    calc d i * ∑ j, (if j = i then 0 else d j * |A i j|) ≤ d i * (d i * A i i) :=
          mul_le_mul_of_nonneg_left (dominant i) (hd i).le
      _ = S i i := by simp only [hS, of_apply]; ring
  have hSpsd := posSemidef_of_rowDominant Ssymm Sdom
  refine posSemidef_of_form symm fun x => ?_
  have h := form_nonneg_of_posSemidef hSpsd (fun i => x i / d i)
  have e : ∑ i, ∑ j, (fun i => x i / d i) i * (fun i => x i / d i) j * S i j =
      ∑ i, ∑ j, x i * x j * A i j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi := (hd i).ne'
    have hj := (hd j).ne'
    simp only [hS, of_apply]
    field_simp
  rwa [e] at h

/-- Weighted factor residual: if `M - C Cᵀ` passes the weighted row test for some `d > 0`, the
symmetric `M` is positive semidefinite. -/
theorem posSemidef_of_weighted_factor_residual [DecidableEq ι] {M : Matrix ι ι ℝ}
    (C : Matrix ι κ ℝ) (d : ι → ℝ) (hd : ∀ i, 0 < d i) (symm : Mᵀ = M)
    (dominant : ∀ i, ∑ j, (if j = i then 0 else d j * |(M - C * Cᵀ) i j|) ≤
      d i * (M - C * Cᵀ) i i) :
    M.PosSemidef := by
  have hres : (M - C * Cᵀ).PosSemidef :=
    posSemidef_of_weighted_rowDominant d hd
      (by rw [transpose_sub, symm, transpose_mul, transpose_transpose]) dominant
  have hcc : (C * Cᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose C
  simpa using hres.add hcc

/-- The weighted box row check against `P = C Cᵀ`: in each row the off-diagonal spreads
`max (hi i j - P i j) (P i j - lo i j)`, weighted by `d j`, sum to at most
`d i (lo i i - P i i)`. All-ones weights give the plain test. -/
def BoxDominant [DecidableEq ι] (d : ι → ℝ) (lo hi P : Matrix ι ι ℝ) : Prop :=
  ∀ i, ∑ j, (if j = i then 0 else d j * max (hi i j - P i j) (P i j - lo i j)) ≤
    d i * (lo i i - P i i)

/-- Box form: if `C Cᵀ` passes the weighted box check `BoxDominant d lo hi (C Cᵀ)` with weights
`d > 0`, every symmetric `M` with `lo ≤ M ≤ hi` entrywise is positive semidefinite. -/
theorem posSemidef_of_box [DecidableEq ι] {M lo hi : Matrix ι ι ℝ} {d : ι → ℝ}
    (C : Matrix ι κ ℝ) (hd : ∀ i, 0 < d i) (symm : Mᵀ = M) (hlo : ∀ i j, lo i j ≤ M i j)
    (hhi : ∀ i j, M i j ≤ hi i j) (check : BoxDominant d lo hi (C * Cᵀ)) : M.PosSemidef := by
  refine posSemidef_of_weighted_factor_residual C d hd symm fun i => ?_
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) ((check i).trans ?_)
  · split_ifs
    · exact le_rfl
    · rw [Matrix.sub_apply]
      have h1 : M i j - (C * Cᵀ) i j ≤ hi i j - (C * Cᵀ) i j := by linarith [hhi i j]
      have h2 : -(M i j - (C * Cᵀ) i j) ≤ (C * Cᵀ) i j - lo i j := by linarith [hlo i j]
      exact mul_le_mul_of_nonneg_left
        (abs_le'.mpr ⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩) (hd j).le
  · rw [Matrix.sub_apply]
    exact mul_le_mul_of_nonneg_left (by linarith [hlo i i]) (hd i).le

/-- All-ones weights recover the unweighted row test. -/
theorem boxDominant_one_iff [DecidableEq ι] {lo hi P : Matrix ι ι ℝ} :
    BoxDominant (fun _ => 1) lo hi P ↔
      ∀ i, ∑ j, (if j = i then 0 else max (hi i j - P i j) (P i j - lo i j)) ≤ lo i i - P i i := by
  simp only [BoxDominant, one_mul]

/-- The plain box form, the instance `d = 1`. -/
theorem posSemidef_of_box_plain [DecidableEq ι] {M lo hi : Matrix ι ι ℝ} (C : Matrix ι κ ℝ)
    (symm : Mᵀ = M) (hlo : ∀ i j, lo i j ≤ M i j) (hhi : ∀ i j, M i j ≤ hi i j)
    (check : ∀ i, ∑ j, (if j = i then 0 else max (hi i j - (C * Cᵀ) i j) ((C * Cᵀ) i j - lo i j)) ≤
      lo i i - (C * Cᵀ) i i) : M.PosSemidef :=
  posSemidef_of_box C (fun _ => one_pos) symm hlo hhi (boxDominant_one_iff.mpr check)

end Positivity

/-! ### Bordered matrices and the easy S-lemma -/

section Bordered

variable {ι : Type*}

/-- `[[T, h], [hᵀ, d]]`, the constant row indexed by `none`. -/
def bordered {R : Type*} (T : Matrix ι ι R) (h : ι → R) (d : R) :
    Matrix (Option ι) (Option ι) R :=
  Matrix.of fun a b => match a, b with
    | some i, some j => T i j
    | some i, none => h i
    | none, some j => h j
    | none, none => d

@[simp] theorem bordered_some_some {R : Type*} (T : Matrix ι ι R) (h : ι → R) (d : R) (i j : ι) :
    bordered T h d (some i) (some j) = T i j := rfl

@[simp] theorem bordered_some_none {R : Type*} (T : Matrix ι ι R) (h : ι → R) (d : R) (i : ι) :
    bordered T h d (some i) none = h i := rfl

@[simp] theorem bordered_none_some {R : Type*} (T : Matrix ι ι R) (h : ι → R) (d : R) (j : ι) :
    bordered T h d none (some j) = h j := rfl

@[simp] theorem bordered_none_none {R : Type*} (T : Matrix ι ι R) (h : ι → R) (d : R) :
    bordered T h d none none = d := rfl

theorem bordered_transpose {R : Type*} (T : Matrix ι ι R) (h : ι → R) (d : R) :
    (bordered T h d)ᵀ = bordered Tᵀ h d := by
  ext a b
  rcases a with _ | i <;> rcases b with _ | j <;> rfl

theorem bordered_le {T T' : Matrix ι ι ℝ} {h h' : ι → ℝ} {d d' : ℝ}
    (hT : ∀ i j, T i j ≤ T' i j) (hh : ∀ i, h i ≤ h' i) (hd : d ≤ d') (a b : Option ι) :
    bordered T h d a b ≤ bordered T' h' d' a b := by
  rcases a with _ | i <;> rcases b with _ | j
  exacts [hd, hh j, hh i, hT i j]

/-- The point `(z, 1)`. -/
def lift1 (z : ι → ℝ) : Option ι → ℝ := fun a => a.elim 1 z

theorem bordered_form [Fintype ι] (T : Matrix ι ι ℝ) (h : ι → ℝ) (d : ℝ) (z : ι → ℝ) :
    ∑ a, ∑ b, lift1 z a * lift1 z b * bordered T h d a b =
      ∑ i, ∑ j, z i * z j * T i j + 2 * ∑ i, h i * z i + d := by
  simp only [Fintype.sum_option, lift1, Option.elim, bordered_none_none, bordered_none_some,
    bordered_some_none, bordered_some_some, one_mul, mul_one, Finset.sum_add_distrib]
  have hc : ∑ i, z i * h i = ∑ i, h i * z i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hc]
  ring

theorem diagonal_form [Fintype ι] [DecidableEq ι] (μ : ℝ) (z : ι → ℝ) :
    ∑ i, ∑ j, z i * z j * diagonal (fun _ => μ) i j = μ * ∑ i, z i ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [diagonal_apply_eq]
    ring
  · intro j _ hj
    rw [diagonal_apply_ne _ (Ne.symm hj), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- `q(z) = zᵀ Q z + 2 gᵀ z + c₀`. -/
def genQuad [Fintype ι] (Q : Matrix ι ι ℝ) (g : ι → ℝ) (c0 : ℝ) (z : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, z i * z j * Q i j + 2 * ∑ i, g i * z i + c0

theorem genQuad_zero [Fintype ι] (Q : Matrix ι ι ℝ) (g : ι → ℝ) (c0 : ℝ) : genQuad Q g c0 0 = c0 := by
  simp [genQuad]

/-- Upper certificate matrix `[[μ I - Q, -g], [-gᵀ, U - c₀ - μ]]`. -/
def augUpper [DecidableEq ι] {R : Type*} [Ring R] (Q : Matrix ι ι R) (g : ι → R) (c0 μ U : R) :
    Matrix (Option ι) (Option ι) R :=
  bordered (diagonal (fun _ => μ) - Q) (-g) (U - c0 - μ)

/-- Lower certificate matrix `[[Q + λ I, g], [gᵀ, c₀ - λ - L]]`. -/
def augLower [DecidableEq ι] {R : Type*} [Ring R] (Q : Matrix ι ι R) (g : ι → R) (c0 lam L : R) :
    Matrix (Option ι) (Option ι) R :=
  bordered (Q + diagonal (fun _ => lam)) g (c0 - lam - L)

/-- `(z, 1)ᵀ M₊ (z, 1) = U - q(z) + μ (‖z‖² - 1)`. -/
theorem augUpper_form [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) (g : ι → ℝ) (c0 μ U : ℝ) (z : ι → ℝ) :
    ∑ a, ∑ b, lift1 z a * lift1 z b * augUpper Q g c0 μ U a b =
      U - genQuad Q g c0 z + μ * (∑ i, z i ^ 2 - 1) := by
  rw [augUpper, bordered_form]
  simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, diagonal_form, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib, genQuad]
  ring

/-- `(z, 1)ᵀ M₋ (z, 1) = q(z) - L + λ (‖z‖² - 1)`. -/
theorem augLower_form [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) (g : ι → ℝ) (c0 lam L : ℝ) (z : ι → ℝ) :
    ∑ a, ∑ b, lift1 z a * lift1 z b * augLower Q g c0 lam L a b =
      genQuad Q g c0 z - L + lam * (∑ i, z i ^ 2 - 1) := by
  rw [augLower, bordered_form]
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, diagonal_form, genQuad]
  ring

/-- Easy S-lemma, upper end: `μ ≥ 0` and `M₊ ⪰ 0` give `q ≤ U` on the unit ball. -/
theorem upper_of_augmented [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ} {g : ι → ℝ} {c0 μ U : ℝ} (hμ : 0 ≤ μ)
    (hpsd : (augUpper Q g c0 μ U).PosSemidef) {z : ι → ℝ} (hz : ∑ i, z i ^ 2 ≤ 1) :
    genQuad Q g c0 z ≤ U := by
  have h := form_nonneg_of_posSemidef hpsd (lift1 z)
  rw [augUpper_form] at h
  nlinarith [mul_nonneg hμ (sub_nonneg.mpr hz)]

/-- Easy S-lemma, lower end: `λ ≥ 0` and `M₋ ⪰ 0` give `L ≤ q` on the unit ball. -/
theorem lower_of_augmented [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ} {g : ι → ℝ} {c0 lam L : ℝ} (hlam : 0 ≤ lam)
    (hpsd : (augLower Q g c0 lam L).PosSemidef) {z : ι → ℝ} (hz : ∑ i, z i ^ 2 ≤ 1) :
    L ≤ genQuad Q g c0 z := by
  have h := form_nonneg_of_posSemidef hpsd (lift1 z)
  rw [augLower_form] at h
  nlinarith [mul_nonneg hlam (sub_nonneg.mpr hz)]

theorem augUpper_symm [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q) (g : ι → ℝ) (c0 μ U : ℝ) :
    (augUpper Q g c0 μ U)ᵀ = augUpper Q g c0 μ U := by
  rw [augUpper, bordered_transpose, transpose_sub, diagonal_transpose, hQ]

theorem augLower_symm [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q) (g : ι → ℝ) (c0 lam L : ℝ) :
    (augLower Q g c0 lam L)ᵀ = augLower Q g c0 lam L := by
  rw [augLower, bordered_transpose, transpose_add, diagonal_transpose, hQ]

end Bordered

/-! ### The generator class -/

section Fields

variable {ι : Type*}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def generatorGram (φ : ι → F) : Matrix ι ι ℝ := Matrix.of fun i j => ⟪φ i, φ j⟫_ℝ

theorem generatorGram_symm (φ : ι → F) : (generatorGram φ)ᵀ = generatorGram φ := by
  ext i j
  simp only [generatorGram, transpose_apply, of_apply, real_inner_comm]

/-- The conditions on a Gram matrix that `Empty` and `Inconsistent` test: symmetric, nonnegative
diagonal, and every `2 × 2` principal minor nonnegative. Necessary, not sufficient: `pwQ` is
Gram-like (`pwQ_gramLike`) and no Gram matrix (`passing_words_without_source`), both in
`FreeSurfaceExposureCovarianceGeneratorsWitnesses`. -/
def GramLike (Q : Matrix ι ι ℝ) : Prop :=
  Qᵀ = Q ∧ (∀ i, 0 ≤ Q i i) ∧ ∀ i j, Q i j ^ 2 ≤ Q i i * Q j j

theorem generatorGram_gramLike (φ : ι → F) : GramLike (generatorGram φ) := by
  refine ⟨generatorGram_symm φ, fun i => ?_, fun i j => ?_⟩
  · simp only [generatorGram, of_apply]
    exact real_inner_self_nonneg
  · simp only [generatorGram, of_apply, real_inner_self_eq_norm_sq]
    exact cross_sq_le (φ i) (φ j)

/-- The change of the generator class, from the inner product layer. -/
theorem generator_change [Fintype ι] (a b0 : F) (φ : ι → F) (z : ι → ℝ) :
    ‖a + (b0 + ∑ i, z i • φ i)‖ ^ 2 - ‖a‖ ^ 2 =
      genQuad (generatorGram φ) (fun i => ⟪a + b0, φ i⟫_ℝ) (2 * ⟪a, b0⟫_ℝ + ‖b0‖ ^ 2) z := by
  have h1 (c : F) : ⟪c, ∑ i, z i • φ i⟫_ℝ = ∑ i, ⟪c, φ i⟫_ℝ * z i := by
    rw [inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right, mul_comm]
  have h3 : ‖∑ i, z i • φ i‖ ^ 2 = ∑ i, ∑ j, z i * z j * ⟪φ i, φ j⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [exposure_change, inner_add_right, norm_add_sq_real, h1, h1, h3]
  simp only [genQuad, generatorGram, of_apply, inner_add_left, add_mul, Finset.sum_add_distrib]
  ring

end Fields

/-! ### Interval data and checked sides -/

/-- Entrywise enclosures of the Gram, linear and constant terms. -/
structure GeneratorBox (ι : Type*) where
  gramLo : Matrix ι ι ℝ
  gramHi : Matrix ι ι ℝ
  linearLo : ι → ℝ
  linearHi : ι → ℝ
  constantLo : ℝ
  constantHi : ℝ

/-- A multiplier, an endpoint, row weights and a factor witness for one end. -/
structure GeneratorSide (ι : Type*) where
  multiplier : ℝ
  endpoint : ℝ
  weights : Option ι → ℝ
  witness : Matrix (Option ι) (Option ι) ℝ

namespace GeneratorBox

variable {ι : Type*} (B : GeneratorBox ι)

def Encloses (Q : Matrix ι ι ℝ) (g : ι → ℝ) (c0 : ℝ) : Prop :=
  (∀ i j, B.gramLo i j ≤ Q i j ∧ Q i j ≤ B.gramHi i j) ∧
    (∀ i, B.linearLo i ≤ g i ∧ g i ≤ B.linearHi i) ∧ B.constantLo ≤ c0 ∧ c0 ≤ B.constantHi

/-- The box holds no symmetric datum. -/
def Empty : Prop :=
  (∃ i j, B.gramHi i j < B.gramLo i j ∨ B.gramHi j i < B.gramLo i j) ∨
    (∃ i, B.linearHi i < B.linearLo i) ∨ B.constantHi < B.constantLo

/-- The box holds no Gram matrix: some diagonal upper end is negative, or a `2 × 2` minor misses
Cauchy-Schwarz, `hi i i · hi j j < min_(G ∈ [lo i j, hi i j]) G²`. A one-way relaxation:
inconsistency implies no Gram matrix in the box, not conversely. The point box
`[[1, 1, 0], [1, 1, 1], [0, 1, 1]]` passes both tests, and both sides with `C = 0`, yet holds no
Gram matrix (its form at `(1, -1, 1)` is `-1`; `passing_words_without_source` in
`FreeSurfaceExposureCovarianceGeneratorsWitnesses`). -/
def Inconsistent : Prop :=
  (∃ i, B.gramHi i i < 0) ∨
    ∃ i j, i ≠ j ∧ B.gramHi i i * B.gramHi j j < squareLower (B.gramLo i j) (B.gramHi i j)

/-- Ends of `M₋` over the box: `M₋` is increasing in the data. -/
def lowerLo [DecidableEq ι] (lam L : ℝ) : Matrix (Option ι) (Option ι) ℝ :=
  augLower B.gramLo B.linearLo B.constantLo lam L

def lowerHi [DecidableEq ι] (lam L : ℝ) : Matrix (Option ι) (Option ι) ℝ :=
  augLower B.gramHi B.linearHi B.constantHi lam L

/-- Ends of `M₊` over the box: `M₊` is decreasing in the data. -/
def upperLo [DecidableEq ι] (μ U : ℝ) : Matrix (Option ι) (Option ι) ℝ :=
  augUpper B.gramHi B.linearHi B.constantHi μ U

def upperHi [DecidableEq ι] (μ U : ℝ) : Matrix (Option ι) (Option ι) ℝ :=
  augUpper B.gramLo B.linearLo B.constantLo μ U

variable {B}

theorem lower_mem [DecidableEq ι] {Q : Matrix ι ι ℝ} {g : ι → ℝ} {c0 : ℝ} (h : B.Encloses Q g c0) (lam L : ℝ)
    (a b : Option ι) :
    B.lowerLo lam L a b ≤ augLower Q g c0 lam L a b ∧
      augLower Q g c0 lam L a b ≤ B.lowerHi lam L a b := by
  obtain ⟨hQ, hg, hc1, hc2⟩ := h
  refine ⟨bordered_le (fun i j => ?_) (fun i => (hg i).1) (by linarith) a b,
    bordered_le (fun i j => ?_) (fun i => (hg i).2) (by linarith) a b⟩
  · simp only [Matrix.add_apply]
    linarith [(hQ i j).1]
  · simp only [Matrix.add_apply]
    linarith [(hQ i j).2]

theorem upper_mem [DecidableEq ι] {Q : Matrix ι ι ℝ} {g : ι → ℝ} {c0 : ℝ} (h : B.Encloses Q g c0) (μ U : ℝ)
    (a b : Option ι) :
    B.upperLo μ U a b ≤ augUpper Q g c0 μ U a b ∧
      augUpper Q g c0 μ U a b ≤ B.upperHi μ U a b := by
  obtain ⟨hQ, hg, hc1, hc2⟩ := h
  refine ⟨bordered_le (fun i j => ?_) (fun i => ?_) (by linarith) a b,
    bordered_le (fun i j => ?_) (fun i => ?_) (by linarith) a b⟩
  · simp only [Matrix.sub_apply]
    linarith [(hQ i j).2]
  · simp only [Pi.neg_apply]
    linarith [(hg i).2]
  · simp only [Matrix.sub_apply]
    linarith [(hQ i j).1]
  · simp only [Pi.neg_apply]
    linarith [(hg i).1]

/-- A box that is not empty holds the symmetric datum `(max lo loᵀ, linearLo, constantLo)`. -/
theorem datum_of_not_empty (h : ¬ B.Empty) :
    ∃ Q g c0, Qᵀ = Q ∧ B.Encloses Q g c0 := by
  simp only [Empty, not_or, not_exists, not_lt] at h
  obtain ⟨hgram, hlin, hc⟩ := h
  refine ⟨Matrix.of fun i j => max (B.gramLo i j) (B.gramLo j i), B.linearLo, B.constantLo,
    ?_, fun i j => ⟨le_max_left _ _, max_le (hgram i j).1 (hgram j i).2⟩,
    fun i => ⟨le_rfl, hlin i⟩, le_rfl, hc⟩
  ext i j
  simp only [transpose_apply, of_apply, max_comm]

theorem not_empty_of_datum {Q : Matrix ι ι ℝ} {g : ι → ℝ} {c0 : ℝ} (hQ : Qᵀ = Q)
    (h : B.Encloses Q g c0) : ¬ B.Empty := by
  obtain ⟨hq, hg, hc1, hc2⟩ := h
  rintro (⟨i, j, h1 | h1⟩ | ⟨i, h1⟩ | h1)
  · linarith [(hq i j).1, (hq i j).2]
  · have hs : Q j i = Q i j := by rw [← transpose_apply Q i j, hQ]
    linarith [(hq i j).1, (hq j i).2]
  · linarith [(hg i).1, (hg i).2]
  · linarith

/-- A Gram-like datum in the box excludes the inconsistency tests. -/
theorem not_inconsistent_of_gramLike {Q : Matrix ι ι ℝ} {g : ι → ℝ} {c0 : ℝ} (hQ : GramLike Q)
    (h : B.Encloses Q g c0) : ¬ B.Inconsistent := by
  obtain ⟨-, hdiag, hcs⟩ := hQ
  obtain ⟨hq, -, -, -⟩ := h
  rintro (⟨i, hi⟩ | ⟨i, j, -, hij⟩)
  · linarith [hdiag i, (hq i i).2]
  · have hsq := (square_mem (hq i j)).1
    have hprod : Q i i * Q j j ≤ B.gramHi i i * B.gramHi j j :=
      mul_le_mul (hq i i).2 (hq j j).2 (hdiag j) ((hdiag i).trans (hq i i).2)
    linarith [hcs i j]

end GeneratorBox

section Decision

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The lower side checks: `λ ≥ 0`, every weight positive, and the `M₋` box minus `C Cᵀ`
passes the weighted row test. -/
def LowerChecks (B : GeneratorBox ι) (S : GeneratorSide ι) : Prop :=
  0 ≤ S.multiplier ∧ (∀ a, 0 < S.weights a) ∧ BoxDominant S.weights
    (B.lowerLo S.multiplier S.endpoint) (B.lowerHi S.multiplier S.endpoint)
    (S.witness * S.witnessᵀ)

/-- The upper side checks: `μ ≥ 0`, every weight positive, and the `M₊` box minus `C Cᵀ`
passes the weighted row test. -/
def UpperChecks (B : GeneratorBox ι) (S : GeneratorSide ι) : Prop :=
  0 ≤ S.multiplier ∧ (∀ a, 0 < S.weights a) ∧ BoxDominant S.weights
    (B.upperLo S.multiplier S.endpoint) (B.upperHi S.multiplier S.endpoint)
    (S.witness * S.witnessᵀ)

variable {B : GeneratorBox ι} {S : GeneratorSide ι} {Q : Matrix ι ι ℝ} {g : ι → ℝ} {c0 : ℝ}

/-- Lower certificate over the box: `L ≤ q(z)` for every symmetric datum in the box and every `z`
in the unit ball. Symmetry of the datum is needed (`lower_of_box_needs_symm` in
`FreeSurfaceExposureCovarianceGeneratorsWitnesses`): the row test bounds rows, and the form of an
asymmetric datum also sees its columns. -/
theorem lower_of_box (hc : LowerChecks B S) (hQ : Qᵀ = Q) (hbox : B.Encloses Q g c0)
    {z : ι → ℝ} (hz : ∑ i, z i ^ 2 ≤ 1) : S.endpoint ≤ genQuad Q g c0 z :=
  lower_of_augmented hc.1 (posSemidef_of_box S.witness hc.2.1 (augLower_symm hQ g c0 _ _)
    (fun a b => (GeneratorBox.lower_mem hbox _ _ a b).1)
    (fun a b => (GeneratorBox.lower_mem hbox _ _ a b).2) hc.2.2) hz

/-- Upper certificate over the box: `q(z) ≤ U` for every symmetric datum in the box and every `z`
in the unit ball. -/
theorem upper_of_box (hc : UpperChecks B S) (hQ : Qᵀ = Q) (hbox : B.Encloses Q g c0)
    {z : ι → ℝ} (hz : ∑ i, z i ^ 2 ≤ 1) : genQuad Q g c0 z ≤ S.endpoint :=
  upper_of_augmented hc.1 (posSemidef_of_box S.witness hc.2.1 (augUpper_symm hQ g c0 _ _)
    (fun a b => (GeneratorBox.upper_mem hbox _ _ a b).1)
    (fun a b => (GeneratorBox.upper_mem hbox _ _ a b).2) hc.2.2) hz

/-- Rejects an empty box and an inconsistent Gram box, which hold no source, and a failed side
(negative multiplier, a weight that is not positive, an undominated row), which is malformed;
then applies the rule to `[L, U]`. The rule itself rejects `eps < 0`, and `L > U`, which checked
sides show to hold no symmetric datum. -/
def generatorDecision (B : GeneratorBox ι) (lower upper : GeneratorSide ι) (eps : ℝ) : Verdict :=
  open Classical in
  if B.Empty ∨ B.Inconsistent ∨ ¬ LowerChecks B lower ∨ ¬ UpperChecks B upper then .rejected
  else verdict lower.endpoint upper.endpoint eps

variable {lower upper : GeneratorSide ι} {eps : ℝ}

theorem generatorDecision_guard (h : generatorDecision B lower upper eps ≠ .rejected) :
    ¬ B.Empty ∧ ¬ B.Inconsistent ∧ LowerChecks B lower ∧ UpperChecks B upper := by
  unfold generatorDecision at h
  split_ifs at h with h1
  · exact absurd rfl h
  · push Not at h1
    exact h1

theorem generatorDecision_eq (h : generatorDecision B lower upper eps ≠ .rejected) :
    generatorDecision B lower upper eps = verdict lower.endpoint upper.endpoint eps := by
  unfold generatorDecision at h ⊢
  split_ifs at h ⊢
  · exact absurd rfl h
  · rfl

/-- Checked sides enclose `q(z)` for every symmetric datum in the box. -/
theorem generator_mem (hl : LowerChecks B lower) (hu : UpperChecks B upper) (hQ : Qᵀ = Q)
    (hbox : B.Encloses Q g c0) {z : ι → ℝ} (hz : ∑ i, z i ^ 2 ≤ 1) :
    genQuad Q g c0 z ∈ Icc lower.endpoint upper.endpoint :=
  ⟨lower_of_box hl hQ hbox hz, upper_of_box hu hQ hbox hz⟩

/-- The intake's `generator_enclosure`: the actual change of a source in the class. -/
theorem generator_enclosure {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (hl : LowerChecks B lower) (hu : UpperChecks B upper) {a b0 : F} {φ : ι → F}
    (hbox : B.Encloses (generatorGram φ) (fun i => ⟪a + b0, φ i⟫_ℝ) (2 * ⟪a, b0⟫_ℝ + ‖b0‖ ^ 2))
    {z : ι → ℝ} (hz : ∑ i, z i ^ 2 ≤ 1) :
    ‖a + (b0 + ∑ i, z i • φ i)‖ ^ 2 - ‖a‖ ^ 2 ∈ Icc lower.endpoint upper.endpoint := by
  rw [generator_change]
  exact generator_mem hl hu (generatorGram_symm φ) hbox hz

/-- Accept is sound for every symmetric datum in the box and every `z` in the unit ball. -/
theorem generatorDecision_accept_sound (h : generatorDecision B lower upper eps = .accept)
    (hQ : Qᵀ = Q) (hbox : B.Encloses Q g c0) {z : ι → ℝ} (hz : ∑ i, z i ^ 2 ≤ 1) :
    |genQuad Q g c0 z| ≤ eps := by
  have hnr : generatorDecision B lower upper eps ≠ .rejected := by rw [h]; decide
  obtain ⟨-, -, hl, hu⟩ := generatorDecision_guard hnr
  rw [generatorDecision_eq hnr] at h
  exact accept_sound h _ (generator_mem hl hu hQ hbox hz)

/-- Violation is sound for every symmetric datum in the box and every `z` in the unit ball. -/
theorem generatorDecision_violation_sound (h : generatorDecision B lower upper eps = .violation)
    (hQ : Qᵀ = Q) (hbox : B.Encloses Q g c0) {z : ι → ℝ} (hz : ∑ i, z i ^ 2 ≤ 1) :
    eps < |genQuad Q g c0 z| := by
  have hnr : generatorDecision B lower upper eps ≠ .rejected := by rw [h]; decide
  obtain ⟨-, -, hl, hu⟩ := generatorDecision_guard hnr
  rw [generatorDecision_eq hnr] at h
  exact violation_sound h _ (generator_mem hl hu hQ hbox hz)

/-- Accept is sound for every source in the generator class whose Gram, linear and constant terms
lie in the box, and every `z` in the unit ball. -/
theorem generatorDecision_fields_accept_sound {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (h : generatorDecision B lower upper eps = .accept) {a b0 : F}
    {φ : ι → F}
    (hbox : B.Encloses (generatorGram φ) (fun i => ⟪a + b0, φ i⟫_ℝ) (2 * ⟪a, b0⟫_ℝ + ‖b0‖ ^ 2))
    {z : ι → ℝ} (hz : ∑ i, z i ^ 2 ≤ 1) :
    |‖a + (b0 + ∑ i, z i • φ i)‖ ^ 2 - ‖a‖ ^ 2| ≤ eps := by
  rw [generator_change]
  exact generatorDecision_accept_sound h (generatorGram_symm φ) hbox hz

/-- Violation is sound for every source whose Gram, linear and constant terms lie in the box, and
every `z` in the unit ball. -/
theorem generatorDecision_fields_violation_sound {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (h : generatorDecision B lower upper eps = .violation) {a b0 : F}
    {φ : ι → F}
    (hbox : B.Encloses (generatorGram φ) (fun i => ⟪a + b0, φ i⟫_ℝ) (2 * ⟪a, b0⟫_ℝ + ‖b0‖ ^ 2))
    {z : ι → ℝ} (hz : ∑ i, z i ^ 2 ≤ 1) :
    eps < |‖a + (b0 + ∑ i, z i • φ i)‖ ^ 2 - ‖a‖ ^ 2| := by
  rw [generator_change]
  exact generatorDecision_violation_sound h (generatorGram_symm φ) hbox hz

/-- With `eps ≥ 0` and checked sides, rejection means that the box holds no Gram-like datum. -/
theorem generatorDecision_rejected (h : generatorDecision B lower upper eps = .rejected)
    (he : 0 ≤ eps) (hl : LowerChecks B lower) (hu : UpperChecks B upper) :
    ¬ ∃ Q g c0, GramLike Q ∧ B.Encloses Q g c0 := by
  rintro ⟨Q, g, c0, hQ, hbox⟩
  have hmem := generator_mem hl hu hQ.1 hbox (z := 0) (by simp)
  unfold generatorDecision at h
  split_ifs at h with h1
  · rcases h1 with h1 | h1 | h1 | h1
    · exact GeneratorBox.not_empty_of_datum hQ.1 hbox h1
    · exact GeneratorBox.not_inconsistent_of_gramLike hQ hbox h1
    · exact h1 hl
    · exact h1 hu
  · rcases not_wellFormed_iff.mp (verdict_rejected_iff.mp h) with h2 | h2
    · linarith [hmem.1, hmem.2]
    · linarith

/-- With `eps ≥ 0` and checked sides, rejection means that no source in the generator class has
its Gram, linear and constant terms in the box. -/
theorem generatorDecision_rejected_fields {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (h : generatorDecision B lower upper eps = .rejected) (he : 0 ≤ eps)
    (hl : LowerChecks B lower) (hu : UpperChecks B upper) :
    ¬ ∃ (a b0 : F) (φ : ι → F),
      B.Encloses (generatorGram φ) (fun i => ⟪a + b0, φ i⟫_ℝ) (2 * ⟪a, b0⟫_ℝ + ‖b0‖ ^ 2) := by
  rintro ⟨a, b0, φ, hbox⟩
  exact generatorDecision_rejected h he hl hu ⟨_, _, _, generatorGram_gramLike φ, hbox⟩

/-- A decision that does not reject has a symmetric datum in the box whose value at `z = 0` lies
in `[L, U]`. It need not have a source: the box may hold no Gram matrix
(`passing_words_without_source` in `FreeSurfaceExposureCovarianceGeneratorsWitnesses`; on words,
`passing_integer_words_without_source`). The contract is one way: with `eps ≥ 0` and checked sides,
rejection implies that no source has its terms in the box (`generatorDecision_rejected_fields`);
a rejection for a failed side says nothing about sources. -/
theorem generatorDecision_nonempty (h : generatorDecision B lower upper eps ≠ .rejected) :
    ∃ Q g c0, Qᵀ = Q ∧ B.Encloses Q g c0 ∧
      genQuad Q g c0 0 ∈ Icc lower.endpoint upper.endpoint := by
  obtain ⟨hne, -, hl, hu⟩ := generatorDecision_guard h
  obtain ⟨Q, g, c0, hQ, hbox⟩ := GeneratorBox.datum_of_not_empty hne
  exact ⟨Q, g, c0, hQ, hbox, generator_mem hl hu hQ hbox (by simp)⟩

/-- H40: a box holding a centered datum, `c₀ = 0`, never proves a violation: `z = 0` gives the
value `0`, and `L ≤ 0 ≤ U`. -/
theorem generatorDecision_centered_ne_violation (hQ : Qᵀ = Q) (hbox : B.Encloses Q g 0) :
    generatorDecision B lower upper eps ≠ .violation := by
  intro h
  have hs := generatorDecision_violation_sound h hQ hbox (z := 0) (by simp)
  rw [genQuad_zero, abs_zero] at hs
  have hnr : generatorDecision B lower upper eps ≠ .rejected := by rw [h]; decide
  rw [generatorDecision_eq hnr] at h
  exact absurd (verdict_violation_iff.mp h).1.2 (not_le.mpr hs)

/-- H40, fields: the centered class `b₀ = 0` contains the zero omitted field. -/
theorem generatorDecision_centered_fields_ne_violation {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {a : F} {φ : ι → F}
    (hbox : B.Encloses (generatorGram φ) (fun i => ⟪a + 0, φ i⟫_ℝ) (2 * ⟪a, 0⟫_ℝ + ‖(0 : F)‖ ^ 2)) :
    generatorDecision B lower upper eps ≠ .violation := by
  rw [inner_zero_right, norm_zero] at hbox
  norm_num at hbox
  exact generatorDecision_centered_ne_violation (generatorGram_symm φ) hbox

end Decision

end
end Navier.Semantics.FreeSurfaceExposureCovariance

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.quadForm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.quadForm_eq

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.posSemidef_of_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.posSemidef_of_form

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.form_nonneg_of_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.form_nonneg_of_posSemidef

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.posSemidef_of_rowDominant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.posSemidef_of_rowDominant

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.posSemidef_of_factor_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.posSemidef_of_factor_residual

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.posSemidef_of_weighted_rowDominant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.posSemidef_of_weighted_rowDominant

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.posSemidef_of_weighted_factor_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.posSemidef_of_weighted_factor_residual

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.posSemidef_of_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.posSemidef_of_box

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.boxDominant_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.boxDominant_one_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.posSemidef_of_box_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.posSemidef_of_box_plain

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.bordered_some_some' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.bordered_some_some

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.bordered_some_none' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.bordered_some_none

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.bordered_none_some' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.bordered_none_some

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.bordered_none_none' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.bordered_none_none

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.bordered_transpose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.bordered_transpose

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.bordered_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.bordered_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.bordered_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.bordered_form

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.diagonal_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.diagonal_form

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.genQuad_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.genQuad_zero

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.augUpper_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.augUpper_form

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.augLower_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.augLower_form

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.upper_of_augmented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.upper_of_augmented

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.lower_of_augmented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.lower_of_augmented

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.augUpper_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.augUpper_symm

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.augLower_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.augLower_symm

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorGram_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorGram_symm

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorGram_gramLike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorGram_gramLike

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generator_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generator_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.GeneratorBox.lower_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.GeneratorBox.lower_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.GeneratorBox.upper_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.GeneratorBox.upper_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.GeneratorBox.datum_of_not_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.GeneratorBox.datum_of_not_empty

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.GeneratorBox.not_empty_of_datum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.GeneratorBox.not_empty_of_datum

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.GeneratorBox.not_inconsistent_of_gramLike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.GeneratorBox.not_inconsistent_of_gramLike

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.lower_of_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.lower_of_box

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.upper_of_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.upper_of_box

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_guard

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_eq

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generator_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generator_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generator_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generator_enclosure

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_accept_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_accept_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_violation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_violation_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_fields_accept_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_fields_accept_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_fields_violation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_fields_violation_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_rejected_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_rejected_fields

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_nonempty

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_centered_ne_violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_centered_ne_violation

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_centered_fields_ne_violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.generatorDecision_centered_fields_ne_violation
