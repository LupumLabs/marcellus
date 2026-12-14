import Max.Arithmetic.StructuredInterpolationDeterminant

/-! The integral determinant from binomial entries and a structured jet rank. -/

namespace Max.Arithmetic.PerturbedBinomialInterpolation

open scoped BigOperators PowerSeries
open Finset PowerSeries
open InterpolationBinomial InterpolationJetRank InterpolationDegreeWeight
open StructuredInterpolationDeterminant PerturbedInterpolationDeterminant

set_option autoImplicit false

universe u

variable {F : Type u} [Field F] [CharZero F]

/-- The row-scaled interpolation entry over the original binomial ring. -/
noncomputable def scaledEntry {R : Type*} [CommRing R] [BinomialRing R]
    {K L : ℕ} (b₁ b₂ x y : R) (r : Row K L) : R⟦X⟧ :=
  (X * C y) ^ r.1.val * (X * C x) ^ r.2.1.val *
    (deformation b₁ ((r.2.2.val : R) * x) * deformation b₂ ((r.2.2.val : R) * y))

private noncomputable def slope (b : F) : F⟦X⟧ :=
  PowerSeries.mk fun d : ℕ => coeff (d + 1) (expArgument b)

private theorem expArgument_eq_X_mul (b : F) : expArgument b = X * slope b := by
  have h := eq_X_pow_mul_shift_add_trunc 1 (expArgument b)
  simpa [slope, trunc_one_left, coeff_zero_eq_constantCoeff] using h

private theorem isUnit_slope {b : F} (hb : b ≠ 0) : IsUnit (slope b) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff, slope, coeff_mk,
    zero_add, coeff_one_expArgument]
  exact hb.isUnit

private theorem subst_alignedEntry (K L : ℕ) (T S : F⟦X⟧) (r : Row K L) :
    alignedEntry K L T S r = (X * T) ^ r.1.val * (X * S) ^ r.2.1.val *
      (exp F).subst (C (r.2.2.val : F) * (X * S)) := by
  have hS : (X * S : F⟦X⟧).constantCoeff = 0 := by simp
  let hsub := HasSubst.of_constantCoeff_zero' hS
  rw [alignedEntry, subst_mul hsub, subst_pow hsub, subst_X hsub,
    rescale_exp_subst _ _ hS, mul_assoc]

private theorem join_deformations (b₁ b₂ x y l : F) :
    deformation b₁ (l * x) * deformation b₂ (l * y) =
      (exp F).subst (C l * (X * (slope b₁ * C x + slope b₂ * C y))) := by
  simp_rw [deformation_eq_exp_subst]
  rw [rescale_exp_subst _ _ (constantCoeff_expArgument b₁),
    rescale_exp_subst _ _ (constantCoeff_expArgument b₂), exp_subst_add]
  · congr 1
    rw [expArgument_eq_X_mul, expArgument_eq_X_mul, map_mul, map_mul]
    ring
  · simp
  · simp

private theorem row_mix (K L : ℕ) (b₁ b₂ : F) (hb : b₁ ≠ 0) (r : Row K L) :
    ∃ mix : Row K L → F⟦X⟧, ∀ x y : F,
      scaledEntry b₁ b₂ x y r =
        ∑ k, mix k * alignedEntry K L (C y) (slope b₁ * C x + slope b₂ * C y) k := by
  classical
  let a := r.1.val
  let b := r.2.1.val
  let A := slope b₁
  let B := slope b₂
  let u := (isUnit_slope hb).unit
  let χ : F⟦X⟧ := ↑u⁻¹
  have hχ : χ * A = 1 := (isUnit_slope hb).val_inv_mul
  have hab : a + b < K := by have := r.2.1.isLt; omega
  let rowOf (i : Fin (b + 1)) : Row K L :=
    ⟨⟨a + (b - i.val), by omega⟩, ⟨⟨i.val, by
      change i.val < K - (a + (b - i.val))
      have := i.isLt
      omega⟩, r.2.2⟩⟩
  let factor (i : Fin (b + 1)) : F⟦X⟧ := χ ^ b * (-B) ^ (b - i.val) * (b.choose i.val : F⟦X⟧)
  let mix (k : Row K L) := ∑ i : Fin (b + 1), if k = rowOf i then factor i else 0
  refine ⟨mix, ?_⟩
  intro x y
  let S := A * C x + B * C y
  have hx : X * C x = χ * (X * S + (-B) * (X * C y)) := by
    calc
      _ = (χ * A) * (X * C x) := by rw [hχ, one_mul]
      _ = _ := by dsimp only [S]; ring
  have hexp := join_deformations b₁ b₂ x y (r.2.2.val : F)
  change _ = ∑ k, mix k * alignedEntry K L (C y) S k
  rw [scaledEntry, hexp]
  change (X * C y) ^ a * (X * C x) ^ b *
    (exp F).subst (C (r.2.2.val : F) * (X * S)) = _
  rw [hx, mul_pow χ, add_pow, ← Fin.sum_univ_eq_sum_range]
  simp_rw [mix, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (rowOf i)]
  · rw [if_pos rfl, subst_alignedEntry]
    simp only [rowOf, factor, mul_pow, pow_add]
    ring
  · intro k _ hk
    simp [hk]
  · simp

omit [CharZero F] in
private theorem pow_dvd_of_map {R : Type*} [CommRing R] (f : R →+* F)
    (hf : Function.Injective f) (P : R⟦X⟧) (n : ℕ)
    (h : (X : F⟦X⟧) ^ n ∣ map f P) : (X : R⟦X⟧) ^ n ∣ P := by
  rw [X_pow_dvd_iff] at h ⊢
  intro k hk
  apply hf
  simpa only [coeff_map, map_zero] using h k hk

/-- Scaled minors of the integral binomial deformation satisfy the rank-derived
weight bound at any perturbation depth at least `K*L-1`. The pivot here is the
first direction, whose formal logarithmic slope has nonzero constant coefficient. -/
private theorem scaled_pow_dvd_det_of_nonzero_first
    {R : Type*} [CommRing R] [BinomialRing R]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (f : R →+* F) (hf : Function.Injective f)
    (K L V : ℕ) (hV : K * L - 1 ≤ V) (b₁ b₂ : R) (hb : f b₁ ≠ 0)
    (rows : ι → Row K L) (x y : ι → R) (error : ι → ι → R⟦X⟧) :
    (X : R⟦X⟧) ^ weight (rankCount K L) (K * L - 1) (Fintype.card ι) ∣
      (Matrix.of fun i j => scaledEntry b₁ b₂ (x j) (y j) (rows i) +
        X ^ V * error j i).det := by
  classical
  choose mix hmix using fun i : ι => row_mix K L (f b₁) (f b₂) hb (rows i)
  apply pow_dvd_of_map f hf
  rw [(map f).map_det]
  have hmat : (map f).mapMatrix (Matrix.of fun i j => scaledEntry b₁ b₂ (x j) (y j) (rows i) +
        X ^ V * error j i) =
      Matrix.of (fun i j => (∑ r, mix i r *
        alignedEntry K L (C (f (y j))) (slope (f b₁) * C (f (x j)) + slope (f b₂) * C (f (y j))) r)
        + X ^ V * map f (error j i)) := by
    ext1 i j
    change map f (scaledEntry b₁ b₂ (x j) (y j) (rows i) + X ^ V * error j i) = _
    rw [Matrix.of_apply]
    rw [← hmix i]
    simp [scaledEntry, map_deformation]
  rw [hmat]
  exact aligned_pow_dvd_det K L (K * L - 1) V hV mix _ _ _


/-- The sum of the two polynomial degrees determines the row scaling. -/
def rowDegree {K L : ℕ} (r : Row K L) : ℕ :=
  r.1.val + r.2.1.val

private def swapRow {K L : ℕ} (r : Row K L) : Row K L :=
  ⟨⟨r.2.1.val, by have := r.2.1.isLt; omega⟩,
    ⟨⟨r.1.val, by
      change r.1.val < K - r.2.1.val
      have := r.2.1.isLt
      omega⟩, r.2.2⟩⟩

/-- The coefficient-rank bound applies to every square row and column selection of
the integral binomial matrix, including when either base direction is trivial. -/
theorem scaled_pow_dvd_det
    {R : Type*} [CommRing R] [BinomialRing R]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (f : R →+* F) (hf : Function.Injective f)
    (K L V : ℕ) (hV : K * L - 1 ≤ V) (b₁ b₂ : R)
    (rows : ι → Row K L) (x y : ι → R) (error : ι → ι → R⟦X⟧) :
    (X : R⟦X⟧) ^ weight (rankCount K L) (K * L - 1) (Fintype.card ι) ∣
      (Matrix.of fun i j => scaledEntry b₁ b₂ (x j) (y j) (rows i) +
        X ^ V * error j i).det := by
  classical
  by_cases h₁ : f b₁ ≠ 0
  · exact scaled_pow_dvd_det_of_nonzero_first f hf K L V hV b₁ b₂ h₁ rows x y error
  by_cases h₂ : f b₂ ≠ 0
  · simpa [scaledEntry, swapRow, mul_comm] using
      scaled_pow_dvd_det_of_nonzero_first f hf K L V hV b₂ b₁ h₂ (swapRow ∘ rows) y x error
  have hb₁ : b₁ = 0 := hf (by simpa using h₁)
  have hb₂ : b₂ = 0 := hf (by simpa using h₂)
  subst b₁ b₂
  apply pow_dvd_of_map f hf
  rw [(map f).map_det]
  -- With zero exponential direction all nodes give the degree-zero node's row.
  let zeroNode (r : Row K L) : Row K L := ⟨r.1, r.2.1, ⟨0, Nat.zero_lt_of_lt r.2.2.isLt⟩⟩
  let mix (i : ι) (r : Row K L) : F⟦X⟧ := if r = zeroNode (rows i) then 1 else 0
  have hmat : (map f).mapMatrix (Matrix.of fun i j => scaledEntry 0 0 (x j) (y j) (rows i) +
        X ^ V * error j i) =
      Matrix.of (fun i j => (∑ r, mix i r * alignedEntry K L (C (f (y j))) (C (f (x j))) r) +
        X ^ V * map f (error j i)) := by
    ext1 i j
    have hg : (X * C (f (x j)) : F⟦X⟧).constantCoeff = 0 := by simp
    have hs := HasSubst.of_constantCoeff_zero' hg
    change map f (scaledEntry 0 0 (x j) (y j) (rows i) + X ^ V * error j i) = _
    simp [mix, scaledEntry, deformation, alignedEntry, zeroNode, subst_pow hs,
      subst_X hs]
  rw [hmat]
  exact aligned_pow_dvd_det K L (K * L - 1) V hV mix _ _ _

/-- The interpolation entry before the diagonal row factors are applied. -/
noncomputable def entry {R : Type*} [CommRing R] [BinomialRing R]
    {K L : ℕ} (b₁ b₂ x y : R) (r : Row K L) : R⟦X⟧ :=
  C (y ^ r.1.val * x ^ r.2.1.val) *
    (deformation b₁ ((r.2.2.val : R) * x) * deformation b₂ ((r.2.2.val : R) * y))

/-- the perturbed determinant bound over the original integral series ring.
The exponent subtracts the row weights of the actual selected minor. -/
theorem pow_dvd_det
    {R : Type*} [CommRing R] [IsDomain R] [BinomialRing R]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (f : R →+* F) (hf : Function.Injective f)
    (K L V : ℕ) (hV : K * L - 1 ≤ V) (b₁ b₂ : R)
    (rows : ι → Row K L) (x y : ι → R) (error : ι → ι → R⟦X⟧) :
    (X : R⟦X⟧) ^ (weight (rankCount K L) (K * L - 1) (Fintype.card ι) -
        ∑ i, rowDegree (rows i)) ∣
      (Matrix.of fun i j => entry b₁ b₂ (x j) (y j) (rows i) + X ^ V * error j i).det := by
  apply pow_dvd_det_of_scaled_rows X X_ne_zero (rowDegree ∘ rows)
  have hmat : (Matrix.of fun i j => X ^ (rowDegree ∘ rows) i *
        (entry b₁ b₂ (x j) (y j) (rows i) + X ^ V * error j i)) =
      Matrix.of (fun i j => scaledEntry b₁ b₂ (x j) (y j) (rows i) +
        X ^ V * (X ^ rowDegree (rows i) * error j i)) := by
    ext1 i j
    simp [rowDegree, entry, scaledEntry, pow_add, mul_pow]
    ring
  change _ ∣ (Matrix.of fun i j => X ^ (rowDegree ∘ rows) i *
    (entry b₁ b₂ (x j) (y j) (rows i) + X ^ V * error j i)).det
  rw [hmat]
  exact scaled_pow_dvd_det f hf K L V hV b₁ b₂ rows x y
    (fun j i => X ^ rowDegree (rows i) * error j i)

end Max.Arithmetic.PerturbedBinomialInterpolation
