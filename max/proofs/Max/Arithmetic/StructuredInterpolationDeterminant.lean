import Mathlib.RingTheory.Localization.FractionRing
import Max.Arithmetic.InterpolationBinomial
import Max.Arithmetic.InterpolationDegreeWeight
import Max.Arithmetic.InterpolationJetRank
import Max.Arithmetic.PerturbedInterpolationDeterminant

/-! Structured jet divisibility before specialization of the deformation variable. -/

namespace Max.Arithmetic.StructuredInterpolationDeterminant

open scoped BigOperators PowerSeries
open Finset PowerSeries
open InterpolationJetRank InterpolationDegreeWeight PerturbedInterpolationDeterminant

set_option autoImplicit false

universe u

variable {F : Type u} [Field F] [CharZero F]

/-- For the whole matrix the cumulative-rank weight is the sum of the indexed
initial degrees. The determinant theorem itself also handles partial selections. -/
theorem full_weight_eq_degree_sum (K L : ℕ) :
    weight (rankCount K L) (K * L - 1) (Fintype.card (Row K L)) =
      ∑ i : DegreeIndex K L, (i.1.val + i.2.val) := by
  classical
  have hcard : Fintype.card (Row K L) = Fintype.card (DegreeIndex K L) := by
    simp [Fintype.card_sigma, Fintype.card_prod]
  rw [hcard, show rankCount K L = _ from funext (rankCount_eq_card K L)]
  apply weight_eq_sum_of_count
  intro i
  have hL : 1 ≤ L := by
    by_contra! h
    have h0 : L = 0 := by omega
    have hi := i.2.isLt
    simp [h0] at hi
  have hle : i.1.val + (K - i.1.val) * L ≤ K * L := by
    calc
      _ ≤ i.1.val * L + (K - i.1.val) * L :=
        Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left i.1.val hL) _
      _ = _ := by rw [← Nat.add_mul, Nat.add_sub_of_le i.1.isLt.le]
  have hi := i.2.isLt
  omega

omit [CharZero F] in
private theorem subst_trunc_split (f y : F⟦X⟧) (N : ℕ) :
    ∃ tail : F⟦X⟧, f.subst (X * y) =
      (∑ c : Fin N, X ^ c.val * y ^ c.val * C (coeff c.val f)) + X ^ N * tail := by
  have hC : (X * y : F⟦X⟧).constantCoeff = 0 := by simp
  have hsub : HasSubst (X * y) := HasSubst.of_constantCoeff_zero' hC
  have hf := eq_X_pow_mul_shift_add_trunc N f
  have hpoly : (trunc N f : F⟦X⟧) = ∑ c : Fin N, C (coeff c.val f) * X ^ c.val := by
    rw [trunc_apply, Nat.Ico_zero_eq_range]
    change (Polynomial.coeToPowerSeries.ringHom : Polynomial F →+* F⟦X⟧)
      (∑ m ∈ range N, Polynomial.monomial m (coeff m f)) = _
    simp only [map_sum, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial,
      monomial_eq_C_mul_X_pow]
    exact (Fin.sum_univ_eq_sum_range (fun c : ℕ => C (coeff c f) * X ^ c) N).symm
  rw [hpoly] at hf
  have h := congrArg (substAlgHom hsub) hf
  simp only [map_add, map_mul, map_sum, map_pow, coe_substAlgHom hsub,
    subst_X hsub, subst_C, mul_pow] at h
  refine ⟨y ^ N * (PowerSeries.mk fun d : ℕ => coeff (d + N) f).subst (X * y), ?_⟩
  simpa [mul_assoc, mul_comm, mul_left_comm, add_comm, C] using h

/-- One aligned exponential-polynomial entry evaluated at the two scaled coordinates. -/
noncomputable def alignedEntry (K L : ℕ) (x y : F⟦X⟧) (r : Row K L) : F⟦X⟧ :=
  (X * x) ^ r.1.val * ((X ^ r.2.1.val *
    rescale (r.2.2.val : F) (exp F)).subst (X * y))

private theorem alignedEntry_split (K L N : ℕ) (x y : F⟦X⟧) (r : Row K L) :
    ∃ tail : F⟦X⟧, alignedEntry K L x y r =
      (∑ a : Fin K, ∑ c : Fin N, X ^ (a.val + c.val) *
        (x ^ a.val * y ^ c.val) * C (alignedColumn (F := F) K L a c.val r)) +
        X ^ N * tail := by
  classical
  obtain ⟨tail, htail⟩ := subst_trunc_split
    (X ^ r.2.1.val * rescale (r.2.2.val : F) (exp F)) y N
  refine ⟨(X * x) ^ r.1.val * tail, ?_⟩
  rw [alignedEntry, htail, mul_add, mul_sum, sum_eq_single r.1]
  · congr 1
    · apply sum_congr rfl
      intro c _
      simp [alignedColumn_apply, expColumn, mul_pow, pow_add]
      ring
    · ring
  · intro a _ ha
    simp [alignedColumn_apply, Ne.symm ha]
  · simp

private noncomputable def constantToFraction : F →+* FractionRing F⟦X⟧ :=
  (algebraMap F⟦X⟧ (FractionRing F⟦X⟧)).comp C

private instance : CharZero (FractionRing F⟦X⟧) where
  cast_injective a b h := by
    have hinj : Function.Injective (constantToFraction (F := F)) :=
      (IsFractionRing.injective F⟦X⟧ (FractionRing F⟦X⟧)).comp
        (fun a b hC => by
          change C a = C b at hC
          simpa only [constantCoeff_C] using congrArg (fun q : F⟦X⟧ => q.constantCoeff) hC)
    apply Nat.cast_injective (R := F)
    exact hinj (by simpa only [map_natCast] using h)

private theorem map_alignedColumn (K L : ℕ) (a : Fin K) (c : ℕ) (r : Row K L) :
    constantToFraction (alignedColumn (F := F) K L a c r) =
      alignedColumn (F := FractionRing F⟦X⟧) K L a c r := by
  let f := constantToFraction (F := F)
  change f _ = _
  by_cases hr : r.1 = a
  · simp only [alignedColumn_apply, hr, dite_true, expColumn, coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_rescale, coeff_exp, coeff_rescale, coeff_exp, map_mul, map_pow, map_natCast,
        RingHom.map_rat_algebraMap]
    · exact map_zero f
  · simp [alignedColumn_apply, hr]

private theorem aligned_weight {row : Type*} {ι : Type u} [Fintype ι]
    (K L D N : ℕ) (mix : row → Row K L → F⟦X⟧) (pick : ι → Fin K × Fin N)
    (hind : LinearIndependent (FractionRing F⟦X⟧) (fun j i =>
      algebraMap F⟦X⟧ (FractionRing F⟦X⟧)
        (∑ r, mix i r * C (alignedColumn (F := F) K L (pick j).1 (pick j).2.val r)))) :
    weight (rankCount K L) D (Fintype.card ι) ≤ ∑ j, ((pick j).1.val + (pick j).2.val) := by
  classical
  let G := FractionRing F⟦X⟧
  let T : (Row K L → G) →ₗ[G] (row → G) := {
    toFun v i := ∑ r, algebraMap F⟦X⟧ G (mix i r) * v r
    map_add' v w := by ext i; simp [mul_add, sum_add_distrib]
    map_smul' a v := by ext i; simp [mul_left_comm, ← mul_sum] }
  let v (j : ι) := alignedColumn (F := G) K L (pick j).1 (pick j).2.val
  have hv : LinearIndependent G v := by
    apply LinearIndependent.of_comp T
    convert hind using 1
    funext j i
    simp only [T, v, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul]
    apply sum_congr rfl
    intro r _
    rw [← map_alignedColumn]
    rfl
  apply weight_le_sum
  intro d
  let selected := univ.filter fun j => (pick j).1.val + (pick j).2.val < d
  let W : Submodule G (Row K L → G) := Submodule.span G
    {v | ∃ (a : Fin K) (c : ℕ), a.val + c < d ∧ v = alignedColumn (F := G) K L a c}
  have hmem (j : selected) : v j ∈ W :=
    Submodule.subset_span ⟨(pick j).1, (pick j).2.val, (mem_filter.mp j.property).2, rfl⟩
  let subv (j : selected) : W := ⟨v j, hmem j⟩
  have hsub : LinearIndependent G subv :=
    (hv.comp (fun j : selected => j.val) Subtype.val_injective).of_comp W.subtype
  simpa only [Fintype.card_coe, W, finrank_alignedColumns] using hsub.fintype_card_le_finrank

/-- Divisibility for arbitrary linear combinations of aligned rows. The same theorem
covers square minors and the full perturbed matrix. -/
theorem aligned_pow_dvd_det
    {ι : Type u} [Fintype ι] [DecidableEq ι] (K L D V : ℕ) (hV : D ≤ V)
    (mix : ι → Row K L → F⟦X⟧) (x y : ι → F⟦X⟧) (error : ι → ι → F⟦X⟧) :
    (X : F⟦X⟧) ^ weight (rankCount K L) D (Fintype.card ι) ∣ (Matrix.of fun i j =>
      (∑ r, mix i r * alignedEntry K L (x j) (y j) r) + X ^ V * error j i).det := by
  classical
  choose tail htail using fun (j : ι) (r : Row K L) =>
    alignedEntry_split K L V (x j) (y j) r
  let B := Fin K × Fin V
  let coeffs (b : B) (i : ι) := ∑ r, mix i r * C (alignedColumn (F := F) K L b.1 b.2.val r)
  let eval (j : ι) (b : B) := (x j) ^ b.1.val * (y j) ^ b.2.val
  let err (j i : ι) := (∑ r, mix i r * tail j r) + error j i
  have hmatrix : (fun (i j : ι) =>
      (∑ r, mix i r * alignedEntry K L (x j) (y j) r) + X ^ V * error j i) =
      fun i j => (∑ b : B, X ^ (b.1.val + b.2.val) * eval j b * coeffs b i) + X ^ V * err j i := by
    funext i j
    simp_rw [htail, mul_add, sum_add_distrib]
    have hbase : (∑ r, mix i r * (∑ a : Fin K, ∑ c : Fin V, X ^ (a.val + c.val) *
          ((x j) ^ a.val * (y j) ^ c.val) * C (alignedColumn (F := F) K L a c.val r))) =
        ∑ b : B, X ^ (b.1.val + b.2.val) * eval j b * coeffs b i := by
      simp only [B, Fintype.sum_prod_type, eval, coeffs]
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro r _
      ring
    have herror : (∑ r, mix i r * (X ^ V * tail j r)) = X ^ V * ∑ r, mix i r * tail j r := by
      rw [mul_sum]
      exact sum_congr rfl (fun r _ => by ring)
    rw [hbase, herror]
    simp only [err, mul_add, add_assoc]
  rw [hmatrix]
  exact pow_dvd_det_of_graded_columns
    (algebraMap F⟦X⟧ (FractionRing F⟦X⟧)) (IsFractionRing.injective _ _) X
    (fun b : B => b.1.val + b.2.val) coeffs id eval err V _ (weight (rankCount K L) D)
    (fun _ _ pick hind => aligned_weight K L D V mix pick hind)
    (fun j hj => weight_cutoff (rankCount K L) D V _ j hj hV)

end Max.Arithmetic.StructuredInterpolationDeterminant
