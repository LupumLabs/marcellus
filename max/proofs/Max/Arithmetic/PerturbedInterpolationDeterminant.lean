import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Divisibility of finite interpolation determinants from coefficient-column dependence. -/

namespace Max.Arithmetic.PerturbedInterpolationDeterminant

open scoped BigOperators
open Finset

set_option autoImplicit false

universe u

/-- Each determinant term chooses one coefficient column or the perturbation column.
Rank is tested after embedding the original coefficients in a domain. A zero
determinant descends through the embedding before divisibility is checked.
For `k` coefficient columns, `weight k` bounds their combined exponent from
below, and the remaining columns each contribute `V`. -/
theorem pow_dvd_det_of_graded_columns
    {R K : Type*} [CommRing R] [CommRing K] [IsDomain K]
    {row basis : Type*} {minor : Type u} [Fintype basis] [Fintype minor] [DecidableEq minor]
    (embed : R →+* K) (hinj : Function.Injective embed)
    (p : R) (degree : basis → ℕ) (coeff : basis → row → R)
    (restrict : minor → row) (eval : minor → basis → R) (error : minor → minor → R)
    (V target : ℕ) (weight : ℕ → ℕ)
    (hweight : ∀ (selection : Type u) [Fintype selection] (pick : selection → basis),
      LinearIndependent K (fun j i => embed (coeff (pick j) i)) →
        weight (Fintype.card selection) ≤ ∑ j, degree (pick j))
    (hcutoff : ∀ k ≤ Fintype.card minor, target ≤
      weight k + (Fintype.card minor - k) * V) :
    p ^ target ∣ (Matrix.of fun i j =>
      (∑ a, p ^ degree a * eval j a * coeff a (restrict i)) + p ^ V * error j i).det := by
  classical
  -- Expand the transpose so the alternating map is applied to columns.
  rw [← Matrix.det_transpose]
  let column (j : minor) (a : Option basis) : minor → R :=
    a.elim (error j) (fun b i => coeff b (restrict i))
  let exponent (a : Option basis) : ℕ := a.elim V degree
  let scalar (j : minor) (a : Option basis) : R :=
    p ^ exponent a * a.elim 1 (eval j)
  change p ^ target ∣ Matrix.detRowAlternating
    (fun j i => (∑ a, p ^ degree a * eval j a * coeff a (restrict i)) + p ^ V * error j i)
  have hcolumns :
      (fun (j i : minor) => (∑ a, p ^ degree a * eval j a * coeff a (restrict i)) +
        p ^ V * error j i) = fun j => ∑ a, scalar j a • column j a := by
    funext j i
    simp [Fintype.sum_option, scalar, exponent, column, add_comm]
  rw [hcolumns]
  change p ^ target ∣ Matrix.detRowAlternating.toMultilinearMap (fun j => ∑ a, scalar j a • column j a)
  rw [Matrix.detRowAlternating.toMultilinearMap.map_sum]
  apply Finset.dvd_sum
  intro choose _
  change p ^ target ∣ Matrix.detRowAlternating (fun j => scalar j (choose j) • column j (choose j))
  rw [AlternatingMap.map_smul_univ]
  by_cases hind : LinearIndependent K (fun j i => embed (column j (choose j) i))
  · let chosen : Finset minor := univ.filter fun j => (choose j).isSome
    let pick (j : chosen) : basis :=
      (choose j).get (Finset.mem_filter.mp j.property).2
    have hpick (j : chosen) : choose j = some (pick j) :=
      (Option.some_get _).symm
    let restrictRows : (row → K) →ₗ[K] (minor → K) := {
      toFun v := v ∘ restrict
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    have hind' : LinearIndependent K (fun j i => embed (coeff (pick j) i)) := by
      apply LinearIndependent.of_comp restrictRows
      have hsub := hind.comp (fun j : chosen => j.val) Subtype.val_injective
      convert hsub using 1
      ext j i
      simp [Function.comp_def, restrictRows, column, hpick]
    have hsum : weight chosen.card ≤ ∑ j ∈ chosen, exponent (choose j) := by
      have hw := hweight chosen pick hind'
      rw [Fintype.card_coe] at hw
      rw [← Finset.sum_coe_sort]
      refine hw.trans (Finset.sum_le_sum fun j _ => ?_)
      simp [hpick j, exponent]
    have herr : ∑ j ∈ univ \ chosen, exponent (choose j) =
        (Fintype.card minor - chosen.card) * V := by
      rw [Finset.sum_congr rfl (g := fun _ => V)]
      · simp [Finset.card_sdiff_of_subset (Finset.subset_univ chosen)]
      intro j hj
      have hnone : choose j = none := by
        have hnot := (Finset.mem_sdiff.mp hj).2
        cases he : choose j with
        | none => rfl
        | some a => exact False.elim (hnot (by simp [chosen, he]))
      simp [exponent, hnone]
    have htotal : target ≤ ∑ j, exponent (choose j) := by
      calc
        target ≤ weight chosen.card + (Fintype.card minor - chosen.card) * V :=
          hcutoff _ (Finset.card_le_univ _)
        _ ≤ (∑ j ∈ chosen, exponent (choose j)) +
            (∑ j ∈ univ \ chosen, exponent (choose j)) := by
          rw [herr]
          exact Nat.add_le_add_right hsum _
        _ = _ := by rw [add_comm, Finset.sum_sdiff (Finset.subset_univ chosen)]
    simp only [smul_eq_mul, scalar, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow p htotal) _) _
  · have hzero : Matrix.detRowAlternating (fun j => column j (choose j)) = 0 := by
      apply hinj
      rw [map_zero]
      change embed (Matrix.of fun j => column j (choose j)).det = 0
      rw [RingHom.map_det]
      exact Matrix.detRowAlternating.map_linearDependent _ hind
    rw [hzero, smul_zero]
    exact dvd_zero _

/-- Undo the row factors of the selected minor, once for each row. -/
theorem pow_dvd_det_of_scaled_rows
    {R : Type*} [CommRing R] [IsDomain R]
    {minor : Type*} [Fintype minor] [DecidableEq minor]
    (p : R) (hp : p ≠ 0) (rowWeight : minor → ℕ) (A : Matrix minor minor R)
    (target : ℕ)
    (h : p ^ target ∣ (Matrix.of fun i j => p ^ rowWeight i * A i j).det) :
    p ^ (target - ∑ i, rowWeight i) ∣ A.det := by
  rw [Matrix.det_mul_column, Finset.prod_pow_eq_pow_sum] at h
  by_cases hw : (∑ i, rowWeight i) ≤ target
  · rw [← Nat.add_sub_of_le hw, pow_add] at h
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp)).mp h
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hw), pow_zero]
    exact one_dvd _

end Max.Arithmetic.PerturbedInterpolationDeterminant
