import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The integer discriminant bounds the Vandermonde determinant of distinct roots from below.

`f : ℤ[X]` of degree `t ≥ 1` with leading coefficient `a`, factored over `ℂ` as
`a ∏ (X - r i)` with `r` injective. The resultant of `f` and `f'` is `± a disc f` (Mathlib,
`resultant_deriv`) and, over `ℂ`, `a^(t - 1) ∏ f'(r i)` (`resultant_eq_prod_eval`), where
`f'(r i) = a ∏_{j ≠ i} (r i - r j)`. Distinct roots make it nonzero, so the integer `disc f` is
nonzero and `|disc f| = |a|^(2t - 2) |det V|^2 ≥ 1`, `V` the Vandermonde matrix of `r`. -/

namespace Navier.Semantics.UnitSign.Separation

open Polynomial Matrix Finset

set_option autoImplicit false

noncomputable section

/-- The derivative of `∏ (X - r j)` at a node `r i` is `∏_{j ≠ i} (r i - r j)`. -/
theorem eval_derivative_prod_X_sub_C {t : ℕ} (r : Fin t → ℂ) (i : Fin t) :
    (derivative (∏ j, (X - C (r j)))).eval (r i) = ∏ j ∈ univ.erase i, (r i - r j) := by
  classical
  rw [derivative_prod_finset, eval_finsetSum, Finset.sum_eq_single i]
  · simp [eval_prod]
  · intro b _ hb
    rw [eval_mul, eval_prod]
    apply mul_eq_zero_of_left
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hb, mem_univ i⟩) (by simp)
  · simp

/-- `|det V|^2` is the product of `|r i - r j|` over ordered pairs `i ≠ j`. -/
theorem norm_det_vandermonde_sq {t : ℕ} (r : Fin t → ℂ) :
    ‖(vandermonde r).det‖ ^ 2 = ∏ i, ∏ j ∈ univ.erase i, ‖r i - r j‖ := by
  classical
  set g : Fin t → Fin t → ℝ := fun i j => ‖r j - r i‖
  have hsplit (i : Fin t) : ∏ j ∈ univ.erase i, ‖r i - r j‖ =
      (∏ j ∈ Ioi i, g i j) * ∏ j ∈ Iio i, g j i := by
    have hU : univ.erase i = Ioi i ∪ Iio i := by
      ext j
      simp only [mem_erase, mem_univ, and_true, mem_union, mem_Ioi, mem_Iio]
      exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩
    rw [hU, prod_union (disjoint_left.mpr fun j h1 h2 =>
      lt_asymm (mem_Ioi.mp h1) (mem_Iio.mp h2))]
    congr 1
    · exact prod_congr rfl fun j _ => norm_sub_rev _ _
  have hswap : ∏ i, ∏ j ∈ Iio i, g j i = ∏ j, ∏ i ∈ Ioi j, g j i :=
    prod_comm' fun i j => by simp only [mem_univ, mem_Iio, mem_Ioi, true_and, and_true]
  rw [prod_congr rfl fun i _ => hsplit i, prod_mul_distrib, hswap, det_vandermonde, norm_prod,
    sq]
  simp_rw [norm_prod]
  rfl

/-- Distinct complex roots of a positive-degree integer polynomial: the Vandermonde
determinant times `|a|^(t - 1)` is at least `1`. -/
theorem one_le_lead_pow_mul_vandermonde (f : ℤ[X]) {t : ℕ} (ht : f.natDegree = t) (h1 : 0 < t)
    (r : Fin t → ℂ) (hr : Function.Injective r)
    (hF : f.map (Int.castRingHom ℂ) = C (f.leadingCoeff : ℂ) * ∏ i, (X - C (r i))) :
    1 ≤ ‖(f.leadingCoeff : ℂ)‖ ^ (t - 1) * ‖(vandermonde r).det‖ := by
  classical
  set F := f.map (Int.castRingHom ℂ) with hFdef
  set a : ℂ := (f.leadingCoeff : ℂ) with ha_def
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at ht
    omega
  have ha : a ≠ 0 := by
    rw [ha_def]
    exact_mod_cast leadingCoeff_ne_zero.mpr hf0
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have hFdeg : F.natDegree = t := by rw [hFdef, natDegree_map_eq_of_injective hinj, ht]
  have hFlead : F.leadingCoeff = a := by
    rw [hFdef, leadingCoeff_map_of_injective hinj]
    rfl
  have hprod : ∏ i, (X - C (r i)) = ((univ.val.map r).map fun z => X - C z).prod := by
    rw [Multiset.map_map]
    rfl
  have hroots : F.roots = univ.val.map r := by
    rw [hF, roots_C_mul _ ha, hprod, roots_multiset_prod_X_sub_C]
  have hderiv (i : Fin t) :
      (derivative F).eval (r i) = a * ∏ j ∈ univ.erase i, (r i - r j) := by
    rw [hF, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C,
      eval_derivative_prod_X_sub_C]
  have hdegF' : (derivative F).natDegree ≤ t - 1 := by
    rw [← hFdeg]
    exact natDegree_derivative_le F
  have hres := resultant_eq_prod_eval F (derivative F) (t - 1) hdegF' (IsAlgClosed.splits F)
  rw [hFdeg, hFlead, hroots, Multiset.map_map, Finset.prod_map_val] at hres
  simp only [Function.comp_apply, hderiv, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin] at hres
  have hint : resultant F (derivative F) t (t - 1) =
      ((resultant f (derivative f) t (t - 1) : ℤ) : ℂ) := by
    rw [hFdef, derivative_map, resultant_map_map]
    rfl
  have hdeg : 0 < f.degree := by
    rw [degree_eq_natDegree hf0, ht]
    exact_mod_cast h1
  have hdisc := resultant_deriv hdeg
  rw [ht] at hdisc
  rw [hint, hdisc] at hres
  push_cast at hres
  set P : ℂ := ∏ i, ∏ j ∈ univ.erase i, (r i - r j)
  have hP : P ≠ 0 := prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => (mem_erase.mp hj).1 (hr h).symm
  have hkey : ((-1) ^ (t * (t - 1) / 2) * (f.discr : ℂ)) = a ^ (2 * t - 2) * P := by
    have h2 : a * ((-1) ^ (t * (t - 1) / 2) * (f.discr : ℂ)) = a * (a ^ (2 * t - 2) * P) := by
      have e : 2 * t - 2 + 1 = t - 1 + t := by omega
      calc a * ((-1) ^ (t * (t - 1) / 2) * (f.discr : ℂ))
          = (-1) ^ (t * (t - 1) / 2) * a * (f.discr : ℂ) := by ring
        _ = a ^ (t - 1) * (a ^ t * P) := hres
        _ = a ^ (2 * t - 2 + 1) * P := by rw [e, pow_add]; ring
        _ = a * (a ^ (2 * t - 2) * P) := by rw [pow_succ]; ring
    exact mul_left_cancel₀ ha h2
  have hdisc0 : f.discr ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, mul_zero] at hkey
    exact mul_ne_zero (pow_ne_zero _ ha) hP hkey.symm
  have hnorm := congrArg (‖·‖) hkey
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_intCast]
    at hnorm
  have hone : (1 : ℝ) ≤ |(f.discr : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hdisc0
  have hPn : ‖P‖ = ‖(vandermonde r).det‖ ^ 2 := by
    rw [norm_det_vandermonde_sq, norm_prod]
    simp_rw [norm_prod]
  rw [hPn] at hnorm
  have hsq : (1 : ℝ) ≤ (‖a‖ ^ (t - 1) * ‖(vandermonde r).det‖) ^ 2 := by
    rw [mul_pow, ← pow_mul, show (t - 1) * 2 = 2 * t - 2 by omega]
    linarith
  by_contra hlt
  push Not at hlt
  have := pow_lt_one₀ (by positivity) hlt (two_ne_zero)
  linarith

end

end Navier.Semantics.UnitSign.Separation

/-- info: 'Navier.Semantics.UnitSign.Separation.norm_det_vandermonde_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.norm_det_vandermonde_sq

/-- info: 'Navier.Semantics.UnitSign.Separation.one_le_lead_pow_mul_vandermonde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.one_le_lead_pow_mul_vandermonde
