import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.Electrostatics.CoulombDerivative
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Two opposing sites and three positive sites in a plane

The horizontal moments have opposite sign rules. In particular all
off-plane equilibria lie on the vertical axis.
-/

namespace Max.Hypotheses.PolyMax.Balance.Control

open Electrostatics

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def sites : Fin 5 → Space :=
  ![!₂[1, 0, 0], !₂[-1, 0, 0], !₂[0, 4, 0], !₂[0, -4, 0], 0]

def charges : Fin 5 → ℝ := ![-1, -1, 1, 1, 1]

def axis (t : ℝ) : Space := !₂[0, 0, t]

theorem site₄ : sites 4 = 0 := rfl
theorem charge₄ : charges 4 = 1 := rfl

attribute [local simp] site₄ charge₄

theorem unit_charge (i : Fin 5) : |charges i| = 1 := by
  fin_cases i <;> norm_num [charges]

theorem injective : Function.Injective sites := by
  intro i j h
  have h₁ := congrArg (fun x : Space => x 0) h
  have h₂ := congrArg (fun x : Space => x 1) h
  fin_cases i <;> fin_cases j <;>
    first | rfl | solve | norm_num [sites] at h₁ | norm_num [sites] at h₂

theorem negative_iff (i : Fin 5) : charges i < 0 ↔ i = 0 ∨ i = 1 := by
  fin_cases i <;> norm_num [charges]

theorem nonzero (i : Fin 5) : charges i ≠ 0 := by fin_cases i <;> norm_num [charges]

theorem noncollinear : ¬ Collinear ℝ (Set.range sites) := by
  intro hc
  obtain ⟨v, h⟩ := (collinear_iff_of_mem (Set.mem_range_self (f := sites) 0)).mp hc
  obtain ⟨r, hr⟩ := h (sites 1) (Set.mem_range_self _)
  obtain ⟨s, hs⟩ := h (sites 2) (Set.mem_range_self _)
  have a := congrArg (fun x : Space => x 0) hr
  have b := congrArg (fun x : Space => x 1) hr
  have c := congrArg (fun x : Space => x 1) hs
  norm_num [sites] at a b c
  rcases b with h | h
  · norm_num [h] at a
  · norm_num [h] at c

theorem plane (x : Space) (hx : x ∈ affineSpan ℝ (Set.range sites)) : x 2 = 0 := by
  let L : Space →ₗ[ℝ] ℝ := (EuclideanSpace.proj 2).toLinearMap
  have sub : affineSpan ℝ (Set.range sites) ≤ (LinearMap.ker L).toAffineSubspace := by
    apply affineSpan_le.mpr
    rintro _ ⟨i, rfl⟩
    change sites i 2 = 0
    fin_cases i <;> rfl
  exact sub hx

theorem proper : affineSpan ℝ (Set.range sites) ≠ ⊤ := by
  intro h
  have bad := plane (axis 1) (by rw [h]; exact AffineSubspace.mem_top ℝ _ _)
  exact one_ne_zero bad

def radius (x : Space) (i : Fin 5) : ℝ := dist x (sites i)

theorem radius_sq (x : Space) (i : Fin 5) :
    radius x i ^ 2 =
      (x 0 - sites i 0) ^ 2 + (x 1 - sites i 1) ^ 2 + x 2 ^ 2 := by
  have h : sites i 2 = 0 := by fin_cases i <;> rfl
  simp [radius, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h]

theorem radius_pos {x : Space} (hx : Equilibrium sites charges x) (i : Fin 5) :
    0 < radius x i := dist_pos.mpr (hx.1 i)

theorem radius_nonneg (x : Space) (i : Fin 5) : 0 ≤ radius x i := dist_nonneg

theorem radii (x : Space) :
    radius x 1 ^ 2 - radius x 0 ^ 2 = 4 * x 0 ∧
    radius x 3 ^ 2 - radius x 2 ^ 2 = 16 * x 1 := by
  simp only [radius_sq]
  norm_num [sites]
  constructor <;> ring

def total (x : Space) : ℝ := ∑ i, weight sites charges x i

theorem total_eq (x : Space) :
    total x =
      -(1 / radius x 0 ^ 3 + 1 / radius x 1 ^ 3) +
      (1 / radius x 2 ^ 3 + 1 / radius x 3 ^ 3) + 1 / radius x 4 ^ 3 := by
  simp only [total, weight, Fin.sum_univ_five, charge₄]
  simp [charges, radius, div_eq_mul_inv]
  ring

theorem components (x : Space) :
    field sites charges x 0 =
      total x * x 0 + (1 / radius x 0 ^ 3 - 1 / radius x 1 ^ 3) ∧
    field sites charges x 1 =
      total x * x 1 - 4 * (1 / radius x 2 ^ 3 - 1 / radius x 3 ^ 3) ∧
    field sites charges x 2 = total x * x 2 := by
  rw [field_eq, ← total]
  rw [Fin.sum_univ_five]
  simp only [weight, radius, charge₄, site₄]
  norm_num [charges, sites, div_eq_mul_inv]
  constructor <;> ring

private theorem pair_sign {r s t b : ℝ} (hr : 0 < r) (hs : 0 < s) (hb : 0 < b)
    (eq : s ^ 2 - r ^ 2 = b * t) (ht : t ≠ 0) :
    0 < (1 / r ^ 3 - 1 / s ^ 3) * t := by
  rcases ht.lt_or_gt with ht | ht
  · have h : s < r := (sq_lt_sq₀ hs.le hr.le).mp (by linarith [mul_neg_of_pos_of_neg hb ht])
    exact mul_pos_of_neg_of_neg (sub_neg.mpr
      (one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ h hs.le (by decide)))) ht
  · have h : r < s := (sq_lt_sq₀ hr.le hs.le).mp (by linarith [mul_pos hb ht])
    exact mul_pos (sub_pos.mpr
      (one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ h hr.le (by decide)))) ht

variable {x : Space}

theorem total_neg (hx : Equilibrium sites charges x) (h : x 0 ≠ 0) : total x < 0 := by
  have e := (components x).1
  rw [hx.2, PiLp.zero_apply] at e
  have a := pair_sign (radius_pos hx 0) (radius_pos hx 1) (by norm_num) (radii x).1 h
  apply neg_of_mul_neg_left _ (sq_nonneg (x 0))
  linarith [congrArg (fun t : ℝ => t * x 0) e]

theorem total_pos (hx : Equilibrium sites charges x) (h : x 1 ≠ 0) : 0 < total x := by
  have e := (components x).2.1
  rw [hx.2, PiLp.zero_apply] at e
  have a := pair_sign (radius_pos hx 2) (radius_pos hx 3) (by norm_num) (radii x).2 h
  apply pos_of_mul_pos_left _ (sq_nonneg (x 1))
  linarith [congrArg (fun t : ℝ => t * x 1) e]

theorem total_zero (hx : Equilibrium sites charges x) (h : x 2 ≠ 0) : total x = 0 := by
  have e := (components x).2.2
  rw [hx.2, PiLp.zero_apply] at e
  exact (mul_eq_zero.mp e.symm).resolve_right h

end
end Max.Hypotheses.PolyMax.Balance.Control
