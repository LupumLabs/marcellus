import Max.Hypotheses.PolyMax.Index.Degree
import Max.Hypotheses.Electrostatics.CoulombDerivative
import Mathlib.Tactic.FinCases

/-! # A neutral configuration with vanishing dipole

Three charges of strengths 1, 1 and −2 at opposite unit vectors and
their midpoint have no equilibria. Hence the index formula for zero mass
and nonzero dipole cannot be extended to all regular neutral systems.
-/

namespace Max.Hypotheses.PolyMax.Index

open Electrostatics

set_option autoImplicit false
noncomputable section

namespace NeutralExample

def sites (e : Space) : Fin 3 → Space := ![e, -e, 0]

def charges : Fin 3 → ℝ := ![1, 1, -2]

private def pole (t : ℝ) := t / |t| ^ 3

private theorem pole_pos {t : ℝ} (h : 0 < t) : pole t = 1 / t ^ 2 := by
  rw [pole, abs_of_pos h]
  field_simp

private theorem pole_neg (t : ℝ) : pole (-t) = -pole t := by simp [pole, neg_div]

private theorem axis_pos {t : ℝ} (ht : 0 < t) (h : t ≠ 1) :
    pole (t - 1) + pole (t + 1) ≠ 2 * pole t := by
  rw [pole_pos ht, pole_pos (by linarith : 0 < t + 1)]
  rcases h.lt_or_gt with lt | gt
  · have hn : pole (t - 1) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (pow_pos (abs_pos.mpr (sub_ne_zero.mpr h)) _)
    have le : 1 / (t + 1) ^ 2 < 1 / t ^ 2 :=
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    linarith [show 0 < 1 / t ^ 2 by positivity]
  · have hs : 0 < t - 1 := sub_pos.mpr gt
    rw [pole_pos hs]
    intro eq
    field_simp at eq
    nlinarith

private theorem axis {t : ℝ} (ht : t ≠ 0) (h₁ : t ≠ 1) (h₂ : t ≠ -1) :
    pole (t - 1) + pole (t + 1) ≠ 2 * pole t := by
  rcases ht.lt_or_gt with lt | gt
  · intro h
    apply axis_pos (neg_pos.mpr lt) (fun _ => h₂ (by linarith))
    rw [show -t - 1 = -(t + 1) by ring, show -t + 1 = -(t - 1) by ring,
      pole_neg, pole_neg, pole_neg]
    linarith
  exact axis_pos gt h₁

private theorem reciprocal {a b : ℝ} (h : 1 / a ^ 3 = 1 / b ^ 3) : a = b := by
  rw [one_div, one_div, inv_inj] at h
  exact (show Odd 3 by decide).pow_injective h

theorem no_equilibrium {e : Space} (unit : ‖e‖ = 1) (x : Space) :
    ¬ Equilibrium (sites e) charges x := by
  rintro ⟨away, eq⟩
  have ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; simp)
  let a := 1 / dist x e ^ 3
  let b := 1 / dist x (-e) ^ 3
  let c := 1 / ‖x‖ ^ 3
  have line : (a + b - 2 * c) • x = (a - b) • e := by
    rw [field_eq, sub_eq_zero] at eq
    rw [sub_smul a b]
    simpa [sites, charges, weight, Fin.sum_univ_three, a, b, c,
      sub_eq_add_neg, div_eq_mul_inv] using eq
  have mass : a + b - 2 * c ≠ 0 := by
    intro h
    rw [h, zero_smul, eq_comm, smul_eq_zero, or_iff_left ne, sub_eq_zero] at line
    have da : dist x e = ‖x‖ := reciprocal (show a = c by linarith)
    have db : dist x (-e) = ‖x‖ := reciprocal (show b = c by linarith)
    have ha := congrArg (fun t : ℝ => t ^ 2) da
    have hb := congrArg (fun t : ℝ => t ^ 2) db
    simp only [dist_eq_norm, norm_sub_sq_real, inner_neg_right, norm_neg, unit] at ha hb
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, x = t • e := by
    refine ⟨(a + b - 2 * c)⁻¹ * (a - b), ?_⟩
    rw [mul_smul, ← line, inv_smul_smul₀ mass]
  have h₀ : t ≠ 0 := fun h => away 2 (by rw [ht, h, zero_smul]; rfl)
  have h₁ : t ≠ 1 := fun h => away 0 (by rw [ht, h, one_smul]; rfl)
  have h₂ : t ≠ -1 := fun h => away 1 (by rw [ht, h, neg_one_smul]; rfl)
  rw [ht, smul_smul] at line
  have d := smul_left_injective ℝ ne line
  have ha : dist x e = |t - 1| := by
    rw [ht, dist_eq_norm, ← show (t - 1) • e = t • e - e by rw [sub_smul, one_smul],
      norm_smul, unit, mul_one, Real.norm_eq_abs]
  have hb : dist x (-e) = |t + 1| := by
    rw [ht, dist_eq_norm, sub_neg_eq_add,
      ← show (t + 1) • e = t • e + e by rw [add_smul, one_smul],
      norm_smul, unit, mul_one, Real.norm_eq_abs]
  have hc : ‖x‖ = |t| := by rw [ht, norm_smul, unit, mul_one, Real.norm_eq_abs]
  apply axis h₀ h₁ h₂
  simp only [a, b, c, ha, hb, hc] at d
  unfold pole
  linear_combination d

end NeutralExample

open NeutralExample in
/-- The unsupported case of the signed identity fails even with every
equilibrium regular and only three distinct sites. -/
theorem neutral_example :
    ∃ (p : Fin 3 → Space) (q : Fin 3 → ℝ), Function.Injective p ∧ (∀ i, q i ≠ 0) ∧
      (∑ i, q i) = 0 ∧ (∑ i, q i • p i) = 0 ∧ (∀ x, ¬ Equilibrium p q x) ∧
      (∑ i, orientation (q i)) ≠ orientation (∑ i, q i) := by
  let e : Space := EuclideanSpace.single 0 1
  have unit : ‖e‖ = 1 := by simp [e]
  refine ⟨sites e, charges, ?_, ?_, ?_, ?_, no_equilibrium unit, ?_⟩
  · intro i j h
    have eq := congrArg (fun v : Space => v 0) h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [sites, e] at eq
  · intro i
    fin_cases i <;> norm_num [charges]
  · rw [Fin.sum_univ_three]
    change (1 : ℝ) + 1 + -2 = 0
    norm_num
  · simp [charges, sites, Fin.sum_univ_three]
  · rw [Fin.sum_univ_three, Fin.sum_univ_three]
    change orientation 1 + orientation 1 + orientation (-2) ≠ orientation (1 + 1 + -2)
    norm_num [orientation]

end
end Max.Hypotheses.PolyMax.Index
