import Max.Hypotheses.PolyMax.Parabola.Count
import Max.Hypotheses.PolyMax.Projective.Level.Cut

/-! # Five charges on the parabola

A polynomial of degree at most four is determined by its values at five
nodes, and its cubic coefficient is a fixed linear combination of them.
The three rows leave a one-parameter family of quartics, which that
combination cuts in at most four points. No regularity is assumed.
-/

namespace Max.Hypotheses.PolyMax.Parabola

open Electrostatics Polynomial Set
open scoped Classical

set_option autoImplicit false
noncomputable section

open Challenge Projective.Moments Finset

variable {t c : Fin 5 → ℝ} {Q : ℝ[X]}

/-- The coefficient of each node value in the cubic coefficient. -/
def cubicWeight (t : Fin 5 → ℝ) (j : Fin 5) : ℝ :=
  Lagrange.nodalWeight univ t j * (t j - ∑ l, t l)

/-- The cubic coefficient of a polynomial of degree at most four from its
values at five distinct nodes. -/
theorem cubic_nodes (inj : Function.Injective t) (deg : Q.natDegree < 5) :
    Q.coeff 3 = ∑ j, cubicWeight t j * Q.eval (t j) := by
  have small : Q.degree < (univ : Finset (Fin 5)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast deg)
  have basis (j : Fin 5) : (Lagrange.basis univ t j).coeff 3 = cubicWeight t j := by
    have size : (univ.erase j : Finset (Fin 5)).card = 4 := by
      rw [card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin]
    have top := prod_X_sub_C_coeff_card_pred (univ.erase j) t (by rw [size]; norm_num)
    rw [size] at top
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (mem_univ j),
      ← Lagrange.nodal_erase_eq_nodal_div (mem_univ j),coeff_C_mul,Lagrange.nodal,top,
      cubicWeight,← add_sum_erase univ t (mem_univ j)]
    ring
  conv_lhs => rw [Lagrange.eq_interpolate inj.injOn small]
  rw [Lagrange.interpolate_apply,finsetSum_coeff]
  exact sum_congr rfl fun j _ => by
    rw [coeff_C_mul,basis j]
    ring

/-- The cubic coefficient is a nonzero condition on the node values. -/
theorem cubicWeight_ne (inj : Function.Injective t) : cubicWeight t ≠ 0 := by
  intro zero
  have all (j : Fin 5) : t j = ∑ l, t l := by
    have h : Lagrange.nodalWeight univ t j * (t j - ∑ l, t l) = 0 := congrFun zero j
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      (Lagrange.nodalWeight_ne_zero inj.injOn (mem_univ j)))
  exact absurd (inj ((all 0).trans (all 1).symm)) (by decide)

/-- Five nonzero charges at distinct parameters have at most four physical
quartics. -/
theorem five_physical (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0) :
    (physical t c).encard ≤ 4 := by
  have sub : physical t c ⊆
      {Q ∈ Phase.rows t c (3/2) 2 3 | ∑ j, cubicWeight t j * Q.eval (t j) = 0} := by
    intro Q h
    refine ⟨h.1,?_⟩
    rw [← cubic_nodes inj (by rw [h.1.2.1]; norm_num)]
    exact h.2.1
  have cut := Level.cut (k := 3) (b := 2) inj nz (by norm_num : (0:ℝ) < 3/2) (by norm_num)
    (cubicWeight_ne inj)
  exact (Set.encard_le_encard sub).trans (cut.trans (by norm_num))

/-- They have at most eight equilibria off the plane of the parabola. -/
theorem five_bound (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0) :
    (outside t c).encard ≤ 8 := by
  rw [outside_count]
  calc 2 * (physical t c).encard ≤ 2 * 4 := mul_le_mul_right (five_physical inj nz) 2
    _ = 8 := by norm_num

end
end Max.Hypotheses.PolyMax.Parabola
