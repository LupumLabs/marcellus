import Mhd.Bridges.RankOneKypMomentBernsteinModel

/-! Linear forms in the pencil entries and their symmetric products. -/

namespace Mhd.RankOneKypMomentCover.Bernstein

open Mhd.Certificates.PositiveDefinite

/-- An integer coefficient for each pair of factor and coordinate. -/
abbrev Lin := Fin 4 → Fin 8 → ℤ

def atom (k : Fin 4) (i : Fin 8) : Lin :=
  fun l j => if l = k then if j = i then 1 else 0 else 0

noncomputable def value (a : Lin) (ρ t : ℝ) (x : Fin 8 → ℝ) : ℝ :=
  ∑ k, ∑ i, (a k i : ℝ) * scalar ρ t k * x i

/-- Symmetrizing the coordinate pair doubles the product on evaluation. -/
def product (a b : Lin) : Form :=
  fun k l i j => a k i * b l j + a k j * b l i

theorem value_atom (k : Fin 4) (i : Fin 8) (ρ t : ℝ) (x : Fin 8 → ℝ) :
    value (atom k i) ρ t x = scalar ρ t k * x i := by
  simp [value, atom, ite_mul]

theorem value_add (a b : Lin) (ρ t : ℝ) (x : Fin 8 → ℝ) :
    value (a + b) ρ t x = value a ρ t x + value b ρ t x := by
  simp only [value, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem value_sub (a b : Lin) (ρ t : ℝ) (x : Fin 8 → ℝ) :
    value (a - b) ρ t x = value a ρ t x - value b ρ t x := by
  simp only [value, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem value_smul (c : ℤ) (a : Lin) (ρ t : ℝ) (x : Fin 8 → ℝ) :
    value (c • a) ρ t x = c * value a ρ t x := by
  simp only [value, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem eval_add (A B : Form) (ρ t : ℝ) (x : Fin 8 → ℝ) :
    eval (A + B) ρ t x = eval A ρ t x + eval B ρ t x := by
  simp only [eval, quad, Pi.add_apply, Int.cast_add, add_mul, mul_add, Finset.sum_add_distrib]

private noncomputable def evalHom (ρ t : ℝ) (x : Fin 8 → ℝ) : Form →+ ℝ where
  toFun A := eval A ρ t x
  map_zero' := by simp [eval, quad]
  map_add' A B := eval_add A B ρ t x

theorem eval_sub (A B : Form) (ρ t : ℝ) (x : Fin 8 → ℝ) :
    eval (A - B) ρ t x = eval A ρ t x - eval B ρ t x :=
  map_sub (evalHom ρ t x) A B

theorem eval_smul (c : ℤ) (A : Form) (ρ t : ℝ) (x : Fin 8 → ℝ) :
    eval (c • A) ρ t x = c * eval A ρ t x := by
  rw [← zsmul_eq_mul]
  exact map_zsmul (evalHom ρ t x) c A

theorem eval_sum {ι : Type*} [Fintype ι] (f : ι → Form) (ρ t : ℝ) (x : Fin 8 → ℝ) :
    eval (∑ i, f i) ρ t x = ∑ i, eval (f i) ρ t x :=
  map_sum (evalHom ρ t x) f Finset.univ

private theorem quad_product (a b : Lin) (k l : Fin 4) (x : Fin 8 → ℝ) :
    quad (product a b k l) x =
      2 * ((∑ i, (a k i : ℝ) * x i) * (∑ j, (b l j : ℝ) * x j)) := by
  rw [two_mul, Finset.sum_mul_sum]
  conv_rhs => rhs; rw [Finset.sum_comm]
  simp only [quad, product, ← Finset.sum_add_distrib, Int.cast_add, Int.cast_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
    ring
  · rw [min_eq_right h, max_eq_left h]
    ring

theorem eval_product (a b : Lin) (ρ t : ℝ) (x : Fin 8 → ℝ) :
    eval (product a b) ρ t x = 2 * value a ρ t x * value b ρ t x := by
  rw [mul_assoc, value, value, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [quad_product, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Mhd.RankOneKypMomentCover.Bernstein
