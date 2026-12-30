import Max.Hypotheses.Electrostatics.Coulomb
import Max.Hypotheses.PolyMax.Balance.Secant

/-! # Rigidity of the distance profile with one opposing sign

Normalize each candidate by its distance to the distinguished label.
The difference of two squared profiles is a scalar multiple of squared
distance from this label minus one linear functional. Its moments vanish
at exceptional equilibria.
-/

namespace Max.Hypotheses.PolyMax.Balance

open Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
private theorem triangle {x c : V} {a : ℝ} (ha : 0 < a) (eq : dist x c * a = 1)
    (w : V) :
    |dist x w * a - dist c w * a| ≤ 1 ∧ 1 ≤ dist x w * a + dist c w * a := by
  constructor
  · rw [← sub_mul, abs_mul, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_right (abs_dist_sub_le x c w) ha.le).trans eq.le
  rw [← add_mul, dist_comm c w]
  exact eq.ge.trans (mul_le_mul_of_nonneg_right (dist_triangle x w c) ha.le)

private theorem expand {x c : V} {a : ℝ} (eq : dist x c * a = 1) (w : V) :
    (dist x w * a) ^ 2 =
      1 + a ^ 2 * dist c w ^ 2 - ⟪w - c, (2 * a ^ 2) • (x - c)⟫ := by
  rw [dist_comm x w, dist_comm c w, real_inner_smul_right,
    dist_eq_norm, dist_eq_norm, ← sub_sub_sub_cancel_right w x c, mul_pow,
    norm_sub_sq_real (w - c) (x - c)]
  rw [dist_eq_norm] at eq
  have h := congrArg (fun t : ℝ => t ^ 2) eq
  linarith

variable [Fintype ι] {p : ι → V} {q : ι → ℝ} {x y : V} {j : ι}

private theorem moments_of_exceptional (ex : Exceptional p q x) (c z : V) (a b : ℝ) :
    Moments (fun i => b * q i) (fun i => dist x (p i) * a) (fun i => ⟪p i - c, z⟫) := by
  obtain ⟨_, mass, center⟩ := (exceptional_iff p q x).mp ex
  have h : ∑ i, weight p q x i * ⟪p i - c, z⟫ = 0 := by
    simp_rw [← real_inner_smul_left, ← sum_inner, smul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_smul, mass, center, zero_smul, sub_zero,
      inner_zero_left]
  have eq (i : ι) :
      b * q i / (dist x (p i) * a) ^ 3 = b / a ^ 3 * weight p q x i := by
    unfold weight
    rw [mul_pow, div_mul_div_comm, mul_comm (a ^ 3)]
  unfold Moments
  simp_rw [eq, mul_assoc, ← Finset.mul_sum, mass, h, mul_zero, and_self]

/-- In any real inner product space, two exceptional equilibria with one
opposing charge have the same distance to every site. -/
theorem dist_eq [Nontrivial ι] (hp : Function.Injective p) (hq : ∀ i, i ≠ j → q i * q j < 0)
    (hx : Exceptional p q x) (hy : Exceptional p q y) (i : ι) :
    dist x (p i) = dist y (p i) := by
  let a := (dist x (p j))⁻¹
  let b := (dist y (p j))⁻¹
  let z := (2 * b ^ 2) • (y - p j) - (2 * a ^ 2) • (x - p j)
  have ha : 0 < a := inv_pos.mpr (dist_pos.mpr (hx.1.1 j))
  have hb : 0 < b := inv_pos.mpr (dist_pos.mpr (hy.1.1 j))
  have ex : dist x (p j) * a = 1 := mul_inv_cancel₀ (dist_ne_zero.mpr (hx.1.1 j))
  have ey : dist y (p j) * b = 1 := mul_inv_cancel₀ (dist_ne_zero.mpr (hy.1.1 j))
  have signs (k : ι) (hk : k ≠ j) : 0 < -q j * q k := by
    rw [neg_mul, mul_comm, neg_pos]
    exact hq k hk
  have link (k : ι) :
      (dist y (p k) * b) ^ 2 - (dist x (p k) * a) ^ 2 =
      (b ^ 2 - a ^ 2) * dist (p j) (p k) ^ 2 - ⟪p k - p j, z⟫ := by
    unfold z
    rw [expand ex, expand ey, inner_sub_right]
    ring
  obtain ⟨hab, eq⟩ := profiles (r := fun k => dist (p j) (p k))
    (u := fun k => dist x (p k) * a) (v := fun k => dist y (p k) * b)
    (D := fun k => ⟪p k - p j, z⟫)
    signs ha hb (fun k hk => dist_pos.mpr (hp.ne hk.symm))
    (fun k => mul_pos (dist_pos.mpr (hx.1.1 k)) ha)
    (fun k => mul_pos (dist_pos.mpr (hy.1.1 k)) hb)
    (dist_self _) (ex.trans ey.symm) (fun k => (triangle ha ex (p k)).1)
    (fun k => (triangle hb ey (p k)).1) (fun k => (triangle ha ex (p k)).2)
    (fun k => (triangle hb ey (p k)).2) link
    (moments_of_exceptional hx (p j) z a (-q j)) (moments_of_exceptional hy (p j) z b (-q j))
  have h : dist x (p i) * a = dist y (p i) * b := congrFun eq i
  rw [hab] at h
  exact mul_right_cancel₀ hb.ne' h

end
end Max.Hypotheses.PolyMax.Balance
