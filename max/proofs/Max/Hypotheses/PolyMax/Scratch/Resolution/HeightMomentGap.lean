import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentShell

/-! # Two elementary gap estimates

For each equilibrium, choose a nearest site. Scaling the field by
the cube of the nearest distance gives an outer bound controlled
by the total signed charge. The inner bound only uses clearance of
that one site and does not require nonneutrality.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentGap

open Electrostatics SplitScale Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {j : Fin n}

def force (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i : Fin n) :=
  weight p q x i • (x-p i)

theorem size (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (i : Fin n) :
    ‖force p q x i‖ = |q i| / dist x (p i)^2 := by
  have pos := dist_pos.mpr (off i)
  rw [force,norm_smul,weight,Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos pos _),
    ← dist_eq_norm]
  field_simp

theorem inner (root : Equilibrium p q x) (sep : ∀ i, i ≠ j → 1 ≤ dist (p j) (p i))
    (sm : dist x (p j) ≤ 1/2) : |q j| / dist x (p j)^2 ≤ 4 * ∑ i, |q i| := by
  have eq : ∑ i ∈ univ.erase j, force p q x i = -force p q x j := by
    apply eq_neg_of_add_eq_zero_left
    rw [sum_erase_add _ _ (mem_univ _)]
    exact root.2
  rw [← size root.1, ← norm_neg, ← eq]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ univ.erase j, 4*|q i| := by
      apply sum_le_sum
      intro i hi
      rw [size root.1]
      have low : 1/2 ≤ dist x (p i) := by
        linarith [dist_triangle_left (p j) (p i) x,sep i (mem_erase.mp hi).1]
      apply le_trans (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) low 2))
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity

private theorem radial {r d D : ℝ} (rp : 0 < r) (lo : r ≤ d) (hi : d ≤ r+D) :
    |1-r^3/d^3| *d ≤ 3*D := by
  have dp := rp.trans_le lo
  have le := pow_le_pow_left₀ rp.le lo 3
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr le))]
  field_simp
  have bound : d^2+d*r+r^2 ≤ 3*d^2 := by nlinarith
  have cmp := mul_le_mul (sub_le_iff_le_add'.mpr hi) bound (by positivity) (by linarith)
  linarith only [cmp]

theorem single (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) {i : Fin n}
    (lo : dist x (p j) ≤ dist x (p i)) :
    ‖q i • (x-p j) - dist x (p j)^3 • force p q x i‖ ≤ 4*|q i| *dist (p j) (p i) := by
  let r := dist x (p j)
  let d := dist x (p i)
  have eq : q i • (x-p j) - r^3 • force p q x i =
      q i • ((p i-p j) + (1-r^3/d^3) • (x-p i)) := by
    unfold force weight d
    simp only [sub_smul,one_smul,smul_add,smul_sub,smul_smul]
    module
  rw [eq,norm_smul,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)).trans
  rw [norm_smul,Real.norm_eq_abs,← dist_eq_norm,← dist_eq_norm,dist_comm (p i)]
  have b := radial (dist_pos.mpr (off j)) lo (dist_triangle x (p j) (p i))
  unfold r d
  linarith only [mul_le_mul_of_nonneg_left b (abs_nonneg (q i))]

theorem outer (root : Equilibrium p q x) (lo : ∀ i, dist x (p j) ≤ dist x (p i))
    {D : ℝ} (hi : ∀ i, dist (p j) (p i) ≤ D) :
    |∑ i, q i| * dist x (p j) ≤ 4*D*∑ i, |q i| := by
  have eq : ∑ i, (q i • (x-p j) - dist x (p j)^3 • force p q x i) =
      (∑ i, q i) • (x-p j) := by
    rw [sum_sub_distrib,← smul_sum,← sum_smul,
      show ∑ i, force p q x i = 0 from root.2,smul_zero,sub_zero]
  rw [← Real.norm_eq_abs,dist_eq_norm,← norm_smul,← eq,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  exact (single root.1 q (lo i)).trans
    ((mul_le_mul_of_nonneg_left (hi i) (by positivity)).trans_eq (by ring))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentGap
