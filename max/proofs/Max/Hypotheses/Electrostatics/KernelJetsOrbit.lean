import Max.Hypotheses.Electrostatics.KernelJetsSymmetryBasic

/-! # A positive measure annihilating the fourth and sixth layers

Average over sign changes and exchange of the horizontal coordinates.
The four orbits lie on the meridians or the two latitudes at height ±1/3.
Each orbit contributes 16 terms, including repetitions. Its total weight
is 16 times the corresponding entry of `mass`.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Cubic

set_option autoImplicit false
noncomputable section

open JetControl
open scoped RealInnerProductSpace

namespace Orbit

/- The two summands for each row come from exchanging the horizontal
coordinates. Here x, y and z are the squared coordinates of the test direction. -/
private def weighted (Q : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) :=
  1024 * (Q x 0 0 + Q 0 y 0) +
    1125 * (Q (8 / 15 * x) 0 (7 / 15 * z) + Q 0 (8 / 15 * y) (7 / 15 * z)) +
    70 * (Q 0 0 z + Q 0 0 z) +
    1701 * (Q (4 / 9 * x) (4 / 9 * y) (1 / 9 * z) + Q (4 / 9 * x) (4 / 9 * y) (1 / 9 * z))

private theorem weighted_four (x y z : ℝ) (h : x + y + z = 1) :
    weighted Q₄ x y z = 0 := by
  unfold weighted Q₄ m₄ m₂
  linear_combination 23520 * (3 * x + 3 * y + z - 1) * h

private theorem weighted_six (x y z : ℝ) (h : x + y + z = 1) :
    weighted Q₆ x y z = 0 := by
  unfold weighted Q₆ m₆ m₄ m₂
  linear_combination
    3920 * (11 * (x + y + z) * (4 * x + 4 * y + z) - 37 * (x + y) - 16 * z + 5) * h

private abbrev Row := Fin 4 × Bool

private def base : Fin 4 → ℝ × ℝ × ℝ :=
  ![(1, 0, 0), (Real.sqrt (8 / 15), 0, Real.sqrt (7 / 15)), (0, 0, 1), (2 / 3, 2 / 3, 1 / 3)]

private def seed (i : Row) : ℝ × ℝ × ℝ :=
  let p := base i.1
  if i.2 then p else (p.2.1, p.1, p.2.2)

private def mass : Fin 4 → ℝ := ![1024, 1125, 70, 1701]

private theorem mass_pos (i : Fin 4) : 0 < mass i := by
  fin_cases i <;> norm_num [mass, Matrix.cons_val_two, Matrix.cons_val_three]

private theorem seed_spec (i : Row) :
    (seed i).1 ^ 2 + (seed i).2.1 ^ 2 + (seed i).2.2 ^ 2 = 1 ∧
    ((seed i).1 * (seed i).2.1 = 0 ∨ (seed i).2.2 ^ 2 = 1 / 9) := by
  rcases i with ⟨k, b⟩
  fin_cases k <;> cases b <;>
    norm_num [seed, base, Matrix.cons_val_two, Matrix.cons_val_three, Real.sq_sqrt, div_pow]

private def node (i : Row × Signs) : UnitNode Ambient :=
  ⟨!₂[sign i.2.1 * (seed i.1).1, sign i.2.2.1 * (seed i.1).2.1,
      sign i.2.2.2 * (seed i.1).2.2], by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simpa [mul_pow, sign_sq, Matrix.cons_val_two] using (seed_spec i.1).1⟩

private theorem support (i : Row × Signs) :
    xy (node i).val = 0 ∨ (node i).val 2 ^ 2 = 1 / 9 := by
  rcases (seed_spec i.1).2 with h | h
  · left
    change sign i.2.1 * (seed i.1).1 * (sign i.2.2.1 * (seed i.1).2.1) = 0
    rw [mul_mul_mul_comm, h, mul_zero]
  · right
    change (sign i.2.2.2 * (seed i.1).2.2) ^ 2 = 1 / 9
    rw [mul_pow, sign_sq, one_mul, h]

private theorem node_inner (i : Row) (s : Signs) (z : Ambient) :
    ⟪(node (i, s)).val, z⟫ = sign s.1 * ((seed i).1 * z 0) +
      sign s.2.1 * ((seed i).2.1 * z 1) + sign s.2.2 * ((seed i).2.2 * z 2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply, ← mul_assoc]
  rfl

private theorem weighted_sum (P : ℝ → ℝ) (Q : ℝ → ℝ → ℝ → ℝ)
    (h : ∀ x y z, signedSum P x y z = Q (x ^ 2) (y ^ 2) (z ^ 2)) (z : Ambient) :
    ∑ i : Row × Signs, mass i.1.1 * P ⟪(node i).val, z⟫ =
      weighted Q (z 0 ^ 2) (z 1 ^ 2) (z 2 ^ 2) := by
  rw [Fintype.sum_prod_type]
  simp only [node_inner, ← Finset.mul_sum]
  change ∑ i : Row, mass i.1 * signedSum P ((seed i).1 * z 0)
    ((seed i).2.1 * z 1) ((seed i).2.2 * z 2) = _
  simp only [h, mul_pow]
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_four, seed, base, mass, weighted, Matrix.cons_val_two,
    Matrix.cons_val_three, Real.sq_sqrt, div_pow, mul_add]

/-- Normalized squared-height moment of the same four orbits used in
`orbit_witness`, with all sign and exchange multiplicities. -/
def heightAverage (p : ℝ → ℝ) : ℝ :=
  (∑ i : Row × Signs, mass i.1.1 * p ((node i).val 2 ^ 2)) /
    ∑ i : Row × Signs, mass i.1.1

theorem heightAverage_eq (p : ℝ → ℝ) :
    heightAverage p = (1024*p 0 + 1125*p (7/15) + 70*p 1 + 1701*p (1/9))/3920 := by
  have height (i : Row × Signs) : (node i).val 2 ^ 2 = (base i.1.1).2.2 ^ 2 := by
    change (sign i.2.2.2 * (seed i.1).2.2) ^ 2 = _
    rw [mul_pow, sign_sq, one_mul]
    unfold seed
    split <;> rfl
  unfold heightAverage
  simp only [height, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_bool, nsmul_eq_mul]
  norm_num [Fin.sum_univ_four, base, mass, Matrix.cons_val_two, Matrix.cons_val_three,
    Real.sq_sqrt, div_pow]
  ring

end Orbit

open Orbit in
/-- A strictly positive finite quadrature on the exceptional set with vanishing
zonal moments of degrees four and six in every direction. -/
theorem orbit_witness :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → UnitNode Ambient) (w : ι → ℝ),
      (∀ i, 0 < w i) ∧ 0 < ∑ i, w i ∧
      (∀ i, xy (x i).val = 0 ∨ (x i).val 2 ^ 2 = 1 / 9) ∧
      (∀ z : Ambient, ‖z‖ = 1 → ∑ i, w i * P₄ ⟪(x i).val, z⟫ = 0) ∧
      (∀ z : Ambient, ‖z‖ = 1 → ∑ i, w i * P₆ ⟪(x i).val, z⟫ = 0) := by
  refine ⟨Row × Signs, inferInstance, node, fun i => mass i.1.1,
    fun _ => mass_pos _, ?_, support, ?_, ?_⟩
  · exact Finset.sum_pos (fun _ _ => mass_pos _) Finset.univ_nonempty
  · intro z hz
    rw [weighted_sum P₄ Q₄ signed_four]
    exact weighted_four _ _ _ (sphere_eq ⟨z, hz⟩)
  · intro z hz
    rw [weighted_sum P₆ Q₆ signed_six]
    exact weighted_six _ _ _ (sphere_eq ⟨z, hz⟩)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Cubic
