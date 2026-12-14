import Max.Hypotheses.Electrostatics.KernelJetsDecicReproduce
import Max.Hypotheses.Electrostatics.KernelJetsSymmetry

/-! # A positive measure annihilating degree ten

Four orbits are on the meridians and the fifth is on the equator.
We sum the reproducing kernels before pairing with an arbitrary layer.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Decic

set_option autoImplicit false
noncomputable section

open JetControl Cubic Cubic.Orbit
open scoped RealInnerProductSpace

/- Even moments of the signed sum in the three squared coordinates. -/
private def Q₁₀ (x y z : ℝ) :=
  let s := x + y + z
  let p := x*y + x*z + y*z
  let q := x*y*z
  let m₈ := s^4 + 24*s^2*p + 16*p^2 + 256*s*q
  let m₁₀ := s^5 + 40*s^3*p + 80*s*p^2 + 800*s^2*q + 640*p*q
  (46189*m₁₀ - 109395*m₈ + 90090*m₆ x y z - 30030*m₄ x y z + 3465*s - 63)/32

private theorem signed_ten (x y z : ℝ) :
    signedSum (fun t => P₁₀ (t ^ 2)) x y z = Q₁₀ (x ^ 2) (y ^ 2) (z ^ 2) := by
  simp [signedSum, Signs, Fintype.sum_prod_type, Orbit.sign, P₁₀, Q₁₀, m₆, m₄, m₂]
  ring

private def kernel (x y z a b t : ℝ) :=
  Q₁₀ (a*x) (b*y) (t*z) + Q₁₀ (b*x) (a*y) (t*z)

/- Each row gives the orbit mass and the squared coordinates. -/
private structure Row where
  mass : ℝ
  x : ℝ
  y : ℝ
  t : ℝ

private def row : Fin 5 → Row :=
  ![⟨17138683,1,0,0⟩, ⟨120134340,1/2,0,1/2⟩, ⟨8128512,3/8,0,5/8⟩,
    ⟨10746560,1/4,0,3/4⟩, ⟨48987000,1/2,1/2,0⟩]

private def weighted (f : ℝ → ℝ → ℝ → ℝ) :=
  ∑ i, (row i).mass * f (row i).x (row i).y (row i).t

private theorem weighted_kernel (x y z : ℝ) (h : x + y + z = 1) :
    weighted (kernel x y z) = 0 := by
  rw [show z = 1-x-y by linarith]
  simp only [weighted, row, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, kernel, Q₁₀, m₆, m₄, m₂, zero_mul, mul_zero, add_zero, zero_add]
  ring

private theorem row_spec (i : Fin 5) :
    0 < (row i).mass ∧ 0 ≤ (row i).x ∧ 0 ≤ (row i).y ∧ 0 ≤ (row i).t ∧
    (row i).x + (row i).y + (row i).t = 1 ∧
    ((row i).y = 0 ∨ (row i).t = 0) := by
  fin_cases i <;> norm_num [row, Matrix.cons_val_succ']

private def point (i : Fin 5) : UnitNode Ambient :=
  ⟨!₂[Real.sqrt (row i).x, Real.sqrt (row i).y, Real.sqrt (row i).t], by
    obtain ⟨_,hx,hy,ht,eq,_⟩ := row_spec i
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simpa [Matrix.cons_val_two, Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sq_sqrt ht] using eq⟩

private theorem point_sq (i : Fin 5) :
    (point i).val 0 ^ 2 = (row i).x ∧ (point i).val 1 ^ 2 = (row i).y ∧
      (point i).val 2 ^ 2 = (row i).t := by
  obtain ⟨_,hx,hy,ht,_⟩ := row_spec i
  exact ⟨Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sq_sqrt ht⟩

private theorem site (i : Fin 5) : xy (point i).val = 0 ∨ (point i).val 2 ^ 2 = 0 := by
  obtain ⟨_,_,_,_,_,hy | ht⟩ := row_spec i
  · left
    exact mul_eq_zero.mpr (Or.inr (sq_eq_zero_iff.mp ((point_sq i).2.1.trans hy)))
  · exact Or.inr ((point_sq i).2.2.trans ht)

private theorem annihilate {h : Ambient → ℝ} (hh : Band.Layer 9 h) :
    ∑ i, (row i).mass * ∑ j, h (node (point i) j).val = 0 := by
  have zero : ∑ i, (row i).mass • (∑ j, restrict (P₁₀_layer (node (point i) j)).1) = 0 := by
    apply Subtype.ext
    funext z
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul]
    change ∑ i, (row i).mass * ∑ j, P₁₀ (⟪(node (point i) j).val,z.val⟫ ^ 2) = 0
    refine Eq.trans ?_ (weighted_kernel _ _ _ (sphere_eq z))
    apply Finset.sum_congr rfl
    intro i _
    rw [orbit_sum (fun t => P₁₀ (t ^ 2)) Q₁₀ signed_ten, (point_sq i).1,
      (point_sq i).2.1, (point_sq i).2.2]
    rfl
  have vanish := congrArg (fun p => Band.pairing p (restrict hh.1)) zero
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    map_zero, LinearMap.zero_apply] at vanish
  simp_rw [orbit_pairing (P := fun t => P₁₀ (t ^ 2)) hh P₁₀_layer
    (by norm_num : (21:ℝ) ≠ 0) (fun u => reproduce_ten u hh), ← mul_assoc]
  simp only [map_sum, LinearMap.sum_apply]
  rw [← Finset.sum_mul, vanish, zero_mul]

/-- Strict positivity of a sum forces a positive lower-layer moment. -/
theorem positive {g h : Ambient → ℝ} {p : ℝ → ℝ → ℝ} (hh : Band.Layer 9 h)
    (pg : ∀ a : UnitNode Ambient, ∑ i, g (node a i).val = p (a.val 2 ^ 2) (R a.val))
    (outer : ∀ a : UnitNode Ambient, xy a.val = 0 ∨ a.val 2 ^ 2 = 0 → 0 < g a.val + h a.val) :
    0 < 17138683*p 0 1 + 120134340*p (1/2) (1/4) + 8128512*p (5/8) (9/64) +
      10746560*p (3/4) (1/16) + 48987000*p 0 (-1) := by
  have pos : 0 < ∑ i, (row i).mass * ∑ j,
      (g (node (point i) j).val + h (node (point i) j).val) :=
    Finset.sum_pos (fun i _ => mul_pos (row_spec i).1
      (Finset.sum_pos (fun j _ => outer _ (support _ j (site i))) Finset.univ_nonempty))
      Finset.univ_nonempty
  simp only [Finset.sum_add_distrib, mul_add, annihilate hh, add_zero, pg, R_apply,
    (point_sq _).1, (point_sq _).2.1, (point_sq _).2.2] at pos
  norm_num [row, Fin.sum_univ_succ, add_assoc] at pos
  simpa only [add_assoc] using pos

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Decic
