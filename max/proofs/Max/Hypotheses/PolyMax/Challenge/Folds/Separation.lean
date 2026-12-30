import Max.Hypotheses.PolyMax.Challenge.Folds.Cubic
import Max.Hypotheses.PolyMax.Challenge.Folds.Support

/-! # Distinct equilibria cannot share a dipole conormal

The ratio cubic freezes the ratio of source distances. The vector
identity then determines each relative site vector, unless all matching
sites lie in one plane. Maximal affine rank rules out both exceptional
planes for a nonzero kernel dipole.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Folds

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Path

variable {X Y X' Y' e v w : Space} {k : ℝ}

private theorem projected (h : Match X Y v w) (he : X - Y = e) (hk : ‖Y‖ = k * ‖X‖) :
    k * ⟪e,v⟫ - ⟪e,w⟫ = 3*k*‖e‖^2 * (‖X‖ * dipole X v) := by
  rw [h.project_left he,h.project_right he,hk]
  have hxy : ⟪e,X⟫ - ⟪e,Y⟫ = ‖e‖^2 := by rw [← inner_sub_right,he,real_inner_self_eq_norm_sq]
  rw [← hxy]
  ring

private theorem recovered (h : Match X Y v w) (hk : ‖Y‖ = k * ‖X‖) :
    k^3 • v - w = (3*k*(‖X‖ * dipole X v)) • (k^2 • X - Y) := by
  conv_lhs => rw [action_recover h.left v, action_recover h.right w]
  rw [← h.vector,← h.scalar,hk]
  module

private theorem same_dist (h : Match X Y v w) (h' : Match X' Y' v w)
    (he : X - Y = e) (he' : X' - Y' = e) (hne : e ≠ 0)
    (hk : ‖Y‖ = k * ‖X‖) (hk' : ‖Y'‖ = k * ‖X'‖) (pos : 0 < k)
    (diff : X ≠ X') (nz : dipole X v ≠ 0) : k = 1 := by
  have eq : ‖X‖ * dipole X v = ‖X'‖ * dipole X' v :=
    mul_left_cancel₀ (show 3*k*‖e‖^2 ≠ 0 by positivity)
      ((projected h he hk).symm.trans (projected h' he' hk'))
  have ve := (recovered h hk).symm.trans (recovered h' hk')
  rw [← eq] at ve
  have vdiff := smul_right_injective Space (show 3*k*(‖X‖ * dipole X v) ≠ 0 from
    mul_ne_zero (by positivity) (mul_ne_zero (norm_ne_zero_iff.mpr h.left) nz)) ve
  have kill : (k^2-1) • (X-X') = 0 := by
    calc
      _ = (k^2 • X - Y) - (k^2 • X' - Y') - ((X - Y) - (X' - Y')) := by module
      _ = 0 := by rw [vdiff, he, he', sub_self, sub_self, sub_self]
  have sq := sub_eq_zero.mp ((smul_eq_zero.mp kill).resolve_right (sub_ne_zero.mpr diff))
  nlinarith

/-- The sourcewise responses to charge and location changes are different
for the two equilibria. Only the first dipole has to be a kernel vector. -/
theorem no_match {n : ℕ} {z : P n} {x y : Space}
    (good : Good z) (root : Equilibrium z.1 z.2 x) (ne : x ≠ y)
    (ker : jacobian z.1 z.2 x v = 0) (hv : v ≠ 0) :
    ¬ ∀ i, Match (x - z.1 i) (y - z.1 i) v w := by
  intro h
  have witness : ∃ i, dipole (x - z.1 i) v ≠ 0 := by
    by_contra! hz
    apply hv
    refine inner_self_eq_zero.mp (kernel_perp good root ker ?_)
    intro i
    exact (div_eq_zero_iff.mp (hz i)).resolve_right
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (h i).left))
  obtain ⟨i,hi⟩ := witness
  have hw : w ≠ 0 := by
    rintro rfl
    exact hi ((h i).scalar.trans (by simp [dipole]))
  have hn := sub_ne_zero.mpr ne
  have he (j) : (x - z.1 j) - (y - z.1 j) = x - y := by abel
  let k := ‖y-z.1 i‖ / ‖x-z.1 i‖
  have pos : 0 < k := div_pos (norm_pos_iff.mpr (h i).right) (norm_pos_iff.mpr (h i).left)
  have ratio (j) : ‖y - z.1 j‖ = k * ‖x - z.1 j‖ :=
    (div_eq_iff (norm_ne_zero_iff.mpr (h j).left)).mp
      ((h j).ratio (h i) (he j) (he i) hn hv hw)
  obtain ⟨j,hj⟩ := second_site good root i
  have diff : x - z.1 i ≠ x - z.1 j := fun eq => hj (good.injective (sub_right_inj.mp eq).symm)
  have one := same_dist (h i) (h j) (he i) (he j) hn (ratio i) (ratio j) pos diff hi
  have mid (l) : ⟪x-z.1 l,x-y⟫ = ‖x-y‖^2 / 2 := by
    have eq := ratio l
    rw [one,one_mul,show y-z.1 l = (x-z.1 l)-(x-y) by abel] at eq
    have sq := congrArg (fun d : ℝ => d^2) eq
    rw [norm_sub_sq_real] at sq
    linarith
  exact (show 0 < ‖x-y‖^2 / 2 by positivity).ne' (projection_zero good root mid)

end
end Max.Hypotheses.PolyMax.Challenge.Folds
