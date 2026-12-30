import Max.Hypotheses.PolyMax.Energy.Scale.Ends
import Max.Hypotheses.PolyMax.Energy.Scale.Profile

/-! # Scaled derivatives of the weight

For each site the coefficients in the two radial averages have the
same limit. This cancels the singular part without taking any limit
of a unit direction vector.
-/

namespace Max.Hypotheses.PolyMax.Energy.Scale

open Electrostatics MeasureTheory Filter Metric Topology Laplacian
open scoped Real RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x y : Space} {R : ℝ}

namespace EndData

variable {c : Space} {l : Filter Space} {z : Fin n → ℝ} {m : ℝ}

private def part (k : ℕ) (p : Fin n → Space) (q : Fin n → ℝ)
    (c x : Space) (i : Fin n) : ℝ :=
  dist x c * ((moment k p q x)⁻¹ * (q i / dist x (p i) ^ (k+2)))

private theorem part_limit (h : EndData p c l z) (mass : ∑ i, q i * z i = m)
    (hm : 0 < m) (i : Fin n) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun x => part k p q c x i * dist x (p i)) l (𝓝 (q i * z i / m)) := by
  have a := (((h.ratio i).pow (k+1)).const_mul (q i)).div (h.moment_limit mass hk) hm.ne'
  rw [h.power i (Nat.succ_ne_zero _)] at a
  apply a.congr'
  filter_upwards [h.nz, h.off] with x hx off
  have := dist_ne_zero.mpr hx
  have := dist_ne_zero.mpr (off i)
  simp only [Pi.div_apply, part, div_pow, pow_succ]
  field_simp

theorem axis_limit (h : EndData p c l z) (mass : ∑ i, q i * z i = m) (hm : 0 < m) :
    Tendsto (fun x => dist x c • (axis 1 p q x - axis 3 p q x)) l (𝓝 0) := by
  have lim (i : Fin n) :
      Tendsto (fun x => (part 1 p q c x i - part 3 p q c x i) • (x - p i)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have a := ((h.part_limit mass hm i (by decide : (1:ℕ) ≠ 0)).sub
      (h.part_limit mass hm i (by decide : (3:ℕ) ≠ 0))).abs
    simp only [sub_self, abs_zero] at a
    apply a.congr
    intro x
    rw [← sub_mul, abs_mul, abs_of_nonneg dist_nonneg,
      norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
  have b := tendsto_finsetSum Finset.univ fun i _ => lim i
  rw [Finset.sum_const_zero] at b
  apply b.congr
  intro x
  rw [smul_sub]
  simp only [axis, radial, Finset.smul_sum, ← Finset.sum_sub_distrib,
    smul_smul, ← sub_smul, part]

theorem deriv_limit [NeZero n] (h : EndData p c l z) (mass : ∑ i, q i * z i = m)
    (hm : 0 < m) (pos : ∀ i, 0 < q i) :
    Tendsto (fun x => dist x c * ‖fderiv ℝ (U p q) x‖) l (𝓝 0) := by
  have a := (((h.U_limit mass hm).const_mul (3/4)).smul (h.axis_limit mass hm)).norm
  rw [smul_zero, norm_zero] at a
  apply a.congr'
  filter_upwards [h.off] with x hx
  rw [(U_grad pos hx).hasFDerivAt.fderiv, (InnerProductSpace.toDual ℝ Space).norm_map,
    smul_comm, norm_smul, Real.norm_of_nonneg dist_nonneg]

end EndData

theorem U_weight [NeZero n] (hp : Function.Injective p) (pos : ∀ i, 0 < q i) :
    Flux.Weight p (U p q) (√(∑ i, q i))⁻¹ := by
  refine ⟨U_continuous hp pos, U_nonneg p q, fun _ a => U_smooth pos a,
    (far_data p).U_limit (by simp) (total_pos pos), ?_, fun i => ?_⟩
  · simpa only [dist_zero_right] using (far_data p).deriv_limit (by simp) (total_pos pos) pos
  exact (pole_data hp i).deriv_limit (by simp) (pos i) pos

end
end Max.Hypotheses.PolyMax.Energy.Scale
