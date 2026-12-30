import Max.Hypotheses.PolyMax.Splitting.Planar.CircleSites.Axial
import Max.Hypotheses.PolyMax.Splitting.Planar.CircleSites.Geometry
import Max.Hypotheses.PolyMax.JetMoments
import Mathlib.Analysis.Calculus.LHopital

/-! # The principal equation at a zero of the potential and field

Along each ray the potential is little-o of the field scaling
factor. Multiplying the potential identity by the height removes
the inverse-cube sum. Its leading equation is horizontal off the
circle and rotational on the circle.
-/

namespace Max.Hypotheses.PolyMax.CircleSites

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x d m : Space} {B : ℝ}
variable {k : ℕ} {H : Space → Space}

private theorem potential_deriv (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) :
    HasFDerivAt (Kelvin.potential p q) (-innerSL ℝ (field p q x)) x := by
  have smooth : ContDiffAt ℝ 1 (Kelvin.potential p q) x := by
    apply ContDiffAt.sum
    intro i _
    exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const (off i))
      (dist_ne_zero.mpr (off i))
  rw [← fderiv_kelvin_potential off]
  exact (smooth.differentiableAt one_ne_zero).hasFDerivAt

theorem potential_limit (a : Principal (field p q) x H k) (off : ∀ i, x ≠ p i)
    (zero : Kelvin.potential p q x = 0) (y : Space) :
    Tendsto (fun t : ℝ => Kelvin.potential p q (x + t • y) / t ^ k) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hy := (ht.smul (tendsto_const_nhds (x := y))).const_add x
  rw [zero_smul,add_zero] at hy
  have nz : (k : ℝ) ≠ 0 := by exact_mod_cast a.pos.ne'
  have der : ∀ᶠ t : ℝ in 𝓝[>] 0, HasDerivAt
      (fun s : ℝ => Kelvin.potential p q (x + s • y))
        (-⟪field p q (x + t • y),y⟫) t := by
    have away : ∀ᶠ z in 𝓝 x, ∀ i, z ≠ p i :=
      eventually_all.mpr fun i => isOpen_ne.mem_nhds (off i)
    filter_upwards [hy.eventually away] with t good
    have dh := (potential_deriv good q).comp_hasDerivAt t
      (((hasDerivAt_id' t).smul_const y).const_add x)
    simpa using! dh
  have fzero := (potential_deriv off q).continuousAt.tendsto.comp hy
  rw [zero] at fzero
  have gzero := ht.pow k
  rw [zero_pow a.pos.ne'] at gzero
  refine HasDerivAt.lhopital_zero_nhdsGT der
    (Eventually.of_forall (hasDerivAt_pow k)) ?_ fzero gzero ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero nz (pow_ne_zero _ (show 0 < t from ht).ne')
  · have lhs := ht.mul (((a.rescale y).inner (𝕜 := ℝ) (tendsto_const_nhds (x := y))).neg)
    rw [zero_mul] at lhs
    have lim := lhs.div_const (k : ℝ)
    rw [zero_div] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [real_inner_smul_left,show t ^ k = t ^ (k-1) * t by rw [← pow_succ,Nat.sub_add_cancel a.pos]]
    field_simp

private def residual (m d y : Space) (t V : ℝ) (G : Space) :=
  ⟪m,y⟫ * (V - 2 * ⟪d + t • y,G⟫) + (2 * ⟪d,y⟫ + t * ‖y‖^2) * ⟪m,G⟫

private theorem identity (r : Relation p x d B) (perp : ∀ i, ⟪m,x - p i⟫ = 0)
    (q : Fin n → ℝ) (y : Space) (k : ℕ) (t : ℝ) :
    B * ⟪m,(t ^ k)⁻¹ • field p q (x + t • y)⟫ =
      t * residual m d y t (Kelvin.potential p q (x + t • y) / t ^ k)
        ((t ^ k)⁻¹ • field p q (x + t • y)) := by
  unfold residual
  rw [(r.shift _).potential]
  simp only [real_inner_smul_right,normal_component perp,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,div_eq_mul_inv]
  ring

/-- On the circle the identity restricts the angular component. Off
the circle it restricts every field value to the site plane. -/
theorem Relation.leading (r : Relation p x d B) (perp : ∀ i, ⟪m,x - p i⟫ = 0)
    (a : Principal (field p q) x H k) (off : ∀ i, x ≠ p i)
    (zero : Kelvin.potential p q x = 0) :
    (∀ y, ⟪m,H y⟫ = 0) ∨ B = 0 ∧ Rotation H m d := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have lim (y : Space) : Tendsto (fun t : ℝ =>
      residual m d y t (Kelvin.potential p q (x + t • y) / t ^ k)
        ((t ^ k)⁻¹ • field p q (x + t • y))) (𝓝[>] 0)
      (𝓝 (residual m d y 0 0 (H y))) := by
    have c : Continuous (fun s : ℝ × ℝ × Space => residual m d y s.1 s.2.1 s.2.2) := by
      unfold residual
      fun_prop
    exact (c.tendsto _).comp (ht.prodMk_nhds
      ((potential_limit a off zero y).prodMk_nhds (a.rescale y)))
  by_cases h : B = 0
  · refine .inr ⟨h,fun y => ?_⟩
    have eq : residual m d y 0 0 (H y) = 0 := by
      apply tendsto_nhds_unique (lim y)
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      have e := identity r perp q y k t
      rw [h,zero_mul] at e
      exact ((mul_eq_zero.mp e.symm).resolve_left (show 0 < t from ht).ne').symm
    simp only [residual,zero_smul,add_zero,zero_mul] at eq
    linear_combination -eq / 2
  left
  intro y
  have lhs := ((tendsto_const_nhds (x := m)).inner (𝕜 := ℝ) (a.rescale y)).const_mul B
  have rhs := ht.mul (lim y)
  rw [zero_mul] at rhs
  have eq := tendsto_nhds_unique lhs
    (rhs.congr' (Eventually.of_forall fun t => (identity r perp q y k t).symm))
  exact (mul_eq_zero.mp eq).resolve_left h

end
end Max.Hypotheses.PolyMax.CircleSites
