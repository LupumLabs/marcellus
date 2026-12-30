import Max.Hypotheses.PolyMax.Splitting.Principal
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-! # The next homogeneous term at a singular direction

Euler's identity for the first term passes to the rescaled derivative at
a singular direction. The resulting field is constant along the axis and
takes values perpendicular to it.
-/

namespace Max.Hypotheses.PolyMax.Principal

open Filter Topology Asymptotics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H K : Space → Space} {x v : Space} {k l : ℕ}

/-- Euler's identity for the leading homogeneous vector field. -/
theorem euler (h : Principal f x H k) (y : Space) :
    fderiv ℝ H y y = (k : ℝ) • H y := by
  have d := (h.analytic _).differentiableAt.hasFDerivAt.comp_hasDerivAt 1
    ((hasDerivAt_id' (1 : ℝ)).smul_const y)
  have e : (H ∘ fun r : ℝ => r • y) = (fun r : ℝ => r ^ k • H y) :=
    funext fun r => h.hom r y
  rw [e] at d
  simpa using d.unique ((hasDerivAt_pow k (1 : ℝ)).smul_const (H y))

/-- The principal field is the limit of the field rescaled along each ray. -/
theorem rescale (a : Principal H v K l) (y : Space) :
    Tendsto (fun t : ℝ => (t ^ l)⁻¹ • H (v + t • y)) (𝓝[>] 0) (𝓝 (K y)) := by
  have ht : Tendsto (fun t : ℝ => t • y) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ))
      (𝓝 0)).smul (tendsto_const_nhds (x := y)))
  have bound : (fun t : ℝ => ‖t • y‖ ^ l) =O[𝓝[>] 0] (fun t => t ^ l) := by
    simpa only [norm_smul, mul_pow, ← norm_pow, mul_comm] using
      (isBigO_norm_left.mpr (isBigO_refl (fun t : ℝ => t ^ l) (𝓝[>] 0))).const_mul_left (‖y‖ ^ l)
  have he := (a.error.comp_tendsto ht).trans_isBigO bound
  have lim := he.tendsto_inv_smul_nhds_zero.add (tendsto_const_nhds (x := K y))
  rw [zero_add] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp [a.hom, smul_sub, inv_smul_smul₀ (pow_ne_zero l ht.ne')]

theorem axis (h : Principal f x H k) (a : Principal H v K l) (y : Space) :
    fderiv ℝ K y v = 0 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht' := (tendsto_const_nhds (x := v)).add (ht.smul (tendsto_const_nhds (x := y)))
  rw [zero_smul, add_zero] at ht'
  have ce : Continuous (fun p : (Space →L[ℝ] Space) × Space => p.1 p.2) := by fun_prop
  have lhs := (ce.tendsto _).comp ((a.deriv y).prodMk_nhds ht')
  have rhs := (tendsto_const_nhds (x := (k : ℝ))).smul (ht.smul (a.rescale y))
  rw [zero_smul, smul_zero] at rhs
  refine tendsto_nhds_unique lhs (rhs.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp only [Function.comp_apply, smul_apply, h.euler]
  rw [smul_comm (t ^ (l-1))⁻¹ (k : ℝ), smul_smul t]
  have eq : t * (t ^ l)⁻¹ = (t ^ (l-1))⁻¹ := by
    rw [show t ^ l = t ^ (l-1) * t by rw [← pow_succ, Nat.sub_add_cancel a.pos]]
    field_simp
  rw [eq]

theorem horizontal (h : Principal f x H k) (a : Principal H v K l) (y : Space) :
    ⟪K y,v⟫ = 0 := by
  have e := a.symm y y v
  rw [a.euler, h.axis a, inner_zero_right, real_inner_smul_left] at e
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast a.pos.ne')

theorem axis_add (h : Principal f x H k) (a : Principal H v K l) (y : Space) (t : ℝ) :
    K (t • v + y) = K y := by
  have der (r : ℝ) : HasDerivAt (fun s : ℝ => K (s • v + y)) 0 r := by
    have d := (a.analytic _).differentiableAt.hasFDerivAt.comp_hasDerivAt r
      (((hasDerivAt_id' r).smul_const v).add_const y)
    simpa only [one_smul, h.axis a] using! d
  simpa using is_const_of_deriv_eq_zero (fun r => (der r).differentiableAt)
    (fun r => (der r).deriv) t 0

end
end Max.Hypotheses.PolyMax.Principal
