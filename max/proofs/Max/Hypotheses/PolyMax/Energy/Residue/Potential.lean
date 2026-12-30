import Max.Hypotheses.PolyMax.Energy.Weighted
import Max.Hypotheses.PolyMax.Energy.Flux.Limits

/-! # Cancelling the singular part of a Newton representation

Subtracting the physical pole potential cancels every residue before
taking the kernel limit. The value assigned by division by zero at
the evaluation site never enters the integral.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics MeasureTheory Filter Topology Laplacian
open scoped Real

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {m : Fin n → ℝ} {M a : ℝ} {f g : Space → ℝ} {x : Space}

theorem potential_smooth (m : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    ContDiffAt ℝ 2 (Kelvin.potential p m) x := by
  apply ContDiffAt.sum
  exact fun i _ => contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const (away i))
    (dist_ne_zero.mpr (away i))

theorem laplacian_potential (m : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    (Δ (Kelvin.potential p m)) x = 0 := by
  have grad : ∀ᶠ y in 𝓝 x, HasGradientAt (Kelvin.potential p m) (-field p m y) y :=
    (eventually_all.mpr fun i => eventually_ne_nhds (away i)).mono fun _ h => potential_gradient m h
  have df := (analyticAt_field away m).differentiableAt
  rw [laplacian_gradient (g := fun y => -field p m y) grad df.neg, fderiv_fun_neg]
  change Curvature.tr (-(fderiv ℝ (field p m) x).toLinearMap) = _
  rw [map_neg, trace_fderiv_field away, neg_zero]

theorem potential_law (hp : Function.Injective p) (m : Fin n → ℝ) :
    Flux.Law p m (∑ i, m i) (Kelvin.potential p m) 0 := by
  refine ⟨hp, ?_, fun _ h => (potential_smooth m h).continuousAt, Flux.pole_potential hp m,
    Flux.far_potential p m, integrable_zero _ _ _, fun _ => le_rfl, ?_⟩
  · unfold Kelvin.potential
    fun_prop
  intro φ h c _ off
  rw [← Ratio.integral_test (f := Kelvin.potential p m) h c fun x hx => potential_smooth m (off x hx)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ tsupport φ
  · simp [laplacian_potential m (off _ hx)]
  simp [image_eq_zero_of_notMem_tsupport hx]

/-- Newton's formula at a removable singularity of the difference.
In particular the inverse-distance integral at a pole is finite. -/
theorem Flux.Law.of_finite_part (h : Flux.Law p m M f g)
    (lim : Tendsto (fun y => Kelvin.potential p m y - f y) (𝓝[≠] x) (𝓝 a)) :
    Integrable (fun y => g y / dist x y) ∧ (∫ y, g y / dist x y) = 4 * π * a := by
  classical
  have V := potential_law h.distinct m
  let u := Function.update (Kelvin.potential p m - f) x a
  have agree (y) (hy : y ≠ x) : u y = Kelvin.potential p m y - f y :=
    Function.update_of_ne hy _ _
  have ct : ContinuousAt u x := by
    rw [continuousAt_iff_punctured_nhds, show u x = a from Function.update_self ..]
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy using (agree y hy).symm
  have loc : LocallyIntegrable u := (V.locallyIntegrable.sub h.locallyIntegrable).congr
    ((volume.ae_ne x).mono fun y hy => (agree y hy).symm)
  have far : Tendsto u (cocompact Space) (𝓝 0) := by
    have t := V.decay.sub h.decay
    rw [sub_zero] at t
    apply t.congr'
    filter_upwards [isCompact_singleton.compl_mem_cocompact (s := {x})] with y hy
    exact (agree y hy).symm
  have t := (Newton.laplacian_limit ct loc far).neg
  rw [show u x = a from Function.update_self .., neg_mul, neg_mul, neg_neg] at t
  apply Newton.monotone_limit h.integrable h.nonneg
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε'
  have hε : 0 < ε := hε'
  have z := V.kernel_test x hε
  simp only [Pi.zero_apply, zero_mul, integral_zero] at z
  have e : (∫ y, u y * (Δ (Newton.kernel x ε)) y) =
      (∫ y, Kelvin.potential p m y * (Δ (Newton.kernel x ε)) y) -
      ∫ y, f y * (Δ (Newton.kernel x ε)) y := by
    rw [← integral_sub (Newton.integrable_laplacian V.locallyIntegrable V.decay x hε)
      (Newton.integrable_laplacian h.locallyIntegrable h.decay x hε)]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne x] with y hy
    rw [agree y hy, sub_mul]
  rw [e, h.kernel_test x hε]
  linarith

end
end Max.Hypotheses.PolyMax.Energy
