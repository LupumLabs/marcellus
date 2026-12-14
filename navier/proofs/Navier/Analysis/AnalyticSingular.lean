import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant

/-!
# A real analytic Fredholm alternative on compact intervals

Use one finite-dimensional subspace for the entire parameter set. A finite
net of operators and finite nets for their images of the unit ball give
uniform control on the orthogonal complement. The resulting finite determinant
is real analytic, even when the eigenvalue has high multiplicity.
-/

namespace Navier.Analysis

open ContinuousLinearMap
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem finite_net {S : Set (H →L[ℝ] H)} (hs : IsCompact S)
    (hc : ∀ T ∈ S, IsCompactOperator T) :
    ∃ F : Set H, F.Finite ∧ ∀ T ∈ S, ∀ x : H, ‖x‖ = 1 → ∃ y ∈ F, ‖T x - y‖ ≤ 1 / 2 := by
  obtain ⟨D, hD, fin, cover⟩ := Metric.finite_approx_of_totallyBounded hs.totallyBounded
    (1 / 4) (by norm_num)
  have approx (T : H →L[ℝ] H) (hT : T ∈ D) :
      ∃ F : Set H, F.Finite ∧ ∀ x : H, ‖x‖ = 1 → ∃ y ∈ F, ‖T x - y‖ < 1 / 4 := by
    obtain ⟨K, hK, hsub⟩ := (hc T (hD hT)).image_closedBall_subset_compact
      (f := T.toLinearMap) 1
    obtain ⟨F, _, hf, hcov⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded
      (1 / 4) (by norm_num)
    refine ⟨F, hf, fun x hx => ?_⟩
    have hin : T x ∈ K := hsub ⟨x, by simp [Metric.mem_closedBall, hx], rfl⟩
    simpa only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm_sub, exists_prop] using hcov hin
  choose! F hF near using approx
  refine ⟨⋃ T ∈ D, F T, fin.biUnion hF, fun T hT x hx => ?_⟩
  obtain ⟨A, hA, ha⟩ := Set.mem_iUnion₂.mp (cover hT)
  obtain ⟨y, hy, he⟩ := near A hA x hx
  refine ⟨y, Set.mem_iUnion₂.mpr ⟨A, hA, hy⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm_sub] at ha
  have h := (T - A).le_opNorm x
  rw [hx, mul_one, sub_apply] at h
  have tri := dist_triangle (T x) (A x) y
  simp only [dist_eq_norm_sub] at tri
  linarith

private theorem analytic_det {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {M : ℝ → V →L[ℝ] V} {t : ℝ}
    (h : ∀ v : V, AnalyticAt ℝ (fun s => M s v) t) :
    AnalyticAt ℝ (fun s => LinearMap.det (M s).toLinearMap) t := by
  classical
  let b := Module.finBasis ℝ V
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
  refine Finset.analyticAt_fun_sum _ (fun σ _ => analyticAt_const.fun_mul
    (Finset.analyticAt_fun_prod _ (fun i _ => ?_)))
  exact ((LinearMap.toContinuousLinearMap (b.coord (σ i))).analyticAt _).comp (h (b i))

/-- Write `P` for projection onto `V` and `i` for inclusion. For
`U = 1 - (1 - iP) A`, the equation `A x = x` gives `U x = i (P x)`.
Thus `P` and `U⁻¹ i` identify the fixed vectors with the kernel of
the finite-dimensional map `1 - P A U⁻¹ i`. -/
private theorem ker_compression (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (A : H →L[ℝ] H) (U : H →L[ℝ] H) (eq : U = 1 - Vᗮ.starProjection * A)
    (hu : IsUnit U) :
    LinearMap.det (1 - V.orthogonalProjectionOnto.comp
      ((A * Ring.inverse U).comp V.subtypeL) : V →L[ℝ] V).toLinearMap = 0 ↔
      ∃ x : H, x ≠ 0 ∧ A x = x := by
  let P := V.orthogonalProjectionOnto
  let M : V →L[ℝ] V := 1 - P.comp ((A * Ring.inverse U).comp V.subtypeL)
  have formula (x : H) : U x = x - (A x - ↑(P (A x))) := by
    rw [eq, sub_apply, mul_apply_eq_comp, Submodule.starProjection_orthogonal_val]
    rfl
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
  constructor
  · intro h
    obtain ⟨y, hy, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    let x := Ring.inverse U (y : H)
    have ux : U x = y := DFunLike.congr_fun (Ring.mul_inverse_cancel U hu) (y : H)
    have py : y = P (A x) := sub_eq_zero.mp (show y - P (A x) = 0 from hy)
    refine ⟨x, fun h0 => ne (Subtype.ext (ux.symm.trans (by rw [h0, map_zero]; rfl))), ?_⟩
    rw [formula, ← py] at ux
    simpa only [add_sub_cancel] using (sub_eq_iff_eq_add.mp ux).symm
  rintro ⟨x, ne, hx⟩ hbot
  let y := P x
  have ux : U x = ↑y := by rw [formula, hx, sub_sub_cancel]
  have xeq : Ring.inverse U (y : H) = x := by
    rw [← ux]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel U hu) x
  have hy : y ∈ LinearMap.ker M.toLinearMap := by
    change y - P (A (Ring.inverse U (y : H))) = 0
    rw [xeq, hx, sub_self]
  rw [show LinearMap.ker M.toLinearMap = ⊥ from hbot, Submodule.mem_bot] at hy
  exact ne (xeq.symm.trans (by rw [hy, Submodule.coe_zero, map_zero]))

/-- A real analytic compact family on a compact connected parameter set
can have a nonzero fixed vector at only finitely many parameters, unless
it has one at every parameter. No simplicity or self-adjointness is needed. -/
theorem finite_fixed_parameters [CompleteSpace H] {S : Set ℝ} (hs : IsCompact S)
    (conn : IsPreconnected S) (A : ℝ → H →L[ℝ] H) (an : AnalyticOnNhd ℝ A S)
    (hc : ∀ t ∈ S, IsCompactOperator (A t)) {t₀ : ℝ} (h₀ : t₀ ∈ S)
    (reg : ∀ x : H, A t₀ x = x → x = 0) :
    {t ∈ S | ∃ x : H, x ≠ 0 ∧ A t x = x}.Finite := by
  obtain ⟨F, hF, near⟩ := finite_net (hs.image_of_continuousOn an.continuousOn)
    (by rintro _ ⟨t, ht, rfl⟩; exact hc t ht)
  let V := Submodule.span ℝ F
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ hF
  let U (t : ℝ) : H →L[ℝ] H := 1 - Vᗮ.starProjection * A t
  have unit (t : ℝ) (ht : t ∈ S) : IsUnit (U t) := by
    apply isUnit_one_sub_of_norm_lt_one
    refine lt_of_le_of_lt (opNorm_le_of_unit_norm (by norm_num : (0 : ℝ) ≤ 1 / 2) ?_)
      (by norm_num)
    intro x hx
    obtain ⟨y, hy, bound⟩ := near (A t) ⟨t, ht, rfl⟩ x hx
    have h := (Vᗮ.norm_starProjection_apply_le (A t x - y)).trans bound
    rw [map_sub, Submodule.starProjection_orthogonal_apply_eq_zero
      (show y ∈ V from Submodule.subset_span hy), sub_zero] at h
    exact h
  let M (t : ℝ) : V →L[ℝ] V :=
    1 - V.orthogonalProjectionOnto.comp ((A t * Ring.inverse (U t)).comp V.subtypeL)
  let d (t : ℝ) := LinearMap.det (M t).toLinearMap
  have test (t : ℝ) (ht : t ∈ S) : d t = 0 ↔ ∃ x : H, x ≠ 0 ∧ A t x = x :=
    ker_compression V (A t) (U t) rfl (unit t ht)
  have analytic : AnalyticOnNhd ℝ d S := by
    intro t ht
    have hu : AnalyticAt ℝ U t :=
      analyticAt_const.fun_sub (analyticAt_const.fun_mul (an t ht))
    have hinv : AnalyticAt ℝ Ring.inverse (U t) := analyticAt_inverse (unit t ht).unit
    have hi : AnalyticAt ℝ (fun s => Ring.inverse (U s)) t := hinv.comp hu
    apply analytic_det (M := M)
    intro v
    have ev := ((ContinuousLinearMap.apply ℝ H (v : H)).analyticAt _).comp
      ((an t ht).fun_mul hi)
    exact analyticAt_const (v := v) |>.fun_sub
      ((V.orthogonalProjectionOnto.analyticAt _).comp ev)
  rcases analytic.eqOn_or_eventually_ne_of_preconnected
      (analyticOnNhd_const (v := 0)) conn with all | rare
  · obtain ⟨x, ne, fixed⟩ := (test t₀ h₀).mp (all h₀)
    exact (ne (reg x fixed)).elim
  exact (hs.finite_sdiff_of_mem_codiscreteWithin rare).subset
    fun t h => ⟨h.1, fun ne => ne ((test t h.1).mpr h.2)⟩

end
end Navier.Analysis

/-- info: 'Navier.Analysis.finite_fixed_parameters' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.finite_fixed_parameters
