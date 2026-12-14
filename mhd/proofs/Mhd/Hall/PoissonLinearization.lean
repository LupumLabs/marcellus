import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Transfer the identities of a local C¹ Poisson tensor to its linear term. -/

namespace Mhd.PoissonLinearization

open Filter
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev Action (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := X →L[ℝ] X
abbrev Tangent (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := X →L[ℝ] Action X

private theorem ray_tendsto (x : X) :
    Tendsto (fun t : ℝ ↦ t • x) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : X)) := by
  have h : ContinuousAt (fun t : ℝ ↦ t • x) 0 :=
    continuousAt_id.smul continuousAt_const
  simpa using h.tendsto.mono_left nhdsWithin_le_nhds

private theorem ray_ne : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ≠ 0 := by
  filter_upwards [(self_mem_nhdsWithin : ({0} : Set ℝ)ᶜ ∈ 𝓝[≠] (0 : ℝ))] with t ht
  simpa using ht

private theorem apply_tendsto {α E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter α} {f : α → E →L[ℝ] F}
    {y : α → E} {A : E →L[ℝ] F} {v : E} (hf : Tendsto f l (𝓝 A))
    (hy : Tendsto y l (𝓝 v)) : Tendsto (fun t ↦ f t (y t)) l (𝓝 (A v)) :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.tendsto (A, v)
    |>.comp (hf.prodMk_nhds hy)

variable {P : X → Action X} {L : Tangent X} {flow : X → X → ℝ}
variable {pair : X →L[ℝ] X →L[ℝ] ℝ}

private theorem action_along (hom : ∀ (t : ℝ) (x u : X), flow (t • x) u = t ^ 2 * flow x u)
    (h : ∀ᶠ x in 𝓝 (0 : X), ∀ u, pair u (P x x) = flow x u) (x u : X) :
    (fun t : ℝ ↦ pair u (P (t • x) x)) =ᶠ[𝓝[≠] (0 : ℝ)] fun t ↦ t * flow x u := by
  filter_upwards [(ray_tendsto x).eventually h, ray_ne] with t ht_flow ht
  apply mul_left_cancel₀ ht
  calc
    t * pair u (P (t • x) x) = pair u (P (t • x) (t • x)) := by
      simp [map_smul, smul_eq_mul]
    _ = flow (t • x) u := ht_flow u
    _ = t ^ 2 * flow x u := hom t x u
    _ = t * (t * flow x u) := by rw [pow_two, mul_assoc]

/-- A tensor inducing a quadratic flow under the norm-square energy vanishes at zero. -/
theorem zero_of_quadratic_flow (hc : ContinuousAt P 0)
    (faithful : ∀ y : X, (∀ u, pair u y = 0) → y = 0)
    (hom : ∀ (t : ℝ) (x u : X), flow (t • x) u = t ^ 2 * flow x u)
    (h : ∀ᶠ x in 𝓝 (0 : X), ∀ u, pair u (P x x) = flow x u) : P 0 = 0 := by
  ext x
  change P 0 x = 0
  apply faithful
  intro u
  have hlim : Tendsto (fun t : ℝ ↦ pair u (P (t • x) x)) (𝓝[≠] 0) (𝓝 (pair u (P 0 x))) :=
    (pair u).continuous.tendsto _ |>.comp
      (apply_tendsto (hc.tendsto.comp (ray_tendsto x)) tendsto_const_nhds)
  have hscaled : Tendsto (fun t : ℝ ↦ t * flow x u) (𝓝[≠] 0) (𝓝 0) := by
    simpa [smul_eq_mul] using ray_tendsto (flow x u)
  exact tendsto_nhds_unique_of_eventuallyEq hlim hscaled (action_along hom h x u)

/-- Dividing along a ray recovers the linear term of a tensor vanishing at zero. -/
theorem rescale_tendsto (h : HasFDerivAt P L 0) (hzero : P 0 = 0) (x : X) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • P (t • x)) (𝓝[≠] (0 : ℝ)) (𝓝 (L x)) := by
  have hP : HasFDerivAt P L ((0 : ℝ) • x) := by simpa using h
  have d := hP.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).smul_const x)
  simpa [Function.comp_def, hzero] using d.tendsto_slope_zero

/-- The linear term of a local C¹ tensor with a quadratic energy flow. -/
theorem rescale_of_contDiff (hP : ContDiffAt ℝ 1 P 0)
    (faithful : ∀ y : X, (∀ u, pair u y = 0) → y = 0)
    (hom : ∀ (t : ℝ) (x u : X), flow (t • x) u = t ^ 2 * flow x u)
    (h : ∀ᶠ x in 𝓝 (0 : X), ∀ u, pair u (P x x) = flow x u) (x : X) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • P (t • x)) (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ P 0 x)) := by
  exact rescale_tendsto hP.differentiableAt_one.hasFDerivAt
    (zero_of_quadratic_flow hP.continuousAt faithful hom h) x

variable (hLimit : ∀ x, Tendsto (fun t : ℝ ↦ t⁻¹ • P (t • x))
    (𝓝[≠] (0 : ℝ)) (𝓝 (L x)))

include hLimit in
theorem linear_flow (hom : ∀ (t : ℝ) (x u : X), flow (t • x) u = t ^ 2 * flow x u)
    (h : ∀ᶠ x in 𝓝 (0 : X), ∀ u, pair u (P x x) = flow x u) (x u : X) :
    pair u (L x x) = flow x u := by
  have hlim : Tendsto (fun t : ℝ ↦ pair u ((t⁻¹ • P (t • x)) x))
      (𝓝[≠] 0) (𝓝 (pair u (L x x))) :=
    (pair u).continuous.tendsto _ |>.comp (apply_tendsto (hLimit x) tendsto_const_nhds)
  apply tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds
  filter_upwards [action_along hom h x u, ray_ne] with t hact ht
  have he : pair u (P (t • x) x) = t * flow x u := hact
  change pair u ((t⁻¹ • P (t • x)) x) = flow x u
  simp [he, ht]

include hLimit in
theorem linear_casimir (Q : Action X) (h : ∀ᶠ x in 𝓝 (0 : X), P x (Q x) = 0)
    (x : X) : L x (Q x) = 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (apply_tendsto (hLimit x) tendsto_const_nhds) tendsto_const_nhds
  filter_upwards [(ray_tendsto x).eventually h, ray_ne] with t hcas ht
  have hz : P (t • x) (Q x) = 0 := by
    apply smul_right_injective X ht
    simpa only [map_smul, smul_zero] using hcas
  simp [hz]

include hLimit in
theorem linear_skew
    (h : ∀ᶠ x in 𝓝 (0 : X), ∀ u v, pair u (P x v) + pair v (P x u) = 0)
    (x u v : X) : pair u (L x v) + pair v (L x u) = 0 := by
  have part (u v : X) : Tendsto (fun t : ℝ ↦ pair u ((t⁻¹ • P (t • x)) v))
      (𝓝[≠] 0) (𝓝 (pair u (L x v))) :=
    (pair u).continuous.tendsto _ |>.comp (apply_tendsto (hLimit x) tendsto_const_nhds)
  apply tendsto_nhds_unique_of_eventuallyEq ((part u v).add (part v u)) tendsto_const_nhds
  filter_upwards [(ray_tendsto x).eventually h] with t ht
  simp only [smul_apply, map_smul, smul_eq_mul]
  rw [← mul_add, ht, mul_zero]

include hLimit in
theorem linear_invariant (T : Action X)
    (h : ∀ᶠ x in 𝓝 (0 : X), ∀ u v, pair (T u) (P (T x) (T v)) = pair u (P x v))
    (x u v : X) : pair (T u) (L (T x) (T v)) = pair u (L x v) := by
  apply tendsto_nhds_unique_of_eventuallyEq
    ((pair (T u)).continuous.tendsto _ |>.comp
      (apply_tendsto (hLimit (T x)) tendsto_const_nhds))
    ((pair u).continuous.tendsto _ |>.comp (apply_tendsto (hLimit x) tendsto_const_nhds))
  filter_upwards [(ray_tendsto x).eventually h] with t ht
  change pair (T u) ((t⁻¹ • P (t • T x)) (T v)) = pair u ((t⁻¹ • P (t • x)) v)
  simp only [smul_apply, map_smul]
  rw [← map_smul T t x, ht u v]

/-- Jacobi applied to three linear observables at one state. -/
noncomputable def cyclic (pair : X →L[ℝ] X →L[ℝ] ℝ) (a : Action X) (deriv : Tangent X)
    (u v w : X) : ℝ :=
  pair u (deriv (a w) v) + pair v (deriv (a u) w) + pair w (deriv (a v) u)

include hLimit in
theorem linear_jacobi (pair : X →L[ℝ] X →L[ℝ] ℝ) {D : X → Tangent X}
    (h0 : D 0 = L) (hc : ContinuousAt D 0)
    (h : ∀ᶠ x in 𝓝 (0 : X), ∀ u v w, cyclic pair (P x) (D x) u v w = 0)
    (x u v w : X) : cyclic pair (L x) L u v w = 0 := by
  have dlim : Tendsto (fun t : ℝ ↦ D (t • x)) (𝓝[≠] 0) (𝓝 L) := h0 ▸
    hc.tendsto.comp (ray_tendsto x)
  have part (u v w : X) : Tendsto (fun t : ℝ ↦ pair u (D (t • x) ((t⁻¹ • P (t • x)) w) v))
      (𝓝[≠] 0) (𝓝 (pair u (L (L x w) v))) :=
    (pair u).continuous.tendsto _ |>.comp
      (apply_tendsto (apply_tendsto dlim (apply_tendsto (hLimit x) tendsto_const_nhds))
        tendsto_const_nhds)
  unfold cyclic
  apply tendsto_nhds_unique_of_eventuallyEq
    (((part u v w).add (part v w u)).add (part w u v)) tendsto_const_nhds
  filter_upwards [(ray_tendsto x).eventually h] with t ht
  have scaled (r s z : X) : pair r (D (t • x) ((t⁻¹ • P (t • x)) z) s) =
      t⁻¹ * pair r (D (t • x) (P (t • x) z) s) := by
    simp only [smul_apply, map_smul, smul_eq_mul]
  simp only [scaled, ← mul_add]
  change t⁻¹ * cyclic pair (P (t • x)) (D (t • x)) u v w = 0
  rw [ht u v w, mul_zero]

end Mhd.PoissonLinearization
