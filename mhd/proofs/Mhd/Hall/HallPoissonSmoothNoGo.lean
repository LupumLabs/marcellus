import Mhd.Hall.HallPoissonNoGo
import Mhd.Hall.PoissonLinearization
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The obstruction extends from linear tensors to local C¹ tensors at the zero field. -/

namespace Mhd.HallLeafModes

open Filter
open Mhd.PoissonLinearization
open scoped Topology

noncomputable section

/-- The mass pairing, with continuity in the finite phase coordinates. -/
def massPair : X →L[ℝ] X →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp massForm)

@[simp] theorem massPair_apply (x y : X) : massPair x y = mass x y := rfl

/-- A local C¹ tensor with the native energy flow, helicity Casimir, and translations
cannot satisfy Jacobi even on linear observables. The coordinate space is exactly the
range of native curl on the unit, zero-guide Hall grid. -/
theorem not_smooth_jacobi (P : X → Action X) (smooth : ContDiffAt ℝ 1 P 0)
    (skew : ∀ᶠ x in 𝓝 (0 : X), ∀ u v, mass u (P x v) + mass v (P x u) = 0)
    (flow : ∀ᶠ x in 𝓝 (0 : X), ∀ u, mass u (P x x) = native x u x)
    (casimir : ∀ᶠ x in 𝓝 (0 : X), P x (Q x) = 0)
    (invariant : ∀ᶠ x in 𝓝 (0 : X), ∀ g u v,
      mass (translate g u) (P (translate g x) (translate g v)) = mass u (P x v)) :
    ¬ ∀ᶠ x in 𝓝 (0 : X), ∀ u v w, cyclic massPair (P x) (fderiv ℝ P x) u v w = 0 := by
  have hflow : ∀ᶠ x in 𝓝 (0 : X), ∀ u, massPair u (P x x) = native x u x := by
    simpa only [massPair_apply] using flow
  have faithful (y : X) (h : ∀ u, massPair u y = 0) : y = 0 :=
    mass_faithful face_injective y (by simpa only [massPair_apply] using h)
  have lim := rescale_of_contDiff smooth faithful native_flow_hom hflow
  refine fun jacobi ↦ not_linear_jacobi (fderiv ℝ P 0) ?_ ?_ ?_ ?_ ?_
  · intro x u v
    have hs : ∀ᶠ b in 𝓝 (0 : X), ∀ r s, massPair r (P b s) + massPair s (P b r) = 0 := by
      simpa only [massPair_apply] using skew
    simpa only [massPair_apply] using linear_skew lim hs x u v
  · intro x u
    simpa only [massPair_apply] using linear_flow lim native_flow_hom hflow x u
  · intro x u
    let q : Action X := LinearMap.toContinuousLinearMap Q
    have hq : ∀ᶠ b in 𝓝 (0 : X), P b (q b) = 0 := casimir
    change massForm u (fderiv ℝ P 0 x (q x)) = 0
    rw [linear_casimir lim q hq x, map_zero]
  · intro g x u v
    let T : Action X := LinearMap.toContinuousLinearMap (translate g)
    have ht : ∀ᶠ b in 𝓝 (0 : X), ∀ r s, massPair (T r) (P (T b) (T s)) = massPair r (P b s) :=
      invariant.mono fun b hb r s ↦ hb g r s
    exact linear_invariant lim T ht x u v
  · intro x u v w
    have hc : ContinuousAt (fderiv ℝ P) 0 := smooth.continuousAt_fderiv (by decide)
    simpa only [cyclic, massPair_apply] using linear_jacobi lim massPair rfl hc jacobi x u v w

end

end Mhd.HallLeafModes
