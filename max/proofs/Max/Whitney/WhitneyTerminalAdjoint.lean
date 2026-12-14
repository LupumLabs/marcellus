import Max.Whitney.WhitneyFiniteReturnCover
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Adjoint reversal for terminal gain

Match states by their full displacement. The two losses then agree by metric
adjointness, and the read sees exactly the same displacement.
-/

namespace Max.WhitneyTerminalAdjoint

open LinearMap (BilinForm)
open Max.RemeshingSignedReturn (defect_apply lossForm_apply)
open Max.WhitneyFiniteReturnCover (endpointSlack endpointSlack_diag endpointSlack_psd_iff)

set_option autoImplicit false

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
variable {G : BilinForm K E} {W W' : E →ₗ[K] E}

private theorem adjoint_displacement (adj : ∀ x y, G (W x) y = G x (W' y)) (x y : E) :
    G (x - W x) y = G x (y - W' y) := by
  simp only [map_sub, LinearMap.sub_apply, adj]

private theorem loss_displacement (symm : G.IsSymm) (W : E →ₗ[K] E) (x : E) :
    G x x - G (W x) (W x) = 2 * G x (x - W x) - G (x - W x) (x - W x) := by
  simp only [map_sub, LinearMap.sub_apply, symm.eq (W x) x]
  ring

/-- Matched displacements have the same signed read and the same full loss. -/
theorem slack_eq_of_displacement (symm : G.IsSymm) (adj : ∀ x y, G (W x) y = G x (W' y))
    (f : E →ₗ[K] K) (c : K) {x y : E} (matched : x - W x = y - W' y) :
    endpointSlack G f c LinearMap.id W x x = endpointSlack G f c LinearMap.id W' y y := by
  have cross : G x (y - W' y) = G y (y - W' y) := by
    rw [← adjoint_displacement adj, matched, symm.eq (y - W' y) y]
  have read : f (W x) - f x = f (W' y) - f y := by
    have h := congrArg f matched
    simpa only [map_sub, neg_sub] using congrArg Neg.neg h
  simp only [endpointSlack_diag, defect_apply, lossForm_apply, LinearMap.id_apply, read]
  rw [loss_displacement symm W, loss_displacement symm W', matched, cross]

variable [LinearOrder K] [IsStrictOrderedRing K] [FiniteDimensional K E]

/-- Positive loss for the forward word suffices to replay the adjoint word
with the same metric, read and coefficient. -/
theorem endpoint_psd_iff (symm : G.IsSymm) (metric : ∀ x ≠ 0, 0 < G x x)
    (adj : ∀ x y, G (W x) y = G x (W' y))
    (lossPos : ∀ x ≠ 0, 0 < G x x - G (W x) (W x)) (f : E →ₗ[K] K) (c : K) :
    (endpointSlack G f c LinearMap.id W).IsPosSemidef ↔
      (endpointSlack G f c LinearMap.id W').IsPosSemidef := by
  have onto : Function.Surjective (LinearMap.id - W : E →ₗ[K] E) := by
    apply LinearMap.injective_iff_surjective.mp
    apply LinearMap.ker_eq_bot.mp
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    have fixed : x - W x = 0 := LinearMap.mem_ker.mp hx
    by_contra nonzero
    simpa [← sub_eq_zero.mp fixed] using lossPos x nonzero
  have onto' : Function.Surjective (LinearMap.id - W' : E →ₗ[K] E) := by
    apply LinearMap.injective_iff_surjective.mp
    apply LinearMap.ker_eq_bot.mp
    refine (Submodule.eq_bot_iff _).mpr fun y hy => ?_
    have fixed : y - W' y = 0 := LinearMap.mem_ker.mp hy
    obtain ⟨x, hx⟩ := onto y
    change x - W x = y at hx
    have zero : G y y = 0 := by
      calc
        G y y = G (x - W x) y := congrArg (fun z => G z y) hx.symm
        _ = 0 := by rw [adjoint_displacement adj, fixed, map_zero]
    by_contra nonzero
    simpa [zero] using metric y nonzero
  rw [endpointSlack_psd_iff symm, endpointSlack_psd_iff symm]
  constructor
  · intro forward y
    obtain ⟨x, hx⟩ := onto (y - W' y)
    apply sub_nonneg.mp
    rw [← endpointSlack_diag, ← slack_eq_of_displacement symm adj f c hx, endpointSlack_diag]
    exact sub_nonneg.mpr (forward x)
  · intro reverse x
    obtain ⟨y, hy⟩ := onto' (x - W x)
    have matched : x - W x = y - W' y := hy.symm
    apply sub_nonneg.mp
    rw [← endpointSlack_diag, slack_eq_of_displacement symm adj f c matched, endpointSlack_diag]
    exact sub_nonneg.mpr (reverse y)

end Max.WhitneyTerminalAdjoint
