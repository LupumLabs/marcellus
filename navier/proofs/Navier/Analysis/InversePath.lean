import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Connected.Clopen

/-! Inverse continuation for a uniformly bounded-below family on a real Banach space. -/

namespace Navier.Analysis

open scoped Topology
open ContinuousLinearMap

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℝ}

private theorem inverse_bound (U : (E →L[ℝ] E)ˣ) (hm : 0 < m)
    (lower : ∀ x, m * ‖x‖ ≤ ‖(U : E →L[ℝ] E) x‖) :
    ‖(↑U⁻¹ : E →L[ℝ] E)‖ ≤ m⁻¹ := by
  refine opNorm_le_bound _ (by positivity) fun y => ?_
  rw [le_inv_mul_iff₀ hm]
  have h := lower ((↑U⁻¹ : E →L[ℝ] E) y)
  change _ ≤ ‖((U : E →L[ℝ] E) * ↑U⁻¹) y‖ at h
  rw [Units.mul_inv] at h
  exact h

variable [CompleteSpace E]

private theorem nearby {F G : E →L[ℝ] E} (hm : 0 < m)
    (lower : ∀ x, m * ‖x‖ ≤ ‖F x‖) (dist : ‖G - F‖ < m) (unit : IsUnit F) :
    IsUnit G := by
  obtain ⟨U, rfl⟩ := unit
  nontriviality (E →L[ℝ] E)
  exact (U.ofNearby G (dist.trans_le
    ((le_inv_comm₀ hm (Units.norm_pos U⁻¹)).mpr (inverse_bound U hm lower)))).isUnit

/-- A positive minimum modulus propagates invertibility in either direction
along a connected path. The initial unit supplies the range condition. -/
theorem inverse_on_path {P : Type*} [TopologicalSpace P] {s : Set P} (hs : IsPreconnected s)
    {F : P → E →L[ℝ] E} (hc : ContinuousOn F s) (hm : 0 < m)
    (lower : ∀ a ∈ s, ∀ x, m * ‖x‖ ≤ ‖F a x‖)
    {a b : P} (ha : a ∈ s) (hb : b ∈ s) (start : IsUnit (F a)) :
    ∃ H : E ≃L[ℝ] E, H.toContinuousLinearMap = F b ∧ ‖H.symm.toContinuousLinearMap‖ ≤ m⁻¹ := by
  have step (x : P) (hx : x ∈ s) :
      ∀ᶠ y in 𝓝[s] x, (IsUnit (F x) → IsUnit (F y)) ∧ (IsUnit (F y) → IsUnit (F x)) := by
    filter_upwards [self_mem_nhdsWithin, (hc x hx).eventually (Metric.ball_mem_nhds _ hm)]
      with y hy hd
    rw [dist_eq_norm] at hd
    exact ⟨nearby hm (lower x hx) hd, nearby hm (lower y hy) (by rwa [norm_sub_rev])⟩
  have finish := hs.induction₂' (fun x y => IsUnit (F x) → IsUnit (F y)) step
    (fun _ _ _ _ _ _ u v => v ∘ u) ha hb start
  obtain ⟨U, hU⟩ := finish
  refine ⟨ContinuousLinearEquiv.ofUnit U, hU, inverse_bound U hm ?_⟩
  rw [hU]
  exact lower b hb

end Navier.Analysis

/-- info: 'Navier.Analysis.inverse_on_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.inverse_on_path
