import Max.Arithmetic.FiniteProbeRecovery
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.Matrix

/-! # Attainment of the fixed-design affine minimax value

On the compact difference set of observations, each coefficient row defines a
continuous function of the observed read difference. The space of these
functions is finite-dimensional, even when many rows induce the same function.
Best uniform approximation to the target difference gives an optimal row.
-/

namespace Max.FiniteProbeRecovery

open Matrix Set
open scoped BigOperators Pointwise

set_option autoImplicit false

noncomputable section

variable {n : ℕ}

private def rowFunction (D : Set (Outcome n)) : Reads n →ₗ[ℝ] C(D, ℝ) where
  toFun c := ⟨fun p => c ⬝ᵥ p.val.1, continuous_const.dotProduct (continuous_fst.comp continuous_subtype_val)⟩
  map_add' c e := ContinuousMap.ext fun p => add_dotProduct c e p.val.1
  map_smul' a c := ContinuousMap.ext fun p => smul_dotProduct a c p.val.1

private def targetFunction (D : Set (Outcome n)) : C(D, ℝ) :=
  ⟨fun p => p.val.2, continuous_snd.comp continuous_subtype_val⟩

/-- A finite-dimensional subspace contains a closest point to any vector of a
real normed space. Outside the displayed ball the zero vector does at least as
well. This applies to the zero subspace. -/
private theorem closest_in_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) [FiniteDimensional ℝ S] (f : E) :
    ∃ g : S, ∀ h : S, ‖f - (g : E)‖ ≤ ‖f - (h : E)‖ := by
  let ball := Metric.closedBall (0 : S) (2*‖f‖)
  have zero : (0 : S) ∈ ball := by simp [ball, norm_nonneg]
  have cont : Continuous (fun g : S => ‖f - (g : E)‖) :=
    (continuous_const.sub continuous_subtype_val).norm
  obtain ⟨g, _, best⟩ := (isCompact_closedBall (0 : S) (2*‖f‖)).exists_isMinOn
    (show ball.Nonempty from ⟨0, zero⟩) cont.continuousOn
  refine ⟨g, fun h => ?_⟩
  by_cases hh : h ∈ ball
  · exact isMinOn_iff.mp best h hh
  · have farther : 2*‖f‖ < ‖(h : E)‖ := by simpa [ball, Metric.mem_closedBall] using hh
    have triangle : ‖(h : E)‖ ≤ ‖f-(h : E)‖ + ‖f‖ := by
      simpa only [sub_add_cancel, norm_sub_rev (h : E) f] using norm_add_le ((h : E)-f) f
    have atZero : ‖f - (g : E)‖ ≤ ‖f‖ := by simpa using isMinOn_iff.mp best 0 zero
    linarith only [triangle, farther, atZero]

private theorem envelope_iff_norm {A : Set (Outcome n)} [CompactSpace (A-A : Set (Outcome n))]
    [Nonempty (A-A : Set (Outcome n))] (c : Reads n) (u : ℝ) :
    envelope (A-A) c u ↔ ‖targetFunction (A-A) - rowFunction (A-A) c‖ ≤ u := by
  rw [ContinuousMap.norm_le_of_nonempty]
  constructor
  · intro h p
    have rev : -p.val ∈ A-A := by
      obtain ⟨a, ha, b, hb, eqn⟩ := p.property
      rw [← eqn, neg_sub]
      exact Set.sub_mem_sub hb ha
    have lo := h (-p.val) rev
    change -p.val.2 - (c ⬝ᵥ -p.val.1) ≤ u at lo
    rw [dotProduct_neg] at lo
    change |p.val.2 - (c ⬝ᵥ p.val.1)| ≤ u
    exact abs_le.mpr ⟨by linarith only [lo], h _ p.property⟩
  · intro h p hp
    exact le_of_abs_le (h ⟨p, hp⟩)

/-- Some coefficient row attains the greatest same-read target gap.
The finite-dimensional image of the rows accommodates arbitrary read rank. -/
theorem width_envelope_attained {A : Set (Outcome n)} (compact : IsCompact A)
    (convex : Convex ℝ A) {w : ℝ} (width : IsGreatest (gaps A) w) :
    ∃ c : Reads n, envelope (A-A) c w := by
  let D := A-A
  haveI : CompactSpace D := by
    apply isCompact_iff_compactSpace.mp
    change IsCompact (A-A)
    rw [← Set.sub_image_prod]
    exact (compact.prod compact).image (continuous_fst.sub continuous_snd)
  haveI : Nonempty D := ⟨⟨(0, w), width.1⟩⟩
  obtain ⟨g, best⟩ := closest_in_range (rowFunction D).range (targetFunction D)
  obtain ⟨c, eqn⟩ := g.property
  refine ⟨c, (envelope_iff_norm c w).mpr ?_⟩
  have lower : ‖targetFunction D - (g : C(D, ℝ))‖ ∈
      lowerBounds {u | ∃ b, envelope (A-A) b u} := by
    rintro u ⟨b, sound⟩
    exact (best ⟨rowFunction D b, LinearMap.mem_range_self _ _⟩).trans
      ((envelope_iff_norm b u).mp sound)
  change ‖targetFunction D - rowFunction D c‖ ≤ w
  rw [eqn]
  exact (width_isGLB_envelopes compact convex width).2 lower

/-- An intercept at the middle of the residual range makes the optimal row an
affine estimator attaining the unrestricted worst-case radius. -/
theorem affine_minimax_radius {A : Set (Outcome n)} (compact : IsCompact A)
    (convex : Convex ℝ A) {w : ℝ} (width : IsGreatest (gaps A) w) :
    IsLeast {r : ℝ | ∃ (c : Reads n) (b : ℝ), riskLe A (fun y => b + c ⬝ᵥ y) r} (w/2) := by
  obtain ⟨c, sound⟩ := width_envelope_attained compact convex width
  let residual (p : Outcome n) := p.2 - c ⬝ᵥ p.1
  have cont : Continuous residual := continuous_snd.sub (continuous_const.dotProduct continuous_fst)
  obtain ⟨p, hp, _⟩ := mem_gaps.mp width.1
  obtain ⟨q, hq, greatest⟩ := compact.exists_isMaxOn ⟨p, hp⟩ cont.continuousOn
  refine ⟨⟨c, residual q - w/2, ?_⟩, ?_⟩
  · intro x hx
    have hi : residual x ≤ residual q := isMaxOn_iff.mp greatest x hx
    have lo := sound (q-x) (Set.sub_mem_sub hq hx)
    change q.2 - x.2 - c ⬝ᵥ (q.1-x.1) ≤ w at lo
    rw [dotProduct_sub] at lo
    dsimp [residual] at hi ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rintro r ⟨a, b, sound'⟩
    exact (minimax_radius compact width).2 ⟨_, sound'⟩

end

end Max.FiniteProbeRecovery

/-- info: 'Max.FiniteProbeRecovery.width_envelope_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FiniteProbeRecovery.width_envelope_attained

/-- info: 'Max.FiniteProbeRecovery.affine_minimax_radius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FiniteProbeRecovery.affine_minimax_radius
