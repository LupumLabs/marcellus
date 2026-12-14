import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith

/-!
# Selecting nonnegative quadratic pieces

A midpoint-convex finite maximum is unchanged by discarding all quadratic
forms with a negative direction. Among the active sets contained in a given
one, a minimal set persists on an open neighborhood.
-/

namespace Navier.Analysis

open Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem nonneg_of_local (p : E → ℝ)
    (mid : ∀ x y, 2 * p x ≤ p (x + y) + p (x - y))
    (A : E →L[ℝ] E) (x : E) (near : ∀ᶠ z in 𝓝 x, ⟪z, A z⟫_ℝ = p z) (y : E) :
    0 ≤ ⟪y, A y⟫_ℝ := by
  have small : Tendsto (fun h : ℝ => h • y) (𝓝[>] 0) (𝓝 (0 : E)) := by
    simpa using! ((continuous_id.smul continuous_const :
      Continuous (fun h : ℝ => h • y)).continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have plus : Tendsto (fun h : ℝ => x + h • y) (𝓝[>] 0) (𝓝 x) := by
    simpa only [add_zero] using! small.const_add x
  have minus : Tendsto (fun h : ℝ => x - h • y) (𝓝[>] 0) (𝓝 x) := by
    simpa only [sub_zero] using! small.const_sub x
  obtain ⟨h, hp, hm, hh⟩ := ((plus.eventually near).and
    ((minus.eventually near).and self_mem_nhdsWithin)).exists
  have bound := mid x (h • y)
  rw [← near.self_of_nhds, ← hp, ← hm] at bound
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right] at bound
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (show 0 < h from hh))
  linarith only [bound]

/-- At each point a nonnegative quadratic piece attains the maximum.
The operators need not be self-adjoint. -/
theorem positive_active [CompleteSpace E] {ι : Type*} [Finite ι]
    (p : E → ℝ) (mid : ∀ x y, 2 * p x ≤ p (x + y) + p (x - y))
    (M : ι → E →L[ℝ] E)
    (active : ∀ x, IsGreatest (Set.range fun i => ⟪x, M i x⟫_ℝ) (p x)) (x : E) :
    ∃ i, (∀ y, 0 ≤ ⟪y, M i y⟫_ℝ) ∧ ⟪x, M i x⟫_ℝ = p x := by
  let wins (z : E) := {i | ⟪z, M i z⟫_ℝ = p z}
  obtain ⟨_, sub, ⟨z, rfl⟩, minimal⟩ :=
    exists_minimal_le_of_wellFoundedLT (· ∈ Set.range wins) (wins x) (Set.mem_range_self x)
  obtain ⟨i, hi⟩ := (active z).1
  have top (j : ι) (y : E) : ⟪y, M j y⟫_ℝ ≤ p y := (active y).2 ⟨j, rfl⟩
  have cont (j : ι) : Continuous (fun y => ⟪y, M j y⟫_ℝ) := continuous_id.inner (M j).continuous
  have stable : ∀ᶠ y in 𝓝 z, ∀ j, j ∈ wins y → j ∈ wins z := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j ∈ wins z
    · exact Eventually.of_forall fun _ _ => hj
    have lt : ⟪z, M j z⟫_ℝ < ⟪z, M i z⟫_ℝ := (top j z).lt_of_ne hj |>.trans_eq hi.symm
    filter_upwards [(cont j).continuousAt.eventually_lt (cont i).continuousAt lt] with y hy h
    exact ((hy.trans_le (top i y)).ne h).elim
  refine ⟨i, nonneg_of_local p mid (M i) z ?_, sub hi⟩
  filter_upwards [stable] with y hy
  exact minimal (Set.mem_range_self y) (fun _ h => hy _ h) hi

end Navier.Analysis

/-- info: 'Navier.Analysis.positive_active' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.positive_active
