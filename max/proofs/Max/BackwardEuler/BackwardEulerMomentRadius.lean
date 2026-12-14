import Max.BackwardEuler.BackwardEulerMomentRegeneration
import Max.Arithmetic.FiniteDimensionalConvexHull
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-! # A raw Euclidean radius for sparse Euler moments -/

namespace Max.LossRelative

open Set Metric
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

/-- The target in the original moment coordinates. -/
def eulerPowerMomentVector {m : ℕ} (γ : ℝ) (degree : Fin m → ℕ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => eulerPowerMoment γ (degree i)

/-- The common-law moment hull for base values in the submitted window. -/
def eulerPowerMomentHull {m : ℕ} (b : ℝ) (degree : Fin m → ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  convexHull ℝ ((fun x : ℝ => WithLp.toLp 2 (fun i => x ^ degree i)) '' Icc b 1)

/-- One checked finite law supplies the improved-cutoff premise. -/
theorem eulerPowerMomentVector_mem_hull_of_power_moments {γ c : ℝ} {m : ℕ}
    {J : Type*} [Fintype J] (degree : Fin m → ℕ) (node weight : J → ℝ)
    (support : ∀ j, node j ∈ Icc c 1) (nonneg : ∀ j, 0 ≤ weight j) (mass : ∑ j, weight j = 1)
    (moments : ∀ i, ∑ j, weight j * node j ^ degree i = eulerPowerMoment γ (degree i)) :
    eulerPowerMomentVector γ degree ∈ eulerPowerMomentHull c degree := by
  let curve (x : ℝ) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => x ^ degree i)
  change eulerPowerMomentVector γ degree ∈ convexHull ℝ (curve '' Icc c 1)
  refine mem_convexHull_of_exists_fintype weight (fun j => curve (node j))
    nonneg mass (fun j => mem_image_of_mem curve (support j)) ?_
  ext i
  simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, curve, PiLp.toLp_apply,
    smul_eq_mul, eulerPowerMomentVector] using moments i

/-- A witness at a strictly better cutoff gives the closed raw Euclidean ball
of the elementary two-node radius. -/
theorem closedBall_subset_eulerPowerMomentHull_of_slack {γ b c Δ : ℝ} (hγ : 0 < γ)
    (hb : 0 ≤ b) (hΔ : 0 < Δ) (hc : c ≤ 1) (slack : b + Δ ≤ c)
    {m D : ℕ} (hm : 0 < m) (degree : Fin m → ℕ) (positive : ∀ i, 0 < degree i)
    (bounded : ∀ i, degree i ≤ D) (distinct : Function.Injective degree)
    (improved : eulerPowerMomentVector γ degree ∈ eulerPowerMomentHull c degree) :
    let h := min (min Δ γ) (D : ℝ)⁻¹ / (2 * (m : ℝ))
    closedBall (eulerPowerMomentVector γ degree)
      ((h / 4) ^ (2 * m) / (8 * γ * (m : ℝ) ^ 3 * (D : ℝ))) ⊆ eulerPowerMomentHull b degree := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin m)
  let a : E := eulerPowerMomentVector γ degree
  let curve (x : ℝ) : E := WithLp.toLp 2 (fun i => x ^ degree i)
  let S : Set E := curve '' Icc b 1
  have hb1 : 1 ∈ Icc b 1 := ⟨by linarith, le_rfl⟩
  have one_mem : curve 1 ∈ S := mem_image_of_mem curve hb1
  have hcurve : Continuous curve :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
      (continuous_pi fun i => continuous_id.pow (degree i))
  have closed : IsClosed (convexHull ℝ S) :=
    (isCompact_convexHull_of_nonempty (isCompact_Icc.image hcurve) ⟨curve 1, one_mem⟩).isClosed
  obtain ⟨J, _, weight, z, nonneg, mass, support, mean⟩ :=
    mem_convexHull_iff_exists_fintype.mp improved
  choose node supp maps using support
  have moments (i : Fin m) : ∑ j, weight j * node j ^ degree i = eulerPowerMoment γ (degree i) := by
    have eq := congrArg (fun v : E => v.ofLp i) mean
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, ← maps, PiLp.smul_apply, PiLp.toLp_apply,
      smul_eq_mul, eulerPowerMomentVector] using eq
  intro y near
  change y ∈ convexHull ℝ S
  by_contra missing
  obtain ⟨f, level, majorizes, above⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ S) closed missing
  have f_ne : f ≠ 0 := by
    intro zero
    have contradiction := (majorizes _ (subset_convexHull ℝ S one_mem)).trans above
    simp [zero] at contradiction
  let v := (InnerProductSpace.toDual ℝ E).symm f
  have hv : 0 < ‖v‖ := by simpa only [v, LinearIsometryEquiv.norm_map] using norm_pos_iff.mpr f_ne
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']
  have unit : ∑ i, (u i) ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow]
  have eval (p : E) : ‖v‖ * ⟪u, p⟫_ℝ = f p := by
    change ‖v‖ * ⟪‖v‖⁻¹ • v, p⟫_ℝ = f p
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]
    exact InnerProductSpace.toDual_symm_apply
  have direction (x : ℝ) (hx : x ∈ Icc b 1) :
      ∑ i, u i * x ^ degree i ≤ level / ‖v‖ := by
    have coord : ⟪u, curve x⟫_ℝ = ∑ i, u i * x ^ degree i := by
      change (∑ i, ⟪u i, x ^ degree i⟫_ℝ) = _
      simp only [Real.inner_apply, mul_comm]
    rw [← coord, le_div_iff₀ hv, mul_comm, eval]
    exact (majorizes _ (subset_convexHull ℝ S (mem_image_of_mem curve hx))).le
  have deficit := eulerPowerMoment_support_deficit_ge_E1 hγ hb hΔ hc slack hm degree positive
    bounded distinct node weight supp nonneg mass moments (fun i => u i) unit (level / ‖v‖) direction
  have sep : level / ‖v‖ < ⟪u, y⟫_ℝ := by
    rw [div_lt_iff₀ hv, mul_comm, eval]
    exact above
  have displacement := real_inner_le_norm u (y - a)
  rw [hu, one_mul] at displacement
  have hnear := mem_closedBall.mp near
  rw [dist_eq_norm] at hnear
  have directionNear := displacement.trans hnear
  have center : ⟪u, a⟫_ℝ = ∑ i, u i * eulerPowerMoment γ (degree i) := by
    change (∑ i, ⟪u i, eulerPowerMoment γ (degree i)⟫_ℝ) = _
    simp only [Real.inner_apply, mul_comm]
  rw [inner_sub_right, center] at directionNear
  linarith only [directionNear, deficit, sep]

/-- info: 'Max.LossRelative.closedBall_subset_eulerPowerMomentHull_of_slack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closedBall_subset_eulerPowerMomentHull_of_slack

end

end Max.LossRelative
