import Mhd.Hall.HallMidpointRate
import Mhd.Hall.HallTerminalObservation
import Mathlib.Data.Fin.VecNotation

/-!
# Conditioning of the native implicit Hall midpoint equation

The initial fluctuation bounds the norm of every exact midpoint. Testing the
residual against the midpoint error then requires a quadratic rate bound only
on the unit sphere in the range of the native curl. The candidate can have any
energy in that sector.
-/

namespace Mhd.HallMidpoint

open HallAdjoint (Triple dot)
open HallAdjoint.Periodic (pair)
open HallTerminalObservation (nativeSize)
open NativeHallGuide

variable {Site : Type*}

/-- Residual for a midpoint fluctuation `x` with initial fluctuation `x₀`. -/
noncomputable def midpointResidual (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (h : ℝ) (x₀ x : Density Site) : Density Site :=
  x - x₀ - (h / 2) • rate grid k (x + constant guide)

/-- Full Faraday residual evaluated on the two total face fields. -/
noncomputable def faradayResidual (grid : Grid Site) (k : Site → ℝ) (h : ℝ)
    (b₀ b₁ : Density Site) : Density Site :=
  b₁ - b₀ - h • rate grid k (midpoint b₀ b₁)

/-- The same guide is present in both endpoint fields. Their full residual is
twice the residual evaluated at the midpoint fluctuation. -/
theorem faradayResidual_eq_two_smul (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (h : ℝ) (x₀ x : Density Site) :
    faradayResidual grid k h (x₀ + constant guide) (x + constant guide) =
      (2 : ℝ) • midpointResidual grid k guide h x₀ (midpoint x₀ x) := by
  have hm : midpoint (x₀ + constant guide) (x + constant guide) =
      midpoint x₀ x + constant guide := by
    unfold NativeHallGuide.midpoint
    module
  rw [faradayResidual, hm, midpointResidual]
  unfold NativeHallGuide.midpoint
  module

/-- The signed rate is a curl, so every root inherits the initial sector. -/
theorem midpoint_root_in_range (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (h : ℝ) {x₀ x : Density Site} (h₀ : x₀ ∈ LinearMap.range (curl grid))
    (hx : midpointResidual grid k guide h x₀ x = 0) :
    x ∈ LinearMap.range (curl grid) := by
  have hstep := sub_eq_iff_eq_add.mp (sub_eq_zero.mp hx)
  rw [hstep]
  exact (LinearMap.range (curl grid)).add_mem
    ((LinearMap.range (curl grid)).smul_mem _ (rate_in_range grid k _)) h₀

variable [Fintype Site]

private def component (u : Density Site) (p : Site × Fin 3) : ℝ :=
  ![(u p.1).1, (u p.1).2.1, (u p.1).2.2] p.2

private theorem metricPair_eq_sum (grid : Grid Site) (u v : Density Site) :
    metricPair grid u v = grid.volume * ∑ p, component u p * component v p := by
  simp [metricPair, pair, dot, Fintype.sum_prod_type, Fin.sum_univ_succ, component, add_assoc]

theorem nativeSize_nonneg (grid : Grid Site) (u : Density Site) : 0 ≤ nativeSize grid u :=
  Real.sqrt_nonneg _

theorem nativeSize_sq (grid : Grid Site) (u : Density Site) :
    nativeSize grid u ^ 2 = metricPair grid u u := by
  apply Real.sq_sqrt
  rw [metricPair_eq_sum]
  exact mul_nonneg grid.volume_pos.le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

@[simp] theorem nativeSize_zero (grid : Grid Site) : nativeSize grid (0 : Density Site) = 0 := by
  simp [nativeSize, metricPair, pair, dot]

theorem nativeSize_eq_zero_iff (grid : Grid Site) (u : Density Site) :
    nativeSize grid u = 0 ↔ u = 0 := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ nativeSize_zero grid⟩
  have hsq := nativeSize_sq grid u
  rw [hu, zero_pow (by decide : 2 ≠ 0), metricPair_eq_sum] at hsq
  have hsum := (mul_eq_zero.mp hsq.symm).resolve_left grid.volume_pos.ne'
  have hcomponent (p : Site × Fin 3) : component u p = 0 := by
    have hp := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ mul_self_nonneg (component u i))).mp hsum p (Finset.mem_univ p)
    exact (mul_eq_zero.mp hp).elim id id
  funext q
  exact Prod.ext (hcomponent (q, 0)) (Prod.ext (hcomponent (q, 1)) (hcomponent (q, 2)))

theorem nativeSize_smul (grid : Grid Site) (c : ℝ) (u : Density Site) :
    nativeSize grid (c • u) = |c| * nativeSize grid u := by
  apply (sq_eq_sq₀ (nativeSize_nonneg grid _) (mul_nonneg (abs_nonneg c) (nativeSize_nonneg grid u))).mp
  rw [nativeSize_sq, mul_pow, sq_abs, nativeSize_sq, metricPair_smul_left, metricPair_smul_right]
  ring

/-- Cauchy–Schwarz in the native cell-volume metric, including its three face
components at each anchor. -/
theorem abs_metricPair_le (grid : Grid Site) (u v : Density Site) :
    |metricPair grid u v| ≤ nativeSize grid u * nativeSize grid v := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (nativeSize_nonneg grid u) (nativeSize_nonneg grid v))
  rw [mul_pow, nativeSize_sq, nativeSize_sq, metricPair_eq_sum, metricPair_eq_sum,
    metricPair_eq_sum, mul_pow]
  calc
    _ ≤ grid.volume ^ 2 * ((∑ p, component u p ^ 2) * ∑ p, component v p ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ (component u) (component v))
        (sq_nonneg _)
    _ = _ := by simp only [sq]; ring

/-- An upper bound for the rate on the native unit sphere of exact curls. -/
def UnitRateBound (grid : Grid Site) (k : Site → ℝ) (M : ℝ) : Prop :=
  ∀ v ∈ LinearMap.range (curl grid), nativeSize grid v = 1 → nativeSize grid (rate grid k v) ≤ M

theorem rate_bound_of_unit (grid : Grid Site) (k : Site → ℝ) {M : ℝ}
    (hbound : UnitRateBound grid k M) {v : Density Site} (hv : v ∈ LinearMap.range (curl grid)) :
    nativeSize grid (rate grid k v) ≤ M * nativeSize grid v ^ 2 := by
  by_cases hzero : nativeSize grid v = 0
  · obtain rfl := (nativeSize_eq_zero_iff grid v).mp hzero
    have hz : rate grid k (0 : Density Site) = 0 := by
      simpa only [zero_smul, zero_pow (by decide : 2 ≠ 0)] using
        rate_smul grid k 0 (0 : Density Site)
    simp [hz]
  · let w := (nativeSize grid v)⁻¹ • v
    have hunit : nativeSize grid w = 1 := by
      rw [show w = (nativeSize grid v)⁻¹ • v from rfl, nativeSize_smul,
        abs_of_nonneg (inv_nonneg.mpr (nativeSize_nonneg grid v)), inv_mul_cancel₀ hzero]
    have hw := hbound w ((LinearMap.range (curl grid)).smul_mem _ hv) hunit
    have hrecover : nativeSize grid v • w = v := by
      rw [show w = (nativeSize grid v)⁻¹ • v from rfl, smul_smul, mul_inv_cancel₀ hzero, one_smul]
    calc
      _ = nativeSize grid (rate grid k (nativeSize grid v • w)) := by rw [hrecover]
      _ = nativeSize grid v ^ 2 * nativeSize grid (rate grid k w) := by
        rw [rate_smul, nativeSize_smul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ M * nativeSize grid v ^ 2 := by
        rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)

/-- Orthogonality places every exact midpoint in the initial fluctuation ball,
at every step size. -/
theorem midpoint_root_radius (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (h : ℝ) {x₀ x : Density Site} (hx : midpointResidual grid k guide h x₀ x = 0) :
    nativeSize grid x ≤ nativeSize grid x₀ := by
  have hwork := congrArg (metricPair grid x) (sub_eq_zero.mp hx)
  rw [metricPair_sub_right, metricPair_smul_right, rate_work, mul_zero] at hwork
  rcases (nativeSize_nonneg grid x).eq_or_lt with hz | hpos
  · rw [← hz]; exact nativeSize_nonneg grid x₀
  · apply le_of_mul_le_mul_left _ hpos
    calc
      nativeSize grid x * nativeSize grid x = metricPair grid x x₀ := by
        rw [← sq, nativeSize_sq]; exact sub_eq_zero.mp hwork
      _ ≤ _ := (le_abs_self _).trans (abs_metricPair_le grid x x₀)

private theorem residual_difference_work (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (h : ℝ) (x₀ x y : Density Site) :
    metricPair grid (x - y)
        (midpointResidual grid k guide h x₀ x - midpointResidual grid k guide h x₀ y) =
      nativeSize grid (x - y) ^ 2 + (h / 2) * metricPair grid y (rate grid k (x - y)) := by
  have hd : midpointResidual grid k guide h x₀ x - midpointResidual grid k guide h x₀ y =
      (x - y) - (h / 2) • (rate grid k (x + constant guide) - rate grid k (y + constant guide)) := by
    simp only [midpointResidual, smul_sub]
    abel
  rw [hd, metricPair_sub_right, metricPair_smul_right, difference_work, nativeSize_sq]
  ring

/-- A bound for the midpoint state error from the actual native Faraday rate.
Only the exact midpoint uses the initial energy ball. -/
theorem midpoint_error_le (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    {h R M : ℝ} {x₀ x y : Density Site}
    (hh : 0 ≤ h) (hM : 0 ≤ M) (h₀ : x₀ ∈ LinearMap.range (curl grid))
    (hR : nativeSize grid x₀ ≤ R) (hbound : UnitRateBound grid k M)
    (hstep : h * R * M / 2 < 1) (hx : x ∈ LinearMap.range (curl grid))
    (hy : midpointResidual grid k guide h x₀ y = 0) :
    nativeSize grid (x - y) ≤
      (1 - h * R * M / 2)⁻¹ * nativeSize grid (midpointResidual grid k guide h x₀ x) := by
  let d := x - y
  let r := midpointResidual grid k guide h x₀ x
  have hd : d ∈ LinearMap.range (curl grid) :=
    (LinearMap.range (curl grid)).sub_mem hx (midpoint_root_in_range grid k guide h h₀ hy)
  have hyr := (midpoint_root_radius grid k guide h hy).trans hR
  have hg : |metricPair grid y (rate grid k d)| ≤ R * M * nativeSize grid d ^ 2 := by
    calc
      _ ≤ nativeSize grid y * nativeSize grid (rate grid k d) := abs_metricPair_le grid _ _
      _ ≤ nativeSize grid y * (M * nativeSize grid d ^ 2) :=
        mul_le_mul_of_nonneg_left (rate_bound_of_unit grid k hbound hd) (nativeSize_nonneg grid y)
      _ ≤ R * (M * nativeSize grid d ^ 2) :=
        mul_le_mul_of_nonneg_right hyr (mul_nonneg hM (sq_nonneg _))
      _ = _ := by ring
  have hlow := mul_le_mul_of_nonneg_left (abs_le.mp hg).1 (show 0 ≤ h / 2 by positivity)
  have hwork := residual_difference_work grid k guide h x₀ x y
  rw [hy, sub_zero] at hwork
  change metricPair grid d r = nativeSize grid d ^ 2 + (h / 2) * metricPair grid y (rate grid k d)
    at hwork
  have hcs := (le_abs_self _).trans (abs_metricPair_le grid d r)
  have hcoercive : (1 - h * R * M / 2) * nativeSize grid d ≤ nativeSize grid r := by
    rcases (nativeSize_nonneg grid d).eq_or_lt with hz | hpos
    · rw [← hz, mul_zero]; exact nativeSize_nonneg grid r
    · apply le_of_mul_le_mul_left _ hpos
      nlinarith only [hwork, hcs, hlow]
  rw [← div_eq_inv_mul, le_div_iff₀ (sub_pos.mpr hstep), mul_comm]
  exact hcoercive

/-- Within the certified step size the midpoint equation has at most one root. -/
theorem midpoint_root_unique (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    {h R M : ℝ} {x₀ x y : Density Site}
    (hh : 0 ≤ h) (hM : 0 ≤ M) (h₀ : x₀ ∈ LinearMap.range (curl grid))
    (hR : nativeSize grid x₀ ≤ R) (hbound : UnitRateBound grid k M)
    (hstep : h * R * M / 2 < 1) (hx : midpointResidual grid k guide h x₀ x = 0)
    (hy : midpointResidual grid k guide h x₀ y = 0) : x = y := by
  have hle := midpoint_error_le grid k guide hh hM h₀ hR hbound hstep
    (midpoint_root_in_range grid k guide h h₀ hx) hy
  rw [hx, nativeSize_zero, mul_zero] at hle
  exact sub_eq_zero.mp ((nativeSize_eq_zero_iff grid _).mp
    (le_antisymm hle (nativeSize_nonneg grid _)))

/-- With a common start, both endpoint error and full Faraday residual are
twice their midpoint counterparts. Thus the same inverse factor bounds the
terminal magnetic-field error. -/
theorem endpoint_error_le (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    {h R M : ℝ} {x₀ x y : Density Site}
    (hh : 0 ≤ h) (hM : 0 ≤ M) (h₀ : x₀ ∈ LinearMap.range (curl grid))
    (hR : nativeSize grid x₀ ≤ R) (hbound : UnitRateBound grid k M)
    (hstep : h * R * M / 2 < 1) (hx : x ∈ LinearMap.range (curl grid))
    (hy : faradayResidual grid k h (x₀ + constant guide) (y + constant guide) = 0) :
    nativeSize grid ((x + constant guide) - (y + constant guide)) ≤ (1 - h * R * M / 2)⁻¹ *
      nativeSize grid (faradayResidual grid k h (x₀ + constant guide) (x + constant guide)) := by
  have hr := congrArg (fun v : Density Site ↦ (1 / 2 : ℝ) • v) hy
  norm_num [faradayResidual_eq_two_smul, smul_smul] at hr
  have hxmid : midpoint x₀ x ∈ LinearMap.range (curl grid) :=
    (LinearMap.range (curl grid)).smul_mem _ ((LinearMap.range (curl grid)).add_mem h₀ hx)
  have hle := midpoint_error_le grid k guide hh hM h₀ hR hbound hstep hxmid hr
  have herr : (x + constant guide) - (y + constant guide) =
      (2 : ℝ) • (midpoint x₀ x - midpoint x₀ y) := by
    unfold NativeHallGuide.midpoint
    module
  rw [herr, faradayResidual_eq_two_smul, nativeSize_smul, nativeSize_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [hle]

/-- info: 'Mhd.HallMidpoint.rate_bound_of_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rate_bound_of_unit

/-- info: 'Mhd.HallMidpoint.midpoint_root_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midpoint_root_radius

/-- info: 'Mhd.HallMidpoint.midpoint_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midpoint_error_le

/-- info: 'Mhd.HallMidpoint.midpoint_root_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midpoint_root_unique

/-- info: 'Mhd.HallMidpoint.endpoint_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_error_le

end Mhd.HallMidpoint
