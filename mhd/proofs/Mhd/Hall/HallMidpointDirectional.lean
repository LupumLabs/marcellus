import Mhd.Hall.HallMidpointBranchBounds

/-!
# Directional work, linear guide preconditioning, and direct work for Hall midpoint steps

This module formalizes three native structural properties of the implicit Hall
midpoint step on `V = range (curl grid)`:

1. The centered directional-work identity holds for arbitrarily large
   displacements `d`, giving global root localization `‖m - c‖ ≤ η₀ / α` and
   global conditioning `κ = α - h M η₀ / (2 α)` beyond the small-step cutoff.
2. Separating the constant guide yields a skew-adjoint linear operator `L_g`
   on `V`, so `I - (h / 2) L_g` satisfies `‖(I - (h / 2) L_g) v‖ ≥ ‖v‖` for all
   real `h` and arbitrary guide magnitude.
3. For a constant guide, the direct electric work `⟨E_k(z + g), g⟩` has zero
   linear term in `z` and admits an exact first-plus-second-order perturbation
   identity about any midpoint center `c`.
-/

namespace Mhd.HallMidpoint

open HallAdjoint (Triple dot hallCross)
open HallAdjoint.Periodic (pair)
open HallTerminalObservation (nativeSize)
open NativeHallGuide

variable {Site : Type*}

/-- Bilinear Hall electric field: gathered current from `u` crossed with
gathered magnetic pairing from `v`. -/
noncomputable def bilinearElectric (grid : Grid Site) (k : Site → ℝ)
    (u v : Density Site) : Density Site :=
  scatter grid fun q ↦
    hallCross (k q) (gatherEdges grid (current grid u) q)
      (gatherEdges grid (pairing grid v) q)

/-- Bilinear Hall face rate `B(u, v) = -D E_k(u, v)`. -/
noncomputable def bilinearRate (grid : Grid Site) (k : Site → ℝ)
    (u v : Density Site) : Density Site :=
  -curl grid (bilinearElectric grid k u v)

theorem bilinearRate_self (grid : Grid Site) (k : Site → ℝ) (v : Density Site) :
    bilinearRate grid k v v = rate grid k v := rfl

theorem bilinearRate_in_range (grid : Grid Site) (k : Site → ℝ) (u v : Density Site) :
    bilinearRate grid k u v ∈ LinearMap.range (curl grid) :=
  ⟨-bilinearElectric grid k u v, by simp only [bilinearRate, map_neg]⟩

private theorem hallCross_add_left (k : ℝ) (u₁ u₂ v : Triple) :
    hallCross k (u₁ + u₂) v = hallCross k u₁ v + hallCross k u₂ v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hallCross] <;> ring

private theorem hallCross_add_right (k : ℝ) (u v₁ v₂ : Triple) :
    hallCross k u (v₁ + v₂) = hallCross k u v₁ + hallCross k u v₂ := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hallCross] <;> ring

private theorem hallCross_smul_left (k c : ℝ) (u v : Triple) :
    hallCross k (c • u) v = c • hallCross k u v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hallCross, smul_eq_mul] <;> ring

private theorem hallCross_zero_left (k : ℝ) (v : Triple) :
    hallCross k 0 v = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hallCross]

theorem bilinearElectric_add_left (grid : Grid Site) (k : Site → ℝ) (u₁ u₂ v : Density Site) :
    bilinearElectric grid k (u₁ + u₂) v =
      bilinearElectric grid k u₁ v + bilinearElectric grid k u₂ v := by
  unfold bilinearElectric
  rw [← map_add (scatter grid)]
  congr 1
  funext q
  simp only [map_add, Pi.add_apply, hallCross_add_left]

theorem bilinearElectric_add_right (grid : Grid Site) (k : Site → ℝ) (u v₁ v₂ : Density Site) :
    bilinearElectric grid k u (v₁ + v₂) =
      bilinearElectric grid k u v₁ + bilinearElectric grid k u v₂ := by
  unfold bilinearElectric
  rw [← map_add (scatter grid)]
  congr 1
  funext q
  simp only [map_add, Pi.add_apply, hallCross_add_right]

theorem bilinearElectric_smul_left (grid : Grid Site) (k : Site → ℝ) (c : ℝ)
    (u v : Density Site) :
    bilinearElectric grid k (c • u) v = c • bilinearElectric grid k u v := by
  unfold bilinearElectric
  rw [← map_smul (scatter grid)]
  congr 1
  funext q
  simp only [map_smul, Pi.smul_apply, hallCross_smul_left]

theorem bilinearElectric_constant_left (grid : Grid Site) (k : Site → ℝ)
    (guide : Triple) (v : Density Site) :
    bilinearElectric grid k (constant guide) v = 0 := by
  unfold bilinearElectric
  have hz : (fun q ↦ hallCross (k q) (gatherEdges grid (current grid (constant guide)) q)
      (gatherEdges grid (pairing grid v) q)) = (0 : Density Site) := by
    funext q
    simp only [current_constant, map_zero, Pi.zero_apply, hallCross_zero_left]
  rw [hz, map_zero]

/-- Linearized guide-field rate `L_g v = B(v, g)`. -/
noncomputable def guideLinearRate (grid : Grid Site) (k : Site → ℝ) (guide : Triple) :
    Density Site →ₗ[ℝ] Density Site where
  toFun v := bilinearRate grid k v (constant guide)
  map_add' u v := by
    simp only [bilinearRate, bilinearElectric_add_left, map_add, neg_add]
  map_smul' c v := by
    simp only [bilinearRate, bilinearElectric_smul_left, map_smul, smul_neg, RingHom.id_apply]

/-- Splitting the constant guide gives `R_k(z + g) = L_g z + R_k(z)` because `J g = 0`. -/
theorem rate_add_constant (grid : Grid Site) (k : Site → ℝ) (guide : Triple) (z : Density Site) :
    rate grid k (z + constant guide) = guideLinearRate grid k guide z + rate grid k z := by
  change bilinearRate grid k (z + constant guide) (z + constant guide) =
    bilinearRate grid k z (constant guide) + bilinearRate grid k z z
  unfold bilinearRate
  rw [bilinearElectric_add_left, bilinearElectric_constant_left, add_zero,
    bilinearElectric_add_right, map_add, neg_add, add_comm]

/-- Linear guide preconditioner `C_h = I - (h / 2) L_g`. -/
noncomputable def guidePreconditioner (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (h : ℝ) : Density Site →ₗ[ℝ] Density Site :=
  LinearMap.id - (h / 2) • guideLinearRate grid k guide

variable [Fintype Site]

private theorem metricPair_neg_right' (grid : Grid Site) (a b : Density Site) :
    metricPair grid a (-b) = -metricPair grid a b := by
  rw [← neg_one_smul ℝ b, metricPair_smul_right, neg_one_mul]

/-- The native bilinear rate is skew-adjoint in its first two slots for arbitrary
variable signed `k`. -/
theorem bilinearRate_skew (grid : Grid Site) (k : Site → ℝ) (a b c : Density Site) :
    metricPair grid a (bilinearRate grid k b c) =
      -metricPair grid b (bilinearRate grid k a c) := by
  simp only [bilinearRate, bilinearElectric, metricPair_neg_right', curl_adjoint, scatter_adjoint,
    neg_neg]
  unfold metricPair pair
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  unfold dot hallCross
  ring

theorem guideLinearRate_skew (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (u v : Density Site) :
    metricPair grid u (guideLinearRate grid k guide v) =
      -metricPair grid (guideLinearRate grid k guide u) v := by
  rw [metricPair_comm grid (guideLinearRate grid k guide u) v]
  exact bilinearRate_skew grid k u v (constant guide)

theorem guideLinearRate_work (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (v : Density Site) :
    metricPair grid v (guideLinearRate grid k guide v) = 0 := by
  have h := guideLinearRate_skew grid k guide v v
  rw [metricPair_comm grid (guideLinearRate grid k guide v) v] at h
  linarith

/-- Pythagorean identity for the linear guide preconditioner `I - (h / 2) L_g`. -/
theorem guidePreconditioner_size_sq (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (h : ℝ) (v : Density Site) :
    nativeSize grid (guidePreconditioner grid k guide h v) ^ 2 =
      nativeSize grid v ^ 2 + (h / 2) ^ 2 * nativeSize grid (guideLinearRate grid k guide v) ^ 2 := by
  rw [nativeSize_sq]
  change metricPair grid (v - (h / 2) • guideLinearRate grid k guide v)
      (v - (h / 2) • guideLinearRate grid k guide v) = _
  rw [metricPair_sub_left, metricPair_sub_right, metricPair_sub_right,
    metricPair_smul_left, metricPair_smul_right, metricPair_smul_left, metricPair_smul_right,
    metricPair_comm grid (guideLinearRate grid k guide v) v,
    guideLinearRate_work grid k guide v, ← nativeSize_sq, ← nativeSize_sq]
  ring

/-- `‖(I - (h / 2) L_g) v‖ ≥ ‖v‖` for every real step size `h` and arbitrary guide `g`. -/
theorem nativeSize_le_guidePreconditioner (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (h : ℝ) (v : Density Site) :
    nativeSize grid v ≤ nativeSize grid (guidePreconditioner grid k guide h v) := by
  apply (sq_le_sq₀ (nativeSize_nonneg grid _) (nativeSize_nonneg grid _)).mp
  rw [guidePreconditioner_size_sq]
  nlinarith [sq_nonneg (h / 2), sq_nonneg (nativeSize grid (guideLinearRate grid k guide v))]

/-- The linear guide preconditioner is injective for every real `h`. -/
theorem guidePreconditioner_injective (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (h : ℝ) : Function.Injective (guidePreconditioner grid k guide h) := by
  intro u v huv
  have hsub : guidePreconditioner grid k guide h (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have hle := nativeSize_le_guidePreconditioner grid k guide h (u - v)
  rw [hsub, nativeSize_zero] at hle
  exact sub_eq_zero.mp ((nativeSize_eq_zero_iff grid _).mp
    (le_antisymm hle (nativeSize_nonneg grid _)))

/-- An inexact solve of `(I - (h / 2) L_g) y = b` has physical error bounded by its residual. -/
theorem guidePreconditioner_solve_error_le (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (h : ℝ) {y yStar b : Density Site}
    (hexact : guidePreconditioner grid k guide h yStar = b) :
    nativeSize grid (y - yStar) ≤
      nativeSize grid (b - guidePreconditioner grid k guide h y) := by
  have hdiff : b - guidePreconditioner grid k guide h y =
      -(guidePreconditioner grid k guide h (y - yStar)) := by
    rw [← hexact, map_sub]
    abel
  rw [hdiff, ← neg_one_smul ℝ, nativeSize_smul, abs_neg, abs_one, one_mul]
  exact nativeSize_le_guidePreconditioner grid k guide h (y - yStar)

/-- Centered directional work identity: exact for arbitrarily large displacements `d`. -/
theorem midpointResidual_directional_work (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (h : ℝ) (x₀ c d : Density Site) :
    metricPair grid d
        (midpointResidual grid k guide h x₀ (c + d) - midpointResidual grid k guide h x₀ c) =
      nativeSize grid d ^ 2 + (h / 2) * metricPair grid c (rate grid k d) := by
  have hres : midpointResidual grid k guide h x₀ (c + d) - midpointResidual grid k guide h x₀ c =
      d - (h / 2) • (rate grid k (c + d + constant guide) - rate grid k (c + constant guide)) := by
    simp only [midpointResidual, smul_sub]
    abel
  have hdiff := difference_work grid k guide (c + d) c
  rw [add_sub_cancel_left] at hdiff
  rw [hres, metricPair_sub_right, metricPair_smul_right, hdiff, nativeSize_sq]
  ring

/-- Coercivity of the symmetric Jacobian quadratic form at center `c` on the exact sector `V`. -/
def DirectionalCoercive (grid : Grid Site) (k : Site → ℝ) (h : ℝ)
    (c : Density Site) (α : ℝ) : Prop :=
  ∀ d ∈ LinearMap.range (curl grid),
    α * nativeSize grid d ^ 2 ≤ nativeSize grid d ^ 2 + (h / 2) * metricPair grid c (rate grid k d)

/-- Global localization: a positive symmetric Jacobian lower bound `α` at a single center `c`
confines every exact midpoint root `m` anywhere in `V` to the ball of radius `η₀ / α`. -/
theorem midpoint_root_localized_of_coercive (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    {h α η₀ : ℝ} {x₀ c m : Density Site}
    (hα : 0 < α) (h₀ : x₀ ∈ LinearMap.range (curl grid))
    (hc : c ∈ LinearMap.range (curl grid))
    (hcoerc : DirectionalCoercive grid k h c α)
    (hres : nativeSize grid (midpointResidual grid k guide h x₀ c) ≤ η₀)
    (hm : midpointResidual grid k guide h x₀ m = 0) :
    nativeSize grid (m - c) ≤ η₀ / α := by
  let d := m - c
  have hd : d ∈ LinearMap.range (curl grid) :=
    (LinearMap.range (curl grid)).sub_mem (midpoint_root_in_range grid k guide h h₀ hm) hc
  have hwork := midpointResidual_directional_work grid k guide h x₀ c d
  have hcd : c + d = m := by dsimp [d]; abel
  rw [hcd, hm, zero_sub, metricPair_neg_right'] at hwork
  have hlb := hcoerc d hd
  have hcs : -metricPair grid d (midpointResidual grid k guide h x₀ c) ≤
      nativeSize grid d * nativeSize grid (midpointResidual grid k guide h x₀ c) := by
    calc
      -metricPair grid d (midpointResidual grid k guide h x₀ c) ≤
          |metricPair grid d (midpointResidual grid k guide h x₀ c)| := neg_le_abs _
      _ ≤ nativeSize grid d * nativeSize grid (midpointResidual grid k guide h x₀ c) :=
          abs_metricPair_le grid _ _
  have hmul : α * nativeSize grid d ≤ η₀ := by
    rcases (nativeSize_nonneg grid d).eq_or_lt with hz | hpos
    · rw [← hz, mul_zero]
      exact (nativeSize_nonneg grid _).trans hres
    · apply le_of_mul_le_mul_left _ hpos
      have hres' : nativeSize grid d * nativeSize grid (midpointResidual grid k guide h x₀ c) ≤
          nativeSize grid d * η₀ :=
        mul_le_mul_of_nonneg_left hres hpos.le
      nlinarith only [hwork, hlb, hcs, hres']
  rw [le_div_iff₀ hα, mul_comm]
  exact hmul

/-- Shifting the center from `c` to `m` shifts directional coercivity by at most `h M ‖m - c‖ / 2`. -/
theorem directionalCoercive_shift (grid : Grid Site) (k : Site → ℝ)
    {h α M r : ℝ} {c m : Density Site}
    (hh : 0 ≤ h) (hM : 0 ≤ M) (hbound : UnitRateBound grid k M)
    (hcoerc : DirectionalCoercive grid k h c α)
    (hdist : nativeSize grid (m - c) ≤ r) :
    DirectionalCoercive grid k h m (α - h * M * r / 2) := by
  intro d hd
  have hsplit : metricPair grid m (rate grid k d) =
      metricPair grid c (rate grid k d) + metricPair grid (m - c) (rate grid k d) := by
    rw [← metricPair_add_left, add_sub_cancel]
  have hshift : |metricPair grid (m - c) (rate grid k d)| ≤ r * M * nativeSize grid d ^ 2 := by
    calc
      |metricPair grid (m - c) (rate grid k d)|
          ≤ nativeSize grid (m - c) * nativeSize grid (rate grid k d) := abs_metricPair_le grid _ _
      _ ≤ nativeSize grid (m - c) * (M * nativeSize grid d ^ 2) :=
          mul_le_mul_of_nonneg_left (rate_bound_of_unit grid k hbound hd) (nativeSize_nonneg grid _)
      _ ≤ r * (M * nativeSize grid d ^ 2) :=
          mul_le_mul_of_nonneg_right hdist (mul_nonneg hM (sq_nonneg _))
      _ = r * M * nativeSize grid d ^ 2 := by ring
  have hlow := mul_le_mul_of_nonneg_left (abs_le.mp hshift).1 (show 0 ≤ h / 2 by positivity)
  have hlb := hcoerc d hd
  rw [hsplit]
  nlinarith only [hlb, hlow]

/-- Global conditioning at any candidate `x ∈ V` relative to a root `m` where the symmetric
Jacobian has positive lower bound `κ`. -/
theorem midpoint_error_of_root_coercive (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    {h κ : ℝ} {x₀ x m : Density Site}
    (hκ : 0 < κ) (h₀ : x₀ ∈ LinearMap.range (curl grid))
    (hx : x ∈ LinearMap.range (curl grid))
    (hm : midpointResidual grid k guide h x₀ m = 0)
    (hcoerc : DirectionalCoercive grid k h m κ) :
    nativeSize grid (x - m) ≤ κ⁻¹ * nativeSize grid (midpointResidual grid k guide h x₀ x) := by
  let d := x - m
  have hd : d ∈ LinearMap.range (curl grid) :=
    (LinearMap.range (curl grid)).sub_mem hx (midpoint_root_in_range grid k guide h h₀ hm)
  have hwork := midpointResidual_directional_work grid k guide h x₀ m d
  have hmd : m + d = x := by dsimp [d]; abel
  rw [hmd, hm, sub_zero] at hwork
  have hlb := hcoerc d hd
  have hcs := (le_abs_self _).trans (abs_metricPair_le grid d (midpointResidual grid k guide h x₀ x))
  have hmul : κ * nativeSize grid d ≤ nativeSize grid (midpointResidual grid k guide h x₀ x) := by
    rcases (nativeSize_nonneg grid d).eq_or_lt with hz | hpos
    · rw [← hz, mul_zero]; exact nativeSize_nonneg grid _
    · apply le_of_mul_le_mul_left _ hpos
      nlinarith only [hwork, hlb, hcs]
  rw [← div_eq_inv_mul, le_div_iff₀ hκ, mul_comm]
  exact hmul

/-- Global conditioning and uniqueness from a single centered directional coercivity certificate
with `κ = α - h M η₀ / (2 α) > 0`. -/
theorem midpoint_global_error_of_coercive (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    {h α η₀ M : ℝ} {x₀ c x m : Density Site}
    (hh : 0 ≤ h) (hα : 0 < α) (hM : 0 ≤ M)
    (h₀ : x₀ ∈ LinearMap.range (curl grid))
    (hc : c ∈ LinearMap.range (curl grid))
    (hx : x ∈ LinearMap.range (curl grid))
    (hbound : UnitRateBound grid k M)
    (hcoerc : DirectionalCoercive grid k h c α)
    (hres : nativeSize grid (midpointResidual grid k guide h x₀ c) ≤ η₀)
    (hmargin : 0 < α - h * M * (η₀ / α) / 2)
    (hm : midpointResidual grid k guide h x₀ m = 0) :
    nativeSize grid (x - m) ≤
      (α - h * M * (η₀ / α) / 2)⁻¹ * nativeSize grid (midpointResidual grid k guide h x₀ x) := by
  have hloc := midpoint_root_localized_of_coercive grid k guide hα h₀ hc hcoerc hres hm
  have hroot := directionalCoercive_shift grid k hh hM hbound hcoerc hloc
  exact midpoint_error_of_root_coercive grid k guide hmargin h₀ hx hm hroot

/-- Global uniqueness of exact midpoint roots under the centered directional certificate. -/
theorem midpoint_global_unique_of_coercive (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    {h α η₀ M : ℝ} {x₀ c m₁ m₂ : Density Site}
    (hh : 0 ≤ h) (hα : 0 < α) (hM : 0 ≤ M)
    (h₀ : x₀ ∈ LinearMap.range (curl grid))
    (hc : c ∈ LinearMap.range (curl grid))
    (hbound : UnitRateBound grid k M)
    (hcoerc : DirectionalCoercive grid k h c α)
    (hres : nativeSize grid (midpointResidual grid k guide h x₀ c) ≤ η₀)
    (hmargin : 0 < α - h * M * (η₀ / α) / 2)
    (hm₁ : midpointResidual grid k guide h x₀ m₁ = 0)
    (hm₂ : midpointResidual grid k guide h x₀ m₂ = 0) : m₁ = m₂ := by
  have hle := midpoint_global_error_of_coercive grid k guide hh hα hM h₀ hc
    (midpoint_root_in_range grid k guide h h₀ hm₁) hbound hcoerc hres hmargin hm₂
  rw [hm₁, nativeSize_zero, mul_zero] at hle
  exact sub_eq_zero.mp ((nativeSize_eq_zero_iff grid _).mp
    (le_antisymm hle (nativeSize_nonneg grid _)))

/-- Endpoint error bound from the full Faraday defect under the centered directional certificate. -/
theorem endpoint_global_error_of_coercive (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    {h α η₀ M : ℝ} {x₀ c x y : Density Site}
    (hh : 0 ≤ h) (hα : 0 < α) (hM : 0 ≤ M)
    (h₀ : x₀ ∈ LinearMap.range (curl grid))
    (hc : c ∈ LinearMap.range (curl grid))
    (hx : x ∈ LinearMap.range (curl grid))
    (hbound : UnitRateBound grid k M)
    (hcoerc : DirectionalCoercive grid k h c α)
    (hres : nativeSize grid (midpointResidual grid k guide h x₀ c) ≤ η₀)
    (hmargin : 0 < α - h * M * (η₀ / α) / 2)
    (hy : faradayResidual grid k h (x₀ + constant guide) (y + constant guide) = 0) :
    nativeSize grid ((x + constant guide) - (y + constant guide)) ≤
      (α - h * M * (η₀ / α) / 2)⁻¹ *
        nativeSize grid (faradayResidual grid k h (x₀ + constant guide) (x + constant guide)) := by
  have hr := congrArg (fun v : Density Site ↦ (1 / 2 : ℝ) • v) hy
  norm_num [faradayResidual_eq_two_smul, smul_smul] at hr
  have hxmid : midpoint x₀ x ∈ LinearMap.range (curl grid) :=
    (LinearMap.range (curl grid)).smul_mem _ ((LinearMap.range (curl grid)).add_mem h₀ hx)
  have hle := midpoint_global_error_of_coercive grid k guide hh hα hM h₀ hc hxmid
    hbound hcoerc hres hmargin hr
  have herr : (x + constant guide) - (y + constant guide) =
      (2 : ℝ) • (midpoint x₀ x - midpoint x₀ y) := by
    unfold NativeHallGuide.midpoint
    module
  rw [herr, faradayResidual_eq_two_smul, nativeSize_smul, nativeSize_smul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [hle]

omit [Fintype Site] in
private theorem scatter_constant (grid : Grid Site) (guide : Triple) :
    scatter grid (constant guide) = constant guide := by
  funext q
  simp [scatter, constant, Module.End.mul_apply, HallAdjoint.Periodic.Field.ofComponents,
    HallAdjoint.Periodic.Field.x, HallAdjoint.Periodic.Field.y, HallAdjoint.Periodic.Field.z]

omit [Fintype Site] in
private theorem pairing_constant (grid : Grid Site) (guide : Triple) :
    pairing grid (constant guide) = constant guide := by
  rw [pairing, LinearMap.comp_apply, gatherFaces_constant, scatter_constant]

/-- Direct electric guide work: for a constant guide, `(G J z) × g` is pointwise orthogonal to `g`,
so the linear guide term vanishes identically and `⟨E_k(z + g), g⟩ = ⟨E_k(z), g⟩`. -/
theorem guideWork_add_constant (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (z : Density Site) :
    wedge grid (electricField grid k (z + constant guide)) (constant guide) =
      wedge grid (electricField grid k z) (constant guide) := by
  have he : electricField grid k (z + constant guide) =
      bilinearElectric grid k z (constant guide) + electricField grid k z := by
    change bilinearElectric grid k (z + constant guide) (z + constant guide) = _
    rw [bilinearElectric_add_left, bilinearElectric_constant_left, add_zero,
      bilinearElectric_add_right, add_comm]
    rfl
  rw [he, wedge, map_add, metricPair_add_left]
  have hlin : metricPair grid (gatherEdges grid (bilinearElectric grid k z (constant guide)))
      (gatherFaces grid (constant guide)) = 0 := by
    change wedge grid (bilinearElectric grid k z (constant guide)) (constant guide) = 0
    rw [wedge_guide, bilinearElectric, componentSums_scatter, pairing_constant, gatherEdges_constant]
    unfold componentSums dot constant hallCross HallAdjoint.Periodic.Field.x
      HallAdjoint.Periodic.Field.y HallAdjoint.Periodic.Field.z
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    have hsum : (∑ q : Site,
        (k q * ((gatherEdges grid (current grid z) q).2.1 * guide.2.2 -
            (gatherEdges grid (current grid z) q).2.2 * guide.2.1) * guide.1 +
          k q * ((gatherEdges grid (current grid z) q).2.2 * guide.1 -
            (gatherEdges grid (current grid z) q).1 * guide.2.2) * guide.2.1 +
          k q * ((gatherEdges grid (current grid z) q).1 * guide.2.1 -
            (gatherEdges grid (current grid z) q).2.1 * guide.1) * guide.2.2)) = 0 := by
      apply Finset.sum_eq_zero
      intro q _
      ring
    rw [hsum, mul_zero]
  rw [hlin, zero_add]
  rfl

/-- Exact quadratic expansion of the direct electric guide work around any midpoint center `c`. -/
theorem guideWork_expand (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (c d : Density Site) :
    wedge grid (electricField grid k (c + d + constant guide)) (constant guide) =
      wedge grid (electricField grid k (c + constant guide)) (constant guide) +
      (wedge grid (bilinearElectric grid k c d) (constant guide) +
        wedge grid (bilinearElectric grid k d c) (constant guide)) +
      wedge grid (electricField grid k d) (constant guide) := by
  rw [guideWork_add_constant, guideWork_add_constant]
  have he : electricField grid k (c + d) =
      electricField grid k c +
        (bilinearElectric grid k c d + bilinearElectric grid k d c) +
        electricField grid k d := by
    change bilinearElectric grid k (c + d) (c + d) = _
    rw [bilinearElectric_add_left, bilinearElectric_add_right, bilinearElectric_add_right]
    change electricField grid k c + bilinearElectric grid k c d +
      (bilinearElectric grid k d c + electricField grid k d) = _
    abel
  rw [he, wedge, map_add, map_add, map_add, metricPair_add_left, metricPair_add_left,
    metricPair_add_left]
  rfl

/-- Outward perturbation bound for the signed helicity increment `2 h ⟨E_k(m + g), g⟩`
from a midpoint enclosure `‖m - c‖ ≤ ε`, a linear slope cap `S_c`, and a quadratic cap `Q_g`. -/
theorem direct_helicity_increment_error_le (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    {h S_c Q_g ε : ℝ} {c m : Density Site}
    (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (hdist : nativeSize grid (m - c) ≤ ε)
    (hlin : |wedge grid (bilinearElectric grid k c (m - c)) (constant guide) +
        wedge grid (bilinearElectric grid k (m - c) c) (constant guide)| ≤
      S_c * nativeSize grid (m - c))
    (hquad : |wedge grid (electricField grid k (m - c)) (constant guide)| ≤
      Q_g * nativeSize grid (m - c) ^ 2)
    (hS : 0 ≤ S_c) (hQ : 0 ≤ Q_g) :
    |2 * h * wedge grid (electricField grid k (m + constant guide)) (constant guide) -
      2 * h * wedge grid (electricField grid k (c + constant guide)) (constant guide)| ≤
      2 * h * (S_c * ε + Q_g * ε ^ 2) := by
  have hm : m = c + (m - c) := by abel
  have hexp := guideWork_expand grid k guide c (m - c)
  rw [← hm] at hexp
  have hdiff :
      2 * h * wedge grid (electricField grid k (m + constant guide)) (constant guide) -
        2 * h * wedge grid (electricField grid k (c + constant guide)) (constant guide) =
      2 * h * ((wedge grid (bilinearElectric grid k c (m - c)) (constant guide) +
          wedge grid (bilinearElectric grid k (m - c) c) (constant guide)) +
        wedge grid (electricField grid k (m - c)) (constant guide)) := by
    rw [hexp]; ring
  rw [hdiff, abs_mul, abs_of_nonneg (show 0 ≤ 2 * h by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsq : nativeSize grid (m - c) ^ 2 ≤ ε ^ 2 :=
    (sq_le_sq₀ (nativeSize_nonneg grid _) hε).mpr hdist
  calc
    |(wedge grid (bilinearElectric grid k c (m - c)) (constant guide) +
        wedge grid (bilinearElectric grid k (m - c) c) (constant guide)) +
        wedge grid (electricField grid k (m - c)) (constant guide)|
      ≤ |wedge grid (bilinearElectric grid k c (m - c)) (constant guide) +
          wedge grid (bilinearElectric grid k (m - c) c) (constant guide)| +
        |wedge grid (electricField grid k (m - c)) (constant guide)| := abs_add_le _ _
    _ ≤ S_c * nativeSize grid (m - c) + Q_g * nativeSize grid (m - c) ^ 2 := add_le_add hlin hquad
    _ ≤ S_c * ε + Q_g * ε ^ 2 := add_le_add
        (mul_le_mul_of_nonneg_left hdist hS) (mul_le_mul_of_nonneg_left hsq hQ)

/-- info: 'Mhd.HallMidpoint.guidePreconditioner_size_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guidePreconditioner_size_sq

/-- info: 'Mhd.HallMidpoint.midpoint_root_localized_of_coercive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midpoint_root_localized_of_coercive

/-- info: 'Mhd.HallMidpoint.midpoint_global_error_of_coercive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midpoint_global_error_of_coercive

/-- info: 'Mhd.HallMidpoint.midpoint_global_unique_of_coercive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midpoint_global_unique_of_coercive

/-- info: 'Mhd.HallMidpoint.guideWork_add_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guideWork_add_constant

/-- info: 'Mhd.HallMidpoint.direct_helicity_increment_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms direct_helicity_increment_error_le

end Mhd.HallMidpoint
