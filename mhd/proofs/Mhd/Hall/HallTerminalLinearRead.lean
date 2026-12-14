import Mhd.Hall.NativeHallGuide

/-! A test field can read signed guide work from the native magnetic change
when its gathered current represents the coefficient-weighted guide modulo
constant Hall work. -/

namespace Mhd.NativeHallGuide

open Mhd.HallAdjoint (Triple dot hallCross)
open Mhd.HallAdjoint.Periodic (Field pair)

variable {Site : Type*} [Fintype Site]

private theorem wedge_scatter_constant (m : Grid Site) (v : Density Site) (c : Triple) :
    wedge m (scatter m v) (constant c) = metricPair m (constant c) v := by
  rw [wedge_guide, componentSums_scatter]
  unfold metricPair pair
  congr 1
  simp only [dot, componentSums, constant, Field.x, Field.y, Field.z,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- The exact linear read uses the actual native gathers and coefficient
samples. The condition is pointwise and does not require division by `k`. -/
theorem guideWork_eq_linearRead (m : Grid Site) (k : Site → ℝ) (b test : Density Site)
    (guide constantPart : Triple) (closed : divergence m b = 0)
    (represents : ∀ q, k q • (guide - gatherEdges m (current m test) q) = constantPart) :
    wedge m (electricField m k b) (constant guide) =
      metricPair m test (curl m (electricField m k b)) := by
  have nullWork := constant_hall_guide_work m 1 b constantPart closed
  rw [curl_adjoint]
  simp only [electricField, wedge_scatter_constant, scatter_adjoint] at nullWork ⊢
  unfold metricPair pair at nullWork ⊢
  apply sub_eq_zero.mp
  rw [← mul_sub, ← Finset.sum_sub_distrib, ← nullWork]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  have hx := congrArg Prod.fst (represents q)
  have hy := congrArg (fun v : Triple ↦ v.2.1) (represents q)
  have hz := congrArg (fun v : Triple ↦ v.2.2) (represents q)
  change k q * (guide.1 - (gatherEdges m (current m test) q).1) = constantPart.1 at hx
  change k q * (guide.2.1 - (gatherEdges m (current m test) q).2.1) = constantPart.2.1 at hy
  change k q * (guide.2.2 - (gatherEdges m (current m test) q).2.2) = constantPart.2.2 at hz
  let u := gatherEdges m (current m b) q
  let v := gatherEdges m (pairing m b) q
  change dot guide (hallCross (k q) u v) -
    dot (gatherEdges m (current m test) q) (hallCross (k q) u v) =
    dot constantPart (hallCross 1 u v)
  unfold dot hallCross
  linear_combination (u.2.1 * v.2.2 - u.2.2 * v.2.1) * hx +
    (u.2.2 * v.1 - u.1 * v.2.2) * hy + (u.1 * v.2.1 - u.2.1 * v.1) * hz

private theorem metricPair_smul_read (m : Grid Site) (test b : Density Site) (c : ℝ) :
    metricPair m test (c • b) = c * metricPair m test b := by
  unfold metricPair pair
  rw [mul_left_comm c]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  change (test q).1 * (c * (b q).1) + (test q).2.1 * (c * (b q).2.1) +
    (test q).2.2 * (c * (b q).2.2) = c * dot (test q) (b q)
  unfold dot
  ring

/-- A covered native midpoint step has an exact signed helicity read from its
two magnetic endpoints when the same test represents the guide. -/
theorem midpoint_helicity_eq_linearRead (m : Grid Site) (k : Site → ℝ)
    (guide constantPart : Triple) (test a₀ a₁ : Density Site) (dt : ℝ)
    (represents : ∀ q, k q • (guide - gatherEdges m (current m test) q) = constantPart)
    (faraday :
      let b₀ := totalField m guide a₀
      let b₁ := totalField m guide a₁
      b₁ - b₀ = (-dt) • curl m (electricField m k (midpoint b₀ b₁))) :
    helicity m a₁ - helicity m a₀ =
      -2 * metricPair m test (totalField m guide a₁ - totalField m guide a₀) := by
  let b₀ := totalField m guide a₀
  let b₁ := totalField m guide a₁
  let b := midpoint b₀ b₁
  let e := electricField m k b
  have hb : b = totalField m guide (midpoint a₀ a₁) := by
    simp only [b, b₀, b₁, midpoint, totalField, map_add, map_smul]
    module
  have closed : divergence m b = 0 := by rw [hb, divergence_totalField]
  have exchange := (accepted_hall_midpoint m k guide a₀ a₁ e dt 0
    (0 - dt * wedge m e (constant guide)) rfl faraday rfl).2.1
  rw [exchange, guideWork_eq_linearRead m k b test guide constantPart closed represents,
    faraday, metricPair_smul_read]
  ring

/-- info: 'Mhd.NativeHallGuide.midpoint_helicity_eq_linearRead' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midpoint_helicity_eq_linearRead

end Mhd.NativeHallGuide
