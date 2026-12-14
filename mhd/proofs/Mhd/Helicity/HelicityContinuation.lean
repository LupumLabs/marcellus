import Mhd.NativeCt.NativeCt
import Mhd.Hall.NativeHallGuide
import Mathlib.Tactic.NormNum

/-!
# A lost axial wave changes the future guide exchange

The unit-cell strip has one transverse cell in each direction. Face restriction
pairs consecutive axial cells. The continuation rates and helicities use the
shared native Hall assembly on the realized fine fields.
-/

namespace Mhd.HelicityContinuation

noncomputable section

open Mhd.HallAdjoint.Periodic (Wraps Field)
open Mhd.NativeCt (Triple)
open Mhd.NativeHallGuide (Density)

private abbrev Layer := Fin 6
private abbrev Strip := Layer → ℤ

private def wrap : Wraps Layer where
  x := Equiv.refl _
  y := Equiv.refl _
  z := finRotate 6
  xy := Commute.refl _
  xz := Commute.one_left _
  yz := Commute.one_left _

private def grid : NativeHallGuide.Grid Layer where
  wraps := wrap
  spacing := (1, 1, 1)
  spacing_pos := by norm_num

private def faceField (x : Strip) : NativeCt.Field Layer := fun i ↦ (x i, 0, 1)

private def potential (y : Strip) : NativeCt.Field Layer := fun i ↦ (0, y i, 0)

private def realize (b : NativeCt.Field Layer) : Density Layer :=
  fun i ↦ ((b i).1, (b i).2.1, (b i).2.2)

private def guide : HallAdjoint.Triple := (0, 0, 1)

private def leftWave : Strip := ![1, -1, 0, 0, 0, 0]
private def rightWave : Strip := ![0, 0, 0, 0, 1, -1]
private def leftPrimitive : Strip := ![0, -1, 0, 0, 0, 0]
private def rightPrimitive : Strip := ![0, 0, 0, 0, 0, -1]

private def coefficient : Layer → ℚ := ![1, 1, 2, 2, 1, 1]

private def restricted (x : Strip) (j : Fin 3) : Triple :=
  let i : Layer := ⟨2 * j.val, by omega⟩
  (x i + x (wrap.z i), 0, 1)

private theorem curl_realize (a : NativeCt.Field Layer) :
    NativeHallGuide.curl grid (realize a) = realize (NativeCt.curl wrap a) := by
  funext i
  simp [NativeHallGuide.curl, grid, wrap, NativeCt.curl, NativeCt.d, NativeCt.Field.ofComponents,
    NativeCt.Field.x, NativeCt.Field.y, NativeCt.Field.z, Field.ofComponents, Field.x, Field.y,
    Field.z, realize]

private theorem totalField_realize (x y : Strip)
    (hc : ∀ i, NativeCt.curl wrap (potential y) i = (x i, 0, 0)) :
    NativeHallGuide.totalField grid guide (realize (potential y)) = realize (faceField x) := by
  funext i
  simp [NativeHallGuide.totalField, curl_realize, NativeHallGuide.constant, realize, hc, guide,
    faceField]

private theorem axial_helicity (y : Strip) :
    NativeHallGuide.helicity grid (realize (potential y)) = 0 := by
  simp [NativeHallGuide.helicity, NativeHallGuide.wedge, NativeHallGuide.metricPair,
    NativeHallGuide.gatherEdges, NativeHallGuide.gatherFaces, NativeHallGuide.curl, grid, wrap,
    Module.End.mul_apply, HallAdjoint.Periodic.pair, HallAdjoint.dot, Field.ofComponents, Field.x,
    Field.y, Field.z, realize, potential]

private theorem gathered_current (x : Strip) (i : Layer) :
    NativeHallGuide.gatherEdges grid (NativeHallGuide.current grid (realize (faceField x))) i =
      (0, ((x (wrap.z i) : ℝ) - x (wrap.z.symm i)) / 2, 0) := by
  simp [NativeHallGuide.gatherEdges, NativeHallGuide.current, grid, wrap, Module.End.mul_apply,
    Field.ofComponents, Field.x, Field.y, Field.z, realize, faceField]

private theorem gathered_flux (x : Strip) (i : Layer) :
    NativeHallGuide.gatherEdges grid (NativeHallGuide.pairing grid (realize (faceField x))) i =
      (((x (wrap.z.symm i) : ℝ) + 2 * x i + x (wrap.z i)) / 4, 0, 1) := by
  simp [NativeHallGuide.gatherEdges, NativeHallGuide.pairing, NativeHallGuide.scatter,
    NativeHallGuide.gatherFaces, grid, wrap, Module.End.mul_apply, Field.ofComponents,
    Field.x, Field.y, Field.z, realize, faceField]
  ring

private def axialGuideSum {R : Type*} [_root_.Field R] (k : Layer → R) (x : Strip) : R :=
  2 * ∑ i : Layer, k i * (-
    (((x (wrap.z i) : R) - x (wrap.z.symm i)) / 2) *
    (((x (wrap.z.symm i) : R) + 2 * x i + x (wrap.z i)) / 4))

/-- The guide contraction on this strip reduces to a sum of the actual Hall
cell products, sampled at the same layers as the coefficient. -/
private theorem axial_guide_rate (k : Layer → ℝ) (x : Strip) :
    2 * NativeHallGuide.wedge grid
      (NativeHallGuide.electricField grid k (realize (faceField x)))
      (NativeHallGuide.constant guide) = axialGuideSum k x := by
  have hv : grid.volume = 1 := by norm_num [NativeHallGuide.Grid.volume, grid]
  rw [NativeHallGuide.wedge_guide, NativeHallGuide.electricField,
    NativeHallGuide.componentSums_scatter]
  simp [axialGuideSum, hv, HallAdjoint.dot, NativeHallGuide.componentSums, Field.z,
    HallAdjoint.hallCross, guide, gathered_current, gathered_flux]

private theorem axialGuideSum_cast (k : Layer → ℚ) (x : Strip) :
    ((axialGuideSum (R := ℚ) k x : ℚ) : ℝ) = axialGuideSum (fun i ↦ (k i : ℝ)) x := by
  unfold axialGuideSum
  push_cast
  rfl

private theorem native_energy (x : Strip) :
    NativeHallGuide.energy grid (realize (faceField x)) =
      (∑ i : Layer, ((x i : ℝ) ^ 2 + 1)) / 2 := by
  simp [NativeHallGuide.energy, NativeHallGuide.metricPair, NativeHallGuide.Grid.volume, grid,
    HallAdjoint.Periodic.pair, HallAdjoint.dot, realize, faceField, sq]

/-- The two x-polarized fields agree on retained flux, native energy, and
native helicity. The shared Hall stencil gives them opposite instantaneous
guide rates at the same coefficient. -/
theorem opposite_future_exchange :
    let k : Layer → ℝ := fun i ↦ (coefficient i : ℝ)
    let bₗ := realize (faceField leftWave)
    let bᵣ := realize (faceField rightWave)
    let eₗ := NativeHallGuide.electricField grid k bₗ
    let eᵣ := NativeHallGuide.electricField grid k bᵣ
    let h := NativeHallGuide.constant (Site := Layer) guide
    (∀ i : Layer, 0 < k i) ∧
    NativeHallGuide.totalField grid guide (realize (potential leftPrimitive)) = bₗ ∧
    NativeHallGuide.totalField grid guide (realize (potential rightPrimitive)) = bᵣ ∧
    NativeHallGuide.divergence grid bₗ = 0 ∧ NativeHallGuide.divergence grid bᵣ = 0 ∧
    (∀ j : Fin 3, restricted leftWave j = (0, 0, 1) ∧ restricted rightWave j = (0, 0, 1)) ∧
    NativeHallGuide.energy grid bₗ = 4 ∧ NativeHallGuide.energy grid bᵣ = 4 ∧
    NativeHallGuide.helicity grid (realize (potential leftPrimitive)) = 0 ∧
    NativeHallGuide.helicity grid (realize (potential rightPrimitive)) = 0 ∧
    NativeHallGuide.wedge grid eₗ bₗ = 0 ∧ NativeHallGuide.wedge grid eᵣ bᵣ = 0 ∧
    2 * NativeHallGuide.wedge grid eₗ h = 1 / 4 ∧
    2 * NativeHallGuide.wedge grid eᵣ h = -1 / 4 ∧
    2 * NativeHallGuide.wedge grid (NativeHallGuide.electricField grid (fun _ ↦ 1) bₗ) h = 0 ∧
    2 * NativeHallGuide.wedge grid (NativeHallGuide.electricField grid (fun _ ↦ 1) bᵣ) h = 0 := by
  intro k bₗ bᵣ eₗ eᵣ h
  have hcₗ : ∀ i, NativeCt.curl wrap (potential leftPrimitive) i = (leftWave i, 0, 0) := by
    decide +kernel
  have hcᵣ : ∀ i, NativeCt.curl wrap (potential rightPrimitive) i = (rightWave i, 0, 0) := by
    decide +kernel
  have hbₗ : NativeHallGuide.totalField grid guide (realize (potential leftPrimitive)) = bₗ :=
    totalField_realize leftWave leftPrimitive hcₗ
  have hbᵣ : NativeHallGuide.totalField grid guide (realize (potential rightPrimitive)) = bᵣ :=
    totalField_realize rightWave rightPrimitive hcᵣ
  have hdₗ : NativeHallGuide.divergence grid bₗ = 0 := by
    rw [← hbₗ, NativeHallGuide.divergence_totalField]
  have hdᵣ : NativeHallGuide.divergence grid bᵣ = 0 := by
    rw [← hbᵣ, NativeHallGuide.divergence_totalField]
  refine ⟨?_, hbₗ, hbᵣ, hdₗ, hdᵣ, ?_, ?_, ?_, axial_helicity leftPrimitive,
    axial_helicity rightPrimitive, (NativeHallGuide.electricField_orthogonal grid k bₗ).2,
    (NativeHallGuide.electricField_orthogonal grid k bᵣ).2, ?_, ?_, ?_, ?_⟩
  · have hk : ∀ i : Layer, 0 < coefficient i := by decide +kernel
    intro i
    change 0 < (coefficient i : ℝ)
    exact_mod_cast hk i
  · decide +kernel
  · change NativeHallGuide.energy grid (realize (faceField leftWave)) = _
    norm_num [native_energy, leftWave, Fin.sum_univ_succ, Fin.sum_univ_zero]
  · change NativeHallGuide.energy grid (realize (faceField rightWave)) = _
    norm_num [native_energy, rightWave, Fin.sum_univ_succ, Fin.sum_univ_zero]
  · have rate : axialGuideSum coefficient leftWave = 1 / 4 := by
      simp only [axialGuideSum, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      decide +kernel
    change 2 * NativeHallGuide.wedge grid
      (NativeHallGuide.electricField grid (fun i ↦ (coefficient i : ℝ)) (realize (faceField leftWave)))
      (NativeHallGuide.constant guide) = _
    rw [axial_guide_rate, ← axialGuideSum_cast coefficient leftWave, rate]
    norm_num
  · have rate : axialGuideSum coefficient rightWave = -1 / 4 := by
      simp only [axialGuideSum, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      decide +kernel
    change 2 * NativeHallGuide.wedge grid
      (NativeHallGuide.electricField grid (fun i ↦ (coefficient i : ℝ)) (realize (faceField rightWave)))
      (NativeHallGuide.constant guide) = _
    rw [axial_guide_rate, ← axialGuideSum_cast coefficient rightWave, rate]
    norm_num
  · change 2 * NativeHallGuide.wedge grid (NativeHallGuide.electricField grid (fun _ ↦ 1) bₗ)
      (NativeHallGuide.constant guide) = 0
    rw [NativeHallGuide.constant_hall_guide_work grid 1 bₗ guide hdₗ, mul_zero]
  · change 2 * NativeHallGuide.wedge grid (NativeHallGuide.electricField grid (fun _ ↦ 1) bᵣ)
      (NativeHallGuide.constant guide) = 0
    rw [NativeHallGuide.constant_hall_guide_work grid 1 bᵣ guide hdᵣ, mul_zero]

/-- info: 'Mhd.HelicityContinuation.opposite_future_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms opposite_future_exchange

end

end Mhd.HelicityContinuation
