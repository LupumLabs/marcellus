import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Observers
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.FiniteRows
import Navier.GraphHeightFootprintSource.Meaning
import Navier.GraphHeightFootprintSource.Bound

/-! The native origin and square weights, including the extracted sinc
descriptor and the reciprocal π endpoints. -/

namespace Navier.FreeSurfaceResponseCurl.ReciprocalGraph

open Aeneas Aeneas.Std
open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open NavierHeightFootprintSource
open scoped RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

inductive HeightObserver
  | origin
  | square

variable {ι : Type} [Fintype ι]

def HeightObserver.measure (obs : HeightObserver) (p : Parameters) (band : Band ι) (a : Heights ι) : ℝ :=
  match obs with
  | .origin => surface p band a 0
  | .square => (GraphHeightUpdate.quarterFootprintMetres p).mean (surface p band a)

def HeightObserver.weights (obs : HeightObserver) (band : Band ι) (i : PhaseIndex ι) : ℝ :=
  match obs with
  | .origin => if i.2 = 0 then Real.sqrt 2 else 0
  | .square => quarterWeights band i

theorem HeightObserver.observe (obs : HeightObserver) (p : Parameters) (band : Band ι) (a : Heights ι) :
    inner ℝ (observerDual p band (obs.weights band)) (heightCoordinates p band a) =
      obs.measure p band a := by
  cases obs
  · have eq : HeightObserver.origin.weights band = pointWeights p band 0 := by
      funext i
      simp only [HeightObserver.weights, pointWeights, phaseField, smul_zero, GraphHeightUpdate.height_origin,
        phase]
      split_ifs <;> simp_all
    rw [eq, pointObserver_denotes]
    rfl
  · exact quarterObserver_denotes p band a

private def piReciprocal : Bounds := ⟨(reciprocalPiLower : ℝ), (reciprocalPiUpper : ℝ)⟩

private def axisBounds (rootTwo : Bounds) (index : Std.I32) : Bounds :=
  let axis := axisData index
  let divisor : ℝ := axis.2.2.2.val
  let numerator := (Bounds.scale ((axis.2.2.1.val : ℝ) / divisor) rootTwo).shift
    ((axis.2.1.val : ℝ) / divisor)
  if axis.1.val = 0 then numerator else numerator.product piReciprocal

private theorem axis_bounds_enclose (rootTwo : Bounds) (root : rootTwo.Contains (Real.sqrt 2))
    (index : Std.I32) :
    (axisBounds rootTwo index).Contains (Real.sinc ((index.val : ℝ) * Real.pi / 4)) := by
  let d := axisData index
  have props := axisData_properties index
  let a : ℝ := d.2.1.val
  let b : ℝ := d.2.2.1.val
  let n : ℝ := d.2.2.2.val
  have numerator := Bounds.shift_contains (Bounds.scale_contains root (b / n)) (a / n)
  have pi : piReciprocal.Contains Real.pi⁻¹ := reciprocalPi_bracket.2
  rw [← props.2.2.2]
  have e : d.1.val = 0 ∨ d.1.val = 1 := by
    have le := props.2.2.1
    change d.1.val ≤ 1 at le
    omega
  rcases e with zero | one
  · have value : d.multiplier = Real.sqrt 2 * (b / n) + a / n := by
      change (a + b * Real.sqrt 2) / (n * Real.pi ^ d.1.val) = _
      rw [zero]
      ring
    simp only [axisBounds, show (axisData index).1.val = 0 from zero, if_true,
      show (axisData index).multiplier = _ from value]
    exact numerator
  · have value : d.multiplier = (Real.sqrt 2 * (b / n) + a / n) * Real.pi⁻¹ := by
      change (a + b * Real.sqrt 2) / (n * Real.pi ^ d.1.val) = _
      rw [one]
      ring
    simp only [axisBounds, show (axisData index).1.val = 1 from one, one_ne_zero, if_false,
      show (axisData index).multiplier = _ from value]
    exact Bounds.product_contains numerator pi

abbrev WaveWords (ι : Type) := ι → Fin 2 → Std.I32

def HeightObserver.weightBounds (obs : HeightObserver) (rootTwo : Bounds) (waves : WaveWords ι)
    (i : PhaseIndex ι) : Bounds :=
  if i.2 = 0 then
    match obs with
    | .origin => rootTwo
    | .square => (rootTwo.product (axisBounds rootTwo (waves i.1 0))).product
        (axisBounds rootTwo (waves i.1 1))
  else Bounds.exact 0

omit [Fintype ι] in
theorem HeightObserver.weights_enclosed (obs : HeightObserver) (band : Band ι) (rootTwo : Bounds)
    (root : rootTwo.Contains (Real.sqrt 2)) (waves : WaveWords ι)
    (waveMatch : ∀ i j, (waves i j).val = (band.frequency i).wavevector j) (i : PhaseIndex ι) :
    (obs.weightBounds rootTwo waves i).Contains (obs.weights band i) := by
  cases obs <;> by_cases isCos : i.2 = 0 <;>
    simp [HeightObserver.weightBounds, HeightObserver.weights, quarterWeights, isCos, Bounds.contains_exact, root]
  have weightX := axis_bounds_enclose rootTwo root (waves i.1 0)
  have weightY := axis_bounds_enclose rootTwo root (waves i.1 1)
  rw [waveMatch] at weightX weightY
  have bounds := Bounds.product_contains (Bounds.product_contains root weightX) weightY
  simpa only [GraphHeightUpdate.quarterMultiplier, mul_assoc] using bounds

def phaseStiffness (p : Parameters) (band : Band ι) (i : PhaseIndex ι) : ℝ :=
  stiffness p (band.frequency i.1)

omit [Fintype ι] in
theorem phaseStiffness_pos (p : Parameters) (band : Band ι) (i : PhaseIndex ι) :
    0 < phaseStiffness p band i := p.restoring_pos _

def heightPhases (x : HeightEnergy ι) : Heights ι := fun m ph => x (m, ph)

theorem heightCoordinates_phase (x : HeightEnergy ι) {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (s : Metric V (HeightEnergy ι)) (p : Parameters) (band : Band ι)
    (heightScale : ∀ z i, s.height z i = Real.sqrt (phaseStiffness p band i) * z i) :
    s.height x = heightCoordinates p band (heightPhases x) := by
  apply PiLp.ext
  intro i
  rw [heightScale]
  rfl

def observerCenter (weights : PhaseIndex ι → Bounds) (height : HeightEnergy ι) : Bounds :=
  Bounds.sum Finset.univ (fun i => Bounds.scale (height i) (weights i))

theorem observer_center_encloses (p : Parameters) (band : Band ι) (weights : PhaseIndex ι → ℝ)
    (bounds : PhaseIndex ι → Bounds) (contains : ∀ i, (bounds i).Contains (weights i))
    (height : HeightEnergy ι) :
    (observerCenter bounds height).Contains
      (inner ℝ (observerDual p band weights) (heightCoordinates p band (heightPhases height))) := by
  rw [(observer_normalization p band _ _).1]
  exact Bounds.sum_contains fun i _ => Bounds.scale_contains (contains i) (height i)

private def ceilBinaryGrid (x : ℝ) : ℝ := (⌈x * (2 : ℝ) ^ 128⌉ : ℝ) / (2 : ℝ) ^ 128

private theorem le_ceilBinaryGrid (x : ℝ) : x ≤ ceilBinaryGrid x :=
  (le_div_iff₀ (by positivity)).2 (Int.le_ceil _)

def observerDualUpper (p : Parameters) (band : Band ι) (weights : PhaseIndex ι → Bounds) : ℝ :=
  ∑ i, ceilBinaryGrid ((weights i).squareUpper / phaseStiffness p band i)

theorem observer_dual_enclosed (p : Parameters) (band : Band ι) (weights : PhaseIndex ι → ℝ)
    (bounds : PhaseIndex ι → Bounds) (contains : ∀ i, (bounds i).Contains (weights i)) :
    ‖observerDual p band weights‖ ^ 2 ≤ observerDualUpper p band bounds := by
  rw [(observer_normalization p band weights 0).2]
  exact Finset.sum_le_sum fun i _ =>
    (div_le_div_of_nonneg_right (Bounds.square_le_upper (contains i)) (phaseStiffness_pos p band i).le).trans
      (le_ceilBinaryGrid _)

end
end Navier.FreeSurfaceResponseCurl.ReciprocalGraph
