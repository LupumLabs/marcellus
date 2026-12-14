import Navier.Spatial.Translation
import Navier.Transport.Kernel

/-! A fixed physical probe class is closed under exact cyclic transport. -/

namespace Navier.Spatial

open MeasureTheory
open scoped NNReal

structure Probe (domain : Domain) (constant : ℝ≥0) where
  val : Position domain → ℝ
  bounded : ∀ point, |val point| ≤ 1
  lipschitz : LipschitzWith constant val

noncomputable section

variable {domain : Domain}

def Grid.transportProbe (grid : Grid domain) (exposure : Transport.Exposure)
    (probe : Position domain → ℝ) (point : Position domain) : ℝ :=
  ∑ k, exposure.kernel grid.cells k * probe (point + (grid.center k : Position domain))

theorem Grid.transportProbe_continuous (grid : Grid domain) (exposure : Transport.Exposure)
    (probe : Position domain → ℝ) (continuous : Continuous probe) :
    Continuous (grid.transportProbe exposure probe) := by
  apply continuous_finsetSum
  intro k _
  exact continuous_const.mul (continuous.comp (continuous_id.add continuous_const))

theorem Grid.transportProbe_bound (grid : Grid domain) (exposure : Transport.Exposure)
    (probe : Position domain → ℝ) (bound : ℝ) (bounded : ∀ point, |probe point| ≤ bound)
    (point : Position domain) : |grid.transportProbe exposure probe point| ≤ bound := by
  calc
    _ ≤ ∑ k, |exposure.kernel grid.cells k * probe (point + (grid.center k : Position domain))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, exposure.kernel grid.cells k * |probe (point + (grid.center k : Position domain))| := by
      simp only [abs_mul, abs_of_nonneg (exposure.kernel_nonnegative _)]
    _ ≤ ∑ k, exposure.kernel grid.cells k * bound :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (bounded _) (exposure.kernel_nonnegative k))
    _ = bound := by rw [← Finset.sum_mul, exposure.kernel_mass, one_mul]

theorem Grid.transportProbe_lipschitz (grid : Grid domain) (exposure : Transport.Exposure)
    (probe : Position domain → ℝ) (constant : ℝ≥0) (lipschitz : LipschitzWith constant probe) :
    LipschitzWith constant (grid.transportProbe exposure probe) := by
  apply LipschitzWith.of_dist_le_mul
  intro left right
  rw [Real.dist_eq]
  have identity : grid.transportProbe exposure probe left - grid.transportProbe exposure probe right =
      ∑ k, exposure.kernel grid.cells k *
        (probe (left + (grid.center k : Position domain)) -
          probe (right + (grid.center k : Position domain))) := by
    simp only [transportProbe, mul_sub, Finset.sum_sub_distrib]
  rw [identity]
  calc
    _ ≤ ∑ k, |exposure.kernel grid.cells k *
        (probe (left + (grid.center k : Position domain)) -
          probe (right + (grid.center k : Position domain)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, exposure.kernel grid.cells k * ((constant : ℝ) * dist left right) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, abs_of_nonneg (exposure.kernel_nonnegative k)]
      apply mul_le_mul_of_nonneg_left _ (exposure.kernel_nonnegative k)
      simpa only [Real.dist_eq, dist_add_right] using
        lipschitz.dist_le_mul (left + (grid.center k : Position domain))
          (right + (grid.center k : Position domain))
    _ = (constant : ℝ) * dist left right := by
      rw [← Finset.sum_mul, exposure.kernel_mass, one_mul]

theorem Grid.average_transportProbe (grid : Grid domain) (exposure : Transport.Exposure)
    (probe : Position domain → ℝ) (continuous : Continuous probe) (cell : Fin grid.cells) :
    grid.average (grid.transportProbe exposure probe) cell =
      ∑ k, exposure.kernel grid.cells k * grid.average probe (cell + k) := by
  have integrable (k : Fin grid.cells) :
      Integrable (fun point => exposure.kernel grid.cells k *
        probe (point + (grid.center k : Position domain))) :=
    (continuous_const.mul (continuous.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ point in grid.cell cell, ∑ k, exposure.kernel grid.cells k *
    probe (point + (grid.center k : Position domain))) / grid.spacing = _
  rw [integral_finsetSum _ (fun k _ => (integrable k).integrableOn)]
  simp only [integral_const_mul, Finset.sum_div, mul_div_assoc]
  apply Finset.sum_congr rfl
  intro k _
  rw [show (∫ point in grid.cell cell, probe (point + (grid.center k : Position domain))) /
      grid.spacing = grid.average probe (cell + k) from grid.average_translate probe continuous cell k]

theorem Grid.transport_readout (grid : Grid domain) (exposure : Transport.Exposure)
    (amounts : Fin grid.cells → ℝ) (probe : Position domain → ℝ) (continuous : Continuous probe) :
    (∫ point, probe point * grid.reconstruct (exposure.flow grid.cells amounts) point) =
      ∫ point, grid.transportProbe exposure probe point * grid.reconstruct amounts point := by
  have integrable : Integrable probe := continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have evolved : Integrable (grid.transportProbe exposure probe) :=
    (grid.transportProbe_continuous exposure probe continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  rw [grid.reconstruct_readout _ _ integrable, grid.reconstruct_readout _ _ evolved,
    exposure.flow_readout]
  simp only [grid.average_transportProbe exposure probe continuous]

def Probe.transport {constant : ℝ≥0} (probe : Probe domain constant) (grid : Grid domain)
    (exposure : Transport.Exposure) : Probe domain constant where
  val := grid.transportProbe exposure probe.val
  bounded := grid.transportProbe_bound exposure probe.val 1 probe.bounded
  lipschitz := grid.transportProbe_lipschitz exposure probe.val constant probe.lipschitz

/-- The slope is `1 / λ` for a chosen positive physical observation length `λ`. -/
def Grid.ObservationBound (grid : Grid domain) (constant : ℝ≥0)
    (left right : Fin grid.cells → ℝ) (radius : ℝ≥0) : Prop :=
  ∀ probe : Probe domain constant,
    |(∫ point, probe.val point * grid.reconstruct left point) -
      (∫ point, probe.val point * grid.reconstruct right point)| ≤ radius

theorem Grid.ObservationBound.refl (grid : Grid domain) (constant : ℝ≥0)
    (amounts : Fin grid.cells → ℝ) : grid.ObservationBound constant amounts amounts 0 := by
  intro probe
  simp

theorem Grid.ObservationBound.symm {grid : Grid domain} {constant radius : ℝ≥0}
    {left right : Fin grid.cells → ℝ} (within : grid.ObservationBound constant left right radius) :
    grid.ObservationBound constant right left radius := by
  intro probe
  rw [abs_sub_comm]
  exact within probe

theorem Grid.ObservationBound.triangle {grid : Grid domain} {constant first second : ℝ≥0}
    {left middle right : Fin grid.cells → ℝ}
    (one : grid.ObservationBound constant left middle first)
    (two : grid.ObservationBound constant middle right second) :
    grid.ObservationBound constant left right (first + second) := by
  intro probe
  exact (abs_sub_le _ _ _).trans (add_le_add (one probe) (two probe))

theorem Grid.ObservationBound.of_amount {grid : Grid domain} {constant radius : ℝ≥0}
    {left right : Fin grid.cells → ℝ} (within : ∑ i, |left i - right i| ≤ radius) :
    grid.ObservationBound constant left right radius := by
  intro probe
  have integrable : Integrable probe.val := probe.lipschitz.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  rw [grid.reconstruct_readout _ _ integrable, grid.reconstruct_readout _ _ integrable,
    ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  calc
    _ ≤ ∑ i, |grid.average probe.val i * (left i - right i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |left i - right i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (grid.average_bound probe.val 1 probe.bounded i)
    _ ≤ radius := within

theorem Grid.ObservationBound.mass {grid : Grid domain} {constant radius : ℝ≥0}
    {left right : Fin grid.cells → ℝ} (within : grid.ObservationBound constant left right radius) :
    |(∑ i, left i) - ∑ i, right i| ≤ radius := by
  let probe : Probe domain constant := {
    val := fun _ => 1
    bounded := by intro point; norm_num
    lipschitz := LipschitzWith.of_dist_le_mul (by
      intro x y
      simp only [dist_self]
      exact mul_nonneg constant.property dist_nonneg) }
  have bound := within probe
  simpa only [probe, one_mul, grid.reconstruct_mass] using bound

theorem Grid.ObservationBound.transport {grid : Grid domain} {constant radius : ℝ≥0}
    {left right : Fin grid.cells → ℝ} (within : grid.ObservationBound constant left right radius)
    (exposure : Transport.Exposure) :
    grid.ObservationBound constant (exposure.flow grid.cells left)
      (exposure.flow grid.cells right) radius := by
  intro probe
  rw [grid.transport_readout exposure left probe.val probe.lipschitz.continuous,
    grid.transport_readout exposure right probe.val probe.lipschitz.continuous]
  exact within (probe.transport grid exposure)

end
end Navier.Spatial

/-- info: 'Navier.Spatial.Probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Probe

/-- info: 'Navier.Spatial.Grid.transportProbe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.transportProbe

/-- info: 'Navier.Spatial.Grid.transportProbe_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.transportProbe_continuous

/-- info: 'Navier.Spatial.Grid.transportProbe_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.transportProbe_bound

/-- info: 'Navier.Spatial.Grid.transportProbe_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.transportProbe_lipschitz

/-- info: 'Navier.Spatial.Grid.average_transportProbe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.average_transportProbe

/-- info: 'Navier.Spatial.Grid.transport_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.transport_readout

/-- info: 'Navier.Spatial.Probe.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Probe.transport

/-- info: 'Navier.Spatial.Grid.ObservationBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.ObservationBound

/-- info: 'Navier.Spatial.Grid.ObservationBound.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.ObservationBound.refl

/-- info: 'Navier.Spatial.Grid.ObservationBound.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.ObservationBound.symm

/-- info: 'Navier.Spatial.Grid.ObservationBound.triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.ObservationBound.triangle

/-- info: 'Navier.Spatial.Grid.ObservationBound.of_amount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.ObservationBound.of_amount

/-- info: 'Navier.Spatial.Grid.ObservationBound.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.ObservationBound.mass

/-- info: 'Navier.Spatial.Grid.ObservationBound.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.ObservationBound.transport
