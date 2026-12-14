import Navier.Tunnel.FirstEvent.Theorem
import Mathlib.Tactic.Linarith

/-! A cell's two normal face rates bound its affine velocity component throughout
the cell. A selected trace can use either incident cell at an internal face. -/

namespace Navier.Tunnel.FirstEvent

open Set MeasureTheory

noncomputable section

/-- The cell type ranges over the active voxels whose endpoints were checked.
Each component interpolates its lower and upper faces along its own axis. -/
structure AffineField (Cell : Type*) where
  lower : Cell → Point
  width : ℝ
  width_pos : 0 < width
  normalizedFace : Cell → Axis → Bool → ℝ

namespace AffineField

variable {Cell : Type*} (field : AffineField Cell)

/-- Closed voxels allow the path to select a one-sided trace at a shared face. -/
def Contains (cell : Cell) (q : Point) : Prop :=
  ∀ i, field.lower cell i ≤ q i ∧ q i ≤ field.lower cell i + field.width

def fraction (cell : Cell) (q : Point) (i : Axis) : ℝ :=
  (q i - field.lower cell i) / field.width

def normalizedAt (cell : Cell) (q : Point) (i : Axis) : ℝ :=
  (1 - field.fraction cell q i) * field.normalizedFace cell i false +
    field.fraction cell q i * field.normalizedFace cell i true

theorem bounds_of_faces {cell : Cell} {q lower upper : Point} (located : field.Contains cell q)
    (enclosed : ∀ i side, lower i ≤ field.normalizedFace cell i side ∧
      field.normalizedFace cell i side ≤ upper i) (i : Axis) :
    lower i ≤ field.normalizedAt cell q i ∧ field.normalizedAt cell q i ≤ upper i := by
  have f0 : 0 ≤ field.fraction cell q i :=
    div_nonneg (sub_nonneg.mpr (located i).1) field.width_pos.le
  have f1 : 0 ≤ 1 - field.fraction cell q i := by
    apply sub_nonneg.mpr
    exact (div_le_one₀ field.width_pos).mpr (by linarith only [(located i).2])
  have lo := add_le_add
    (mul_le_mul_of_nonneg_left (enclosed i false).1 f1)
    (mul_le_mul_of_nonneg_left (enclosed i true).1 f0)
  have hi := add_le_add
    (mul_le_mul_of_nonneg_left (enclosed i false).2 f1)
    (mul_le_mul_of_nonneg_left (enclosed i true).2 f0)
  refine ⟨?_, ?_⟩
  · calc
      lower i = (1 - field.fraction cell q i) * lower i + field.fraction cell q i * lower i := by ring
      _ ≤ field.normalizedAt cell q i := lo
  · calc
      field.normalizedAt cell q i ≤
          (1 - field.fraction cell q i) * upper i + field.fraction cell q i * upper i := hi
      _ = upper i := by ring

end AffineField

/-- At almost every relevant time while the path is in the corridor, its
ambient velocity is the affine sample of a covering cell and the Y command is held.
The field can be the exact finite-volume field or another field with checked faces. -/
def Path.FollowsAffineField {Cell : Type*} (p : Path) (c : Certificate)
    (field : AffineField Cell) (inlet command : ℝ) : Prop :=
  ∀ᵐ t ∂volume, 0 ≤ t → t < p.endTime → t ≤ c.latest → c.corridor.Contains (p.position t) →
    ∃ cell, field.Contains cell (p.position t) ∧
      p.ambientVelocity t = (fun i => inlet * field.normalizedAt cell (p.position t) i) ∧
      p.lateralCommand t = command

/-- Endpoint bounds supply the local velocity premise of the swept first-event theorem. -/
theorem Path.FollowsAffineField.local_enclosure {Cell : Type*} {p : Path} {c : Certificate}
    {field : AffineField Cell} {inlet command : ℝ} {lower upper : Point}
    (trace : p.FollowsAffineField c field inlet command) (inlet_pos : 0 < inlet)
    (faces : ∀ cell i side, lower i ≤ field.normalizedFace cell i side ∧
      field.normalizedFace cell i side ≤ upper i)
    (rounded : ∀ i,
      c.velocityLower i ≤ Point.withLateralCommand (fun j => inlet * lower j) command i ∧
      Point.withLateralCommand (fun j => inlet * upper j) command i ≤ c.velocityUpper i) :
    ∀ i, ∀ᵐ t ∂volume, 0 ≤ t → t < p.endTime → t ≤ c.latest →
      c.corridor.Contains (p.position t) →
      c.velocityLower i ≤ p.velocity t i ∧ p.velocity t i ≤ c.velocityUpper i := by
  intro i
  filter_upwards [trace] with t ht ht0 htEnd htLatest inside
  obtain ⟨cell, located, ambient, held⟩ := ht ht0 htEnd htLatest inside
  obtain ⟨lo, hi⟩ := field.bounds_of_faces located (faces cell) i
  have loSI := mul_le_mul_of_nonneg_left lo inlet_pos.le
  have hiSI := mul_le_mul_of_nonneg_left hi inlet_pos.le
  refine ⟨(rounded i).1.trans ?_, le_trans ?_ (rounded i).2⟩ <;>
    rw [Path.velocity, ambient, held]
  · cases i
    · exact loSI
    · exact add_le_add loSI (le_refl command)
    · exact loSI
  · cases i
    · exact hiSI
    · exact add_le_add hiSI (le_refl command)
    · exact hiSI

/-- For an admitted path in an X row, finitely many interface planes give
finitely many interface times on the swept prefix. Positive axial progress
rules out returning to an interface. -/
theorem Path.Follows.axialInterfaceTimes_finite {p : Path} {c : Certificate}
    (follows : p.Follows c) (arithmetic : c.Arithmetic) {planes : Set ℝ}
    (finite : planes.Finite) :
    {t | t ∈ Icc 0 (min p.endTime c.latest) ∧ p.position t .x ∈ planes}.Finite := by
  refine Set.Finite.of_injOn (f := fun t => p.position t .x) ?_ ?_ finite
  · intro t ht
    exact ht.2
  · intro s hs t ht same
    apply (follows.signedProgress_strictMonoOn arithmetic).injOn hs.1 ht.1
    exact congrArg (fun x => x - c.finish) same

end

end Navier.Tunnel.FirstEvent
