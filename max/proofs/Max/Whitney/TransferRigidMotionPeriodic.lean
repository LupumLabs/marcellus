import Max.Whitney.TransferRigidMotion
import Max.Geometry.IntegralWindingObstructions

/-! # Common periodic images for rigid-motion transfer

The caller registers wrapped samples and integral period vectors in the same
Cartesian ticks. One vector of integer period coefficients chooses the image
of each native or target sample throughout the transfer. The assembled system
tests the resulting torque equations on integers. Replaying a proposed chart
in Rust requires its lifted positions and row weights to fit the signed input
words and the positive denominator to fit its unsigned word. The bounded
six-probe check tests the ordered accumulations on those supplied lifts.
-/

namespace Max.TransferRigidMotionPeriodic

open Max.TransferRigidMotion Max.IntegralWindingObstructions Matrix

set_option autoImplicit false

variable {native target : ℕ} {G : Type*}

/-- Period generators may be oblique or dependent. The same generators act
on all samples, with their registered signed axes unchanged. -/
structure Registration (native target : ℕ) (G : Type*) where
  periods : G → Vec3 ℤ
  source : Fin native → Sample ℤ
  destination : Fin target → Sample ℤ
  rows : SparseRows native target
  denominator : ℕ
  positive : 0 < denominator

/-- One coefficient for each generator of each native or target image. -/
abbrev ImageIndex (native target : ℕ) (G : Type*) := (Fin native × G) ⊕ (Fin target × G)

/-- Lift the position by the indicated integer combination of period vectors. -/
def liftSample [Fintype G] (periods : G → Vec3 ℤ) (s : Sample ℤ) (image : G → ℤ) : Sample ℤ :=
  { s with position := fun a => s.position a + ∑ g, periods g a * image g }

private theorem liftSample_rotation [Fintype G] (periods : G → Vec3 ℤ) (s : Sample ℤ)
    (image : G → ℤ) (axis : Fin 3) :
    probeValue 0 (liftSample periods s image) (.inr axis) = probeValue 0 s (.inr axis) +
      ∑ g, cross (periods g) (direction s) axis * image g := by
  simp only [probeValue, Sum.elim_inr, sub_zero]
  change cross (fun a => s.position a + ∑ g, periods g a * image g) (direction s) axis =
    cross s.position (direction s) axis + ∑ g, cross (periods g) (direction s) axis * image g
  have component (a b : Fin 3) : (s.position a + ∑ g, periods g a * image g) * direction s b =
      s.position a * direction s b + ∑ g, periods g a * direction s b * image g := by
    rw [add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun g _ => by ring
  fin_cases axis <;> simp [cross, component, sub_mul, Finset.sum_sub_distrib] <;> ring

private def sourceWeight (rows : SparseRows native target) (row : Fin target) (i : Fin native) : ℤ :=
  ∑ term, if rows.index row term = i then rows.weight row term else 0

private theorem sourceWeight_apply (rows : SparseRows native target) (row : Fin target) (f : Fin native → ℤ) :
    (∑ i, sourceWeight rows row i * f i) = rows.numerator f row := by
  simp only [sourceWeight, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [SparseRows.numerator]

namespace Registration

variable (c : Registration native target G)

def liftedSource [Fintype G] (image : ImageIndex native target G → ℤ) (i : Fin native) : Sample ℤ :=
  liftSample c.periods (c.source i) (fun g => image (.inl (i, g)))

def liftedDestination [Fintype G] (image : ImageIndex native target G → ℤ) (j : Fin target) : Sample ℤ :=
  liftSample c.periods (c.destination j) (fun g => image (.inr (j, g)))

/-- The translation probes depend only on the signed axes and the original row weights. -/
def TranslationsMatch : Prop :=
  ∀ j a, c.rows.numerator (fun i => direction (c.source i) a) j =
    (c.denominator : ℤ) * direction (c.destination j) a

/-- All three rotation probes evaluated on one proposed common lift at origin zero. -/
def RotationsMatch [Fintype G] (image : ImageIndex native target G → ℤ) : Prop :=
  ∀ j a, c.rows.numerator (fun i => probeValue 0 (c.liftedSource image i) (.inr a)) j =
    (c.denominator : ℤ) * probeValue 0 (c.liftedDestination image j) (.inr a)

/-- Native columns collect every term using that slot. Target columns subtract
the target moment only in its own row. Each coefficient reads period × signed direction. -/
def torqueMatrix : Matrix (Fin target × Fin 3) (ImageIndex native target G) ℤ :=
  fun (j, a) col => match col with
    | .inl (i, g) => sourceWeight c.rows j i * cross (c.periods g) (direction (c.source i)) a
    | .inr (k, g) => if k = j then -((c.denominator : ℤ) * cross (c.periods g) (direction (c.destination k)) a)
        else 0

/-- Target moment minus weighted source moment at the registered wrapped positions. -/
def torqueDefect : Fin target × Fin 3 → ℤ :=
  fun (j, a) => (c.denominator : ℤ) * probeValue 0 (c.destination j) (.inr a) -
    c.rows.numerator (fun i => probeValue 0 (c.source i) (.inr a)) j

variable [Fintype G]

private theorem torqueMatrix_apply (image : ImageIndex native target G → ℤ) (j : Fin target) (a : Fin 3) :
    (c.torqueMatrix *ᵥ image) (j, a) =
      c.rows.numerator (fun i => ∑ g, cross (c.periods g) (direction (c.source i)) a * image (.inl (i, g))) j -
      (c.denominator : ℤ) * ∑ g, cross (c.periods g) (direction (c.destination j)) a * image (.inr (j, g)) := by
  rw [← sourceWeight_apply]
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, torqueMatrix, ite_mul, zero_mul]
  simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero, neg_mul, Finset.sum_neg_distrib, mul_assoc,
    ← Finset.mul_sum]
  simp [sub_eq_add_neg]

private theorem rotation_eq_iff (image : ImageIndex native target G → ℤ) (j : Fin target) (a : Fin 3) :
    c.rows.numerator (fun i => probeValue 0 (c.liftedSource image i) (.inr a)) j =
        (c.denominator : ℤ) * probeValue 0 (c.liftedDestination image j) (.inr a) ↔
      (c.torqueMatrix *ᵥ image) (j, a) = c.torqueDefect (j, a) := by
  simp only [liftedSource, liftedDestination, liftSample_rotation, torqueMatrix_apply, torqueDefect,
    SparseRows.numerator, mul_add, Finset.sum_add_distrib]
  constructor <;> intro h <;> linarith

/-- The assembled integer equations are equivalent to reproducing all three
rotations on the proposed lift, independently of translation compatibility. -/
theorem rotations_iff (image : ImageIndex native target G → ℤ) :
    c.RotationsMatch image ↔ c.torqueMatrix *ᵥ image = c.torqueDefect := by
  constructor
  · intro h
    exact funext fun (j, a) => (c.rotation_eq_iff image j a).mp (h j a)
  · intro h j a
    exact (c.rotation_eq_iff image j a).mpr (congrFun h (j, a))

/-- The existing exact six-probe checker factors into the registered translation
conditions and the single integer system on the proposed images. -/
theorem check_iff (image : ImageIndex native target G → ℤ) :
    c.rows.check c.denominator (c.liftedSource image) (c.liftedDestination image) = true ↔
      c.TranslationsMatch ∧ c.torqueMatrix *ᵥ image = c.torqueDefect := by
  rw [SparseRows.check, decide_eq_true_eq, ← c.rotations_iff]
  constructor
  · intro ok
    exact ⟨fun j a => ok.2 j (.inl a), fun j a => ok.2 j (.inr a)⟩
  · rintro ⟨translations, rotations⟩
    refine ⟨c.positive, ?_⟩
    intro j probe
    cases probe with
    | inl a => exact translations j a
    | inr a => exact rotations j a

/-- With the existing transpose scatter, the same system characterizes
resultant and torque preservation for every load and every common origin. -/
theorem system_iff_force_and_torque (image : ImageIndex native target G → ℤ) :
    (c.TranslationsMatch ∧ c.torqueMatrix *ᵥ image = c.torqueDefect) ↔
    ∀ (origin : Vec3 ℚ) (force : Fin target → ℚ),
      let source := fun i => (c.liftedSource image i).toRat
      let destination := fun j => (c.liftedDestination image j).toRat
      let scattered := (c.rows.interpolation c.denominator)ᵀ *ᵥ force
      resultant source scattered = resultant destination force ∧
        torque origin source scattered = torque origin destination force :=
  (c.check_iff image).symm.trans
    (c.rows.check_iff_force_and_torque c.denominator c.positive (c.liftedSource image) (c.liftedDestination image))

/-- A bounded six-probe success supplies one solution of the integer system. -/
theorem system_of_bounded (image : ImageIndex native target G → ℤ)
    (checked : c.rows.checkBounded c.denominator (c.liftedSource image) (c.liftedDestination image) = true) :
    c.TranslationsMatch ∧ c.torqueMatrix *ᵥ image = c.torqueDefect :=
  (c.check_iff image).mp (c.rows.check_of_bounded _ _ _ checked)

/-- With a checked scaled inverse, rational range and one modular feasibility
test decide existence of integral images for the exact six-probe equations. -/
theorem exists_chart_iff (inverse : ScaledInverse c.torqueMatrix) :
    (∃ image, c.rows.check c.denominator (c.liftedSource image) (c.liftedDestination image) = true) ↔
      c.TranslationsMatch ∧ inverse.OnRange c.torqueDefect ∧
        SolvableOver (ZMod inverse.modulus) c.torqueMatrix c.torqueDefect := by
  rw [← inverse.integral_iff_range_and_modular]
  simp_rw [c.check_iff]
  exact exists_and_left

/-- A separating modular row on the assembled system excludes every common lift. -/
theorem no_chart_of_modular_row (d : ℕ) (row : Fin target × Fin 3 → ZMod d)
    (checked : checkModularRow c.torqueMatrix c.torqueDefect d row = true) :
    ¬ ∃ image, c.rows.check c.denominator (c.liftedSource image) (c.liftedDestination image) = true := by
  rintro ⟨image, accepted⟩
  exact checkModularRow_sound _ _ _ _ checked ⟨image, ((c.check_iff image).mp accepted).2⟩

end Registration

namespace Controls

private def alongY (x : ℤ) : Sample ℤ := ⟨![x, 0, 0], 1, false⟩

private def midpoints (n : ℕ) : SparseRows 2 n := ⟨fun _ => 2, fun _ i => i, fun _ _ => 1⟩

/-- The two midpoint rows refer to the same pair of native slots in a period-four chart. -/
def parity : Registration 2 2 Unit where
  periods _ := ![4, 0, 0]
  source := ![alongY 0, alongY 2]
  destination := ![alongY 1, alongY 3]
  rows := midpoints 2
  denominator := 2
  positive := by decide

private def moveFirstSource (i : ImageIndex 2 2 Unit) : ℤ := if i = .inl (0, ()) then 1 else 0

/-- The rows pass the existing bounded check separately by choosing x=0 and x=4,
respectively, as the image of the same native slot at x=0. -/
theorem separate_midpoints :
    (midpoints 1).checkBounded 2 (parity.liftedSource 0) (fun _ => parity.destination 0) = true ∧
    (midpoints 1).checkBounded 2 (parity.liftedSource moveFirstSource) (fun _ => parity.destination 1) = true := by
  decide +kernel

/-- Add both z-torque rows modulo eight. The result annihilates every image
column, while the wrapped defect reads four. -/
def parityRow (r : Fin 2 × Fin 3) : ZMod 8 := if r.2 = 2 then 1 else 0

theorem parity_obstruction :
    checkModularRow parity.torqueMatrix parity.torqueDefect 8 parityRow = true ∧
    (¬ ∃ image, parity.torqueMatrix *ᵥ image = parity.torqueDefect) ∧
    (¬ ∃ image, parity.rows.check 2 (parity.liftedSource image) (parity.liftedDestination image) = true) := by
  have checked : checkModularRow parity.torqueMatrix parity.torqueDefect 8 parityRow = true := by decide +kernel
  exact ⟨checked, checkModularRow_sound _ _ _ _ checked, parity.no_chart_of_modular_row 8 parityRow checked⟩

/-- Three midpoint rows cross seams in y, z, and x respectively. The middle
row measures velocity along the negative x direction. -/
def threeAxis : Registration 6 3 (Fin 3) where
  periods := ![![4,0,0], ![0,4,0], ![0,0,4]]
  source := ![⟨0, 2, false⟩, ⟨![0,2,0], 2, false⟩,
    ⟨0, 0, true⟩, ⟨![0,0,2], 0, true⟩, ⟨0, 1, false⟩, ⟨![2,0,0], 1, false⟩]
  destination := ![⟨![0,3,0], 2, false⟩, ⟨![0,0,3], 0, true⟩, ⟨![3,0,0], 1, false⟩]
  rows := ⟨fun _ => 2, ![![0,1], ![2,3], ![4,5]], fun _ _ => 1⟩
  denominator := 2
  positive := by decide

def seamColumn (a : Fin 3) : ImageIndex 6 3 (Fin 3) := .inl (![0,2,4] a, ![1,2,0] a)

def seamImages (i : ImageIndex 6 3 (Fin 3)) : ℤ := if ∃ a, i = seamColumn a then 1 else 0

/-- The three selected image columns give independent signed rotation changes.
Adding one period at each of them resolves every torque equation and passes
all six bounded probes on the lifted samples. -/
theorem three_axis_chart :
    (∀ a b : Fin 3, threeAxis.torqueMatrix (a, a) (seamColumn b) = if a = b then ![4,-4,4] a else 0) ∧
    (∀ j a : Fin 3, threeAxis.torqueDefect (j, a) = if j = a then ![4,-4,4] a else 0) ∧
    threeAxis.torqueMatrix *ᵥ seamImages = threeAxis.torqueDefect ∧
    threeAxis.rows.checkBounded 2 (threeAxis.liftedSource seamImages) (threeAxis.liftedDestination seamImages) =
      true := by
  have checked : threeAxis.rows.checkBounded 2 (threeAxis.liftedSource seamImages)
      (threeAxis.liftedDestination seamImages) = true := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, (threeAxis.system_of_bounded seamImages checked).2, checked⟩

end Controls

end Max.TransferRigidMotionPeriodic

/-- info: 'Max.TransferRigidMotionPeriodic.Registration.rotations_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferRigidMotionPeriodic.Registration.rotations_iff

/-- info: 'Max.TransferRigidMotionPeriodic.Registration.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferRigidMotionPeriodic.Registration.check_iff

/-- info: 'Max.TransferRigidMotionPeriodic.Registration.system_iff_force_and_torque' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferRigidMotionPeriodic.Registration.system_iff_force_and_torque

/-- info: 'Max.TransferRigidMotionPeriodic.Registration.system_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferRigidMotionPeriodic.Registration.system_of_bounded

/-- info: 'Max.TransferRigidMotionPeriodic.Registration.exists_chart_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferRigidMotionPeriodic.Registration.exists_chart_iff

/-- info: 'Max.TransferRigidMotionPeriodic.Registration.no_chart_of_modular_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferRigidMotionPeriodic.Registration.no_chart_of_modular_row

/-- info: 'Max.TransferRigidMotionPeriodic.Controls.separate_midpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferRigidMotionPeriodic.Controls.separate_midpoints

/-- info: 'Max.TransferRigidMotionPeriodic.Controls.parity_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferRigidMotionPeriodic.Controls.parity_obstruction

/-- info: 'Max.TransferRigidMotionPeriodic.Controls.three_axis_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferRigidMotionPeriodic.Controls.three_axis_chart
