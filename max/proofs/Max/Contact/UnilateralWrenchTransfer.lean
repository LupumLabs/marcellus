import Max.Whitney.TransferRigidMotion
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Unilateral transfer of integrated point forces in one registered Cartesian chart.
A load is a nonnegative amplitude on each declared ray. The normal fixes the units
of that amplitude and of its conjugate velocity. -/

namespace Max.UnilateralWrenchTransfer

open Matrix TransferRigidMotion
open scoped BigOperators

set_option autoImplicit false

/-- A registered contact point and a nonzero oriented force direction. -/
structure ContactRay where
  position : Vec3 ℚ
  normal : Vec3 ℚ
  normal_ne_zero : normal ≠ 0

/-- Unit amplitude gives the force and its moment about the chosen origin. -/
def ContactRay.wrench (ray : ContactRay) (origin : Vec3 ℚ) : Probe → ℚ :=
  Sum.elim ray.normal (cross (ray.position - origin) ray.normal)

def wrenchRows {ι : Type*} (origin : Vec3 ℚ) (source : ι → ContactRay) : Matrix Probe ι ℚ :=
  Matrix.of fun probe i => (source i).wrench origin probe

/-- The signed work-conjugate velocity on a contact ray under a rigid motion. -/
def ContactRay.velocity (ray : ContactRay) (origin translation spin : Vec3 ℚ) : ℚ :=
  ray.normal ⬝ᵥ (translation + cross spin (ray.position - origin))

theorem rigidVelocity_eq_transpose {ι : Type*} (origin translation spin : Vec3 ℚ)
    (source : ι → ContactRay) :
    (fun i => (source i).velocity origin translation spin) =
      (wrenchRows origin source)ᵀ *ᵥ Sum.elim translation spin := by
  funext i
  change (source i).velocity origin translation spin =
    ∑ p : Probe, (source i).wrench origin p * Sum.elim translation spin p
  rw [Fintype.sum_sum_type]
  simp [ContactRay.velocity, ContactRay.wrench, cross, dotProduct, Fin.sum_univ_three]
  ring

def NonnegativeLoad {ι : Type*} (load : ι → ℚ) : Prop := ∀ i, 0 ≤ load i

def PreservesUnilateral {ι κ : Type*} [Fintype κ] (scatter : Matrix ι κ ℚ) : Prop :=
  ∀ load, NonnegativeLoad load → NonnegativeLoad (scatter *ᵥ load)

private theorem unitLoad_nonnegative {ι : Type*} [DecidableEq ι] (j : ι) :
    NonnegativeLoad (Pi.single j 1) := by
  intro k
  by_cases h : k = j <;> simp [h]

/-- Testing all compressive loads is equivalent to testing the assembled entries,
including when multiple stored terms address the same source coordinate. -/
theorem preservesUnilateral_iff {ι κ : Type*} [Fintype κ] (scatter : Matrix ι κ ℚ) :
    PreservesUnilateral scatter ↔ ∀ i j, 0 ≤ scatter i j := by
  classical
  constructor
  · intro preserves i j
    simpa only [mulVec_single_one, col_apply] using
      preserves (Pi.single j 1) (unitLoad_nonnegative j) i
  · intro entries load h i
    exact Finset.sum_nonneg fun j _ => mul_nonneg (entries i j) (h j)

/-- Source and target resultant and torque must agree on every compressive load. -/
def PreservesWrench {ι κ : Type*} [Fintype ι] [Fintype κ] (origin : Vec3 ℚ)
    (source : ι → ContactRay) (target : κ → ContactRay) (scatter : Matrix ι κ ℚ) : Prop :=
  ∀ load, NonnegativeLoad load →
    wrenchRows origin source *ᵥ (scatter *ᵥ load) = wrenchRows origin target *ᵥ load

/-- Positive unit loads test the full wrench operator, including its signed extension. -/
theorem preservesWrench_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (origin : Vec3 ℚ)
    (source : ι → ContactRay) (target : κ → ContactRay) (scatter : Matrix ι κ ℚ) :
    PreservesWrench origin source target scatter ↔
      wrenchRows origin source * scatter = wrenchRows origin target := by
  classical
  constructor
  · intro preserves
    ext p j
    have h := preserves (Pi.single j 1) (unitLoad_nonnegative j)
    rw [mulVec_mulVec, mulVec_single_one, mulVec_single_one] at h
    exact congrFun h p
  · intro rows load _
    rw [mulVec_mulVec, rows]

/-- The six existing translation and rotation probes act on arbitrary oriented rays. -/
theorem preservesWrench_iff_rigidColumns {ι κ : Type*} [Fintype ι] [Fintype κ]
    (origin : Vec3 ℚ) (source : ι → ContactRay) (target : κ → ContactRay)
    (scatter : Matrix ι κ ℚ) :
    PreservesWrench origin source target scatter ↔
      scatterᵀ * (wrenchRows origin source)ᵀ = (wrenchRows origin target)ᵀ := by
  rw [preservesWrench_iff]
  constructor <;> intro h <;>
    simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose h

/-- The transpose is the velocity interpolation paired with this force scatter. -/
theorem transpose_work {ι κ : Type*} [Fintype ι] [Fintype κ] (scatter : Matrix ι κ ℚ)
    (velocity : ι → ℚ) (load : κ → ℚ) :
    load ⬝ᵥ (scatterᵀ *ᵥ velocity) = (scatter *ᵥ load) ⬝ᵥ velocity := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem reproduces_rigidVelocity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (origin translation spin : Vec3 ℚ) (source : ι → ContactRay) (target : κ → ContactRay)
    (scatter : Matrix ι κ ℚ) (exactWrench : PreservesWrench origin source target scatter) :
    scatterᵀ *ᵥ (fun i => (source i).velocity origin translation spin) =
      fun j => (target j).velocity origin translation spin := by
  rw [rigidVelocity_eq_transpose, rigidVelocity_eq_transpose, mulVec_mulVec,
    (preservesWrench_iff_rigidColumns ..).mp exactWrench]

/-- The attainable rational wrenches form the conic hull of the registered source wrenches. -/
def wrenchCone {ι : Type*} (origin : Vec3 ℚ) (source : ι → ContactRay) :
    PointedCone ℚ (Probe → ℚ) :=
  PointedCone.hull ℚ (Set.range fun i => (source i).wrench origin)

theorem wrenchRows_mulVec {ι : Type*} [Fintype ι] (origin : Vec3 ℚ)
    (source : ι → ContactRay) (load : ι → ℚ) :
    wrenchRows origin source *ᵥ load = ∑ i, load i • (source i).wrench origin := by
  funext p
  simp [wrenchRows, mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem mem_wrenchCone_iff {ι : Type*} [Fintype ι] (origin : Vec3 ℚ)
    (source : ι → ContactRay) (w : Probe → ℚ) :
    w ∈ wrenchCone origin source ↔
      ∃ load, NonnegativeLoad load ∧ wrenchRows origin source *ᵥ load = w := by
  rw [wrenchCone, PointedCone.hull, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i => (c i : ℚ), fun i => (c i).property, (wrenchRows_mulVec ..).trans hc⟩
  · rintro ⟨load, h, rfl⟩
    exact ⟨fun i => ⟨load i, h i⟩, (wrenchRows_mulVec ..).symm⟩

/-- One scatter works on the entire target orthant exactly when every target generator
belongs to the source wrench cone. Each generator supplies an independent matrix column. -/
theorem exists_transfer_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (origin : Vec3 ℚ)
    (source : ι → ContactRay) (target : κ → ContactRay) :
    (∃ scatter : Matrix ι κ ℚ,
      PreservesUnilateral scatter ∧ PreservesWrench origin source target scatter) ↔
      ∀ j, (target j).wrench origin ∈ wrenchCone origin source := by
  classical
  constructor
  · rintro ⟨scatter, positive, preserves⟩ j
    refine (mem_wrenchCone_iff ..).2 ⟨scatter.col j, fun i =>
      (preservesUnilateral_iff _).1 positive i j, ?_⟩
    exact funext fun p => congrFun (congrFun ((preservesWrench_iff ..).1 preserves) p) j
  · intro hex
    choose c positive fit using fun j => (mem_wrenchCone_iff ..).1 (hex j)
    refine ⟨Matrix.of (fun i j => c j i), (preservesUnilateral_iff _).2 (fun i j => positive j i),
      (preservesWrench_iff ..).2 ?_⟩
    exact Matrix.ext fun p j => congrFun (fit j) p

/-- Each signed Cartesian sample from the bounded replay selects a contact ray. -/
def ContactRay.ofSample (s : Sample ℚ) : ContactRay where
  position := s.position
  normal := direction s
  normal_ne_zero := by
    intro h
    have atAxis := congrFun h s.axis
    cases hr : s.reversed <;> simp [direction, hr] at atAxis

@[simp] theorem wrenchRows_ofSample {ι : Type*} (origin : Vec3 ℚ) (s : ι → Sample ℚ) :
    wrenchRows origin (fun i => ContactRay.ofSample (s i)) = momentRows origin s := rfl

/-- Following a successful signed bounded replay, entrywise positivity of its assembled
matrix is the exact additional condition for unilateral wrench transfer. -/
theorem bounded_transfer_iff {native target : ℕ} (rows : SparseRows native target)
    (d : ℕ) (hd : 0 < d) (s : Fin native → Sample ℤ) (t : Fin target → Sample ℤ)
    (accepted : rows.checkBounded d s t = true) :
    (PreservesUnilateral (rows.interpolation d)ᵀ ∧
      PreservesWrench 0 (fun i => ContactRay.ofSample (s i).toRat)
        (fun j => ContactRay.ofSample (t j).toRat) (rows.interpolation d)ᵀ) ↔
      ∀ i j, 0 ≤ rows.interpolation d j i := by
  have columns := (rows.check_iff_rigid_columns d hd s t).1 (rows.check_of_bounded d s t accepted)
  have h := (preservesWrench_iff_rigidColumns 0 (fun i => ContactRay.ofSample (s i).toRat)
    (fun j => ContactRay.ofSample (t j).toRat) (rows.interpolation d)ᵀ).2 (by simpa using columns)
  rw [and_iff_left h, preservesUnilateral_iff]
  rfl

end Max.UnilateralWrenchTransfer
