import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Rational affine motion and the real planar predicates it determines. -/

namespace Max.MovingPlanar

set_option autoImplicit false

abbrev Point (F : Type*) := F × F

def orientation {F : Type*} [Ring F] (a b c : Point F) : F :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def segmentPoint {F : Type*} [Ring F] (a b : Point F) (t : F) : Point F :=
  (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

@[simp] theorem segmentPoint_zero {F : Type*} [Ring F] (a b : Point F) :
    segmentPoint a b 0 = a := by
  simp [segmentPoint]

@[simp] theorem segmentPoint_one {F : Type*} [Ring F] (a b : Point F) :
    segmentPoint a b 1 = b := by
  simp [segmentPoint]

theorem orientation_segmentPoint {F : Type*} [CommRing F] (a b c d : Point F) (t : F) :
    orientation a b (segmentPoint c d t) = (1 - t) * orientation a b c + t * orientation a b d := by
  simp only [orientation, segmentPoint]
  ring

@[simp] theorem orientation_first {F : Type*} [Ring F] (a b : Point F) :
    orientation a b a = 0 := by simp [orientation]

@[simp] theorem orientation_second {F : Type*} [CommRing F] (a b : Point F) :
    orientation a b b = 0 := by simp [orientation, mul_comm]

def OnSegment (a b p : Point ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ segmentPoint a b t = p

def Intersect (a b c d : Point ℝ) : Prop :=
  ∃ p, OnSegment a b p ∧ OnSegment c d p

def MeetOnlyAt (s u v : Point ℝ) : Prop :=
  ∀ p, OnSegment s u p → OnSegment s v p → p = s

theorem orientation_onSegment {a b p : Point ℝ} (on : OnSegment a b p) :
    orientation a b p = 0 := by
  obtain ⟨t, _, _, rfl⟩ := on
  simp [orientation_segmentPoint]

structure Trajectory where
  initial : Point ℚ
  final : Point ℚ

def Trajectory.position {F : Type*} [Field F] (motion : Trajectory) (t : F) : Point F :=
  segmentPoint (motion.initial.1, motion.initial.2) (motion.final.1, motion.final.2) t

def Trajectory.velocity (motion : Trajectory) : Point ℚ :=
  (motion.final.1 - motion.initial.1, motion.final.2 - motion.initial.2)

structure Quadratic where
  constant : ℚ
  linear : ℚ
  quadratic : ℚ

def Quadratic.eval {F : Type*} [Field F] (q : Quadratic) (t : F) : F :=
  (q.constant : F) + (q.linear : F) * t + (q.quadratic : F) * t ^ 2

/-- Signed twice-area has degree at most two under affine motion. -/
def orientPoly (a b c : Trajectory) : Quadratic :=
  let abx := b.initial.1 - a.initial.1
  let aby := b.initial.2 - a.initial.2
  let acx := c.initial.1 - a.initial.1
  let acy := c.initial.2 - a.initial.2
  let abdx := b.velocity.1 - a.velocity.1
  let abdy := b.velocity.2 - a.velocity.2
  let acdx := c.velocity.1 - a.velocity.1
  let acdy := c.velocity.2 - a.velocity.2
  ⟨abx * acy - aby * acx, abdx * acy + abx * acdy - abdy * acx - aby * acdx,
    abdx * acdy - abdy * acdx⟩

theorem orientPoly_eval {F : Type*} [Field F] [CharZero F] (a b c : Trajectory) (t : F) :
    (orientPoly a b c).eval t = orientation (a.position t) (b.position t) (c.position t) := by
  simp [orientPoly, Quadratic.eval, orientation, Trajectory.position, Trajectory.velocity, segmentPoint]
  ring

end Max.MovingPlanar
