import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel

/-! Exact certificates for the weighted pressure-gradient defect of stored face words.

The finite face table, decoded rational gradient words and inverse spacings, and
positive weights are inputs. The check takes place in pressure coordinates,
after dividing each stored gradient by its stored inverse spacing. The words
are read before velocity subtraction. The face table contains the admitted
faces in their stored orientations, with distinct identities for parallel
faces and with periodic loops allowed. The kernel works on the decoded table
and finite witnesses after host admission. Types ensure valid indices and
positive inverse spacings and weights.
-/

namespace Navier.Semantics.PressureGradientCertificate

set_option autoImplicit false

structure Face (cells : ℕ) where
  tail : Fin cells
  head : Fin cells
  storedGradient : ℚ
  inverseSpacing : ℚ
  weight : ℚ
  inverseSpacing_pos : 0 < inverseSpacing
  weight_pos : 0 < weight

namespace Face

variable {cells : ℕ} (f : Face cells)

/-- Stored gradient in pressure coordinates. -/
def normalizedGradient : ℚ := f.storedGradient / f.inverseSpacing

/-- The signed pressure change in the stored orientation. -/
def pressureDifference (p : Fin cells → ℚ) : ℚ := p f.head - p f.tail

def residual (p : Fin cells → ℚ) : ℚ := f.normalizedGradient - f.pressureDifference p

/-- Weighted defect of this face for a proposed pressure. -/
def defect (p : Fin cells → ℚ) : ℚ := |f.residual p| / f.weight

theorem residual_eq (p : Fin cells → ℚ) :
    f.residual p = (f.storedGradient - f.inverseSpacing * f.pressureDifference p) /
      f.inverseSpacing := by
  rw [residual, normalizedGradient, sub_div, mul_comm f.inverseSpacing,
    mul_div_cancel_right₀ _ f.inverseSpacing_pos.ne']

end Face

structure Model (cells faces : ℕ) where
  face : Fin faces → Face cells

/-- A step names a face identity and selects its stored or reversed direction. -/
structure Step (faces : ℕ) where
  face : Fin faces
  forward : Bool

namespace Step

variable {cells faces : ℕ} (s : Step faces) (m : Model cells faces)

def tail : Fin cells := if s.forward then (m.face s.face).tail else (m.face s.face).head

def head : Fin cells := if s.forward then (m.face s.face).head else (m.face s.face).tail

def signed (x : ℚ) : ℚ := if s.forward then x else -x

/-- Traverse the same face in the opposite direction. -/
def reverse : Step faces := ⟨s.face, !s.forward⟩

@[simp] theorem reverse_face : s.reverse.face = s.face := rfl

@[simp] theorem reverse_tail : s.reverse.tail m = s.head m := by
  cases orientation : s.forward <;> simp [reverse, tail, head, orientation]

@[simp] theorem reverse_head : s.reverse.head m = s.tail m := by
  cases orientation : s.forward <;> simp [reverse, tail, head, orientation]

@[simp] theorem reverse_reverse : s.reverse.reverse = s := by
  obtain ⟨face, forward⟩ := s
  cases forward <;> rfl

@[simp] theorem signed_reverse (x : ℚ) : s.reverse.signed x = -s.signed x := by
  cases orientation : s.forward <;> simp [reverse, signed, orientation]

private theorem signed_sub (x y : ℚ) : s.signed (x - y) = s.signed x - s.signed y := by
  cases orientation : s.forward <;>
    simp [signed, orientation, sub_eq_add_neg, add_comm]

private theorem abs_signed (x : ℚ) : |s.signed x| = |x| := by
  cases orientation : s.forward <;> simp [signed, orientation]

private theorem signed_pressureDifference (p : Fin cells → ℚ) :
    s.signed ((m.face s.face).pressureDifference p) = p (s.head m) - p (s.tail m) := by
  cases orientation : s.forward <;>
    simp [signed, head, tail, Face.pressureDifference, orientation, neg_sub]

end Step

/-- Reverse traversal order and direction. -/
def reverseWalk {faces : ℕ} (walk : List (Step faces)) : List (Step faces) :=
  walk.reverse.map Step.reverse

private theorem reverseWalk_cons {faces : ℕ} (s : Step faces) (rest : List (Step faces)) :
    reverseWalk (s :: rest) = reverseWalk rest ++ [s.reverse] := by
  rw [reverseWalk, List.reverse_cons, List.map_append]
  rfl

@[simp] theorem reverseWalk_reverseWalk {faces : ℕ} (walk : List (Step faces)) :
    reverseWalk (reverseWalk walk) = walk := by
  simp [reverseWalk, List.map_map, Function.comp_def]

/-- The two signed comparisons used by the host on decoded rationals. -/
private def within (value allowance : ℚ) : Bool :=
  decide (value ≤ allowance) && decide (-value ≤ allowance)

private theorem within_iff (value allowance : ℚ) : within value allowance = true ↔
    |value| ≤ allowance := by
  simp [within, abs_le']

namespace Model

variable {cells faces : ℕ} (m : Model cells faces)

/-- A nonnegative bound on the weighted defect of every admitted face. -/
def Bounded (t : ℚ) (p : Fin cells → ℚ) : Prop :=
  0 ≤ t ∧ ∀ f, (m.face f).defect p ≤ t

/-- Check the proposed pressure with exact local comparisons. -/
def checkUpper (t : ℚ) (p : Fin cells → ℚ) : Bool :=
  decide (0 ≤ t) && (List.finRange faces).all
    (fun f => within ((m.face f).residual p) (t * (m.face f).weight))

theorem checkUpper_iff (t : ℚ) (p : Fin cells → ℚ) :
    m.checkUpper t p = true ↔ m.Bounded t p := by
  simp only [checkUpper, Bounded, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_const, within_iff, Face.defect, div_le_iff₀ (Face.weight_pos _)]

/-- Check adjacency from the given first cell to the given last cell. -/
def follows (m : Model cells faces) (first last : Fin cells) : List (Step faces) → Bool
  | [] => decide (first = last)
  | s :: rest => decide (first = s.tail m) && m.follows (s.head m) last rest

/-- The walk must be nonempty and end where it starts. -/
def isClosed : List (Step faces) → Bool
  | [] => false
  | s :: rest => m.follows (s.head m) (s.tail m) rest

theorem isClosed_iff (walk : List (Step faces)) :
    m.isClosed walk = true ↔ walk ≠ [] ∧ ∃ cell, m.follows cell cell walk = true := by
  cases walk with
  | nil => simp [isClosed]
  | cons s rest => simp [isClosed, follows]

/-- Accumulate the normalized stored gradients with traversal signs. -/
def circulation (walk : List (Step faces)) : ℚ :=
  (walk.map fun s => s.signed (m.face s.face).normalizedGradient).sum

/-- Count the positive face weight at every traversal. -/
def walkWeight (walk : List (Step faces)) : ℚ :=
  (walk.map fun s => (m.face s.face).weight).sum

/-- Check a strict lower witness against the same normalized face table. -/
def checkLower (t : ℚ) (walk : List (Step faces)) : Bool :=
  decide (0 ≤ t) && m.isClosed walk &&
    !(within (m.circulation walk) (t * m.walkWeight walk))

theorem checkLower_iff (t : ℚ) (walk : List (Step faces)) :
    m.checkLower t walk = true ↔
      0 ≤ t ∧ m.isClosed walk = true ∧ t * m.walkWeight walk < |m.circulation walk| := by
  simp [checkLower, Bool.eq_false_iff, within_iff, and_assoc]

private theorem walkWeight_nonneg (walk : List (Step faces)) : 0 ≤ m.walkWeight walk := by
  induction walk with
  | nil => simp [walkWeight]
  | cons s rest ih =>
    exact add_nonneg (m.face s.face).weight_pos.le ih

theorem walkWeight_pos {walk : List (Step faces)} (closed : m.isClosed walk = true) :
    0 < m.walkWeight walk := by
  cases walk with
  | nil => simp [isClosed] at closed
  | cons s rest =>
    exact add_pos_of_pos_of_nonneg (m.face s.face).weight_pos (m.walkWeight_nonneg rest)

/-- The intermediate pressure cancels when a step and its continuation are joined.
The triangle inequality then bounds the sum of their residuals. -/
private theorem follows_bound (t : ℚ) (p : Fin cells → ℚ)
    (bounds : ∀ f, |(m.face f).residual p| ≤ t * (m.face f).weight)
    {first last : Fin cells} {walk : List (Step faces)}
    (valid : m.follows first last walk = true) :
    |m.circulation walk - (p last - p first)| ≤ t * m.walkWeight walk := by
  induction walk generalizing first with
  | nil =>
    have same : first = last := by simpa [follows] using valid
    subst first
    simp [circulation, walkWeight]
  | cons s rest ih =>
    simp only [follows, Bool.and_eq_true, decide_eq_true_eq] at valid
    rcases valid with ⟨rfl, valid⟩
    have step : |s.signed (m.face s.face).normalizedGradient - (p (s.head m) - p (s.tail m))| ≤
        t * (m.face s.face).weight := by
      rw [← s.signed_pressureDifference m p, ← s.signed_sub, s.abs_signed]
      exact bounds s.face
    have split :
        s.signed (m.face s.face).normalizedGradient + m.circulation rest -
            (p last - p (s.tail m)) =
          (s.signed (m.face s.face).normalizedGradient - (p (s.head m) - p (s.tail m))) +
            (m.circulation rest - (p last - p (s.head m))) := by
      abel
    change |s.signed (m.face s.face).normalizedGradient + m.circulation rest -
        (p last - p (s.tail m))| ≤ t * ((m.face s.face).weight + m.walkWeight rest)
    rw [split, mul_add]
    exact (abs_add_le _ _).trans (add_le_add step (ih valid))

/-- Every nonempty closed walk gives a lower bound on any common face bound. -/
theorem circulation_div_walkWeight_le {t : ℚ} {p : Fin cells → ℚ} {walk : List (Step faces)}
    (bounded : m.Bounded t p) (closed : m.isClosed walk = true) :
    |m.circulation walk| / m.walkWeight walk ≤ t := by
  obtain ⟨_, first, valid⟩ := (m.isClosed_iff walk).1 closed
  have bounds f := (div_le_iff₀ (m.face f).weight_pos).1 (bounded.2 f)
  apply (div_le_iff₀ (m.walkWeight_pos closed)).2
  simpa using m.follows_bound t p bounds valid

/-- An accepted lower witness rules out every rational pressure at the checked bound. -/
theorem checkLower_sound {t : ℚ} {walk : List (Step faces)}
    (accepted : m.checkLower t walk = true) (p : Fin cells → ℚ) : ¬ m.Bounded t p := by
  obtain ⟨_, closed, violation⟩ := (m.checkLower_iff t walk).1 accepted
  have strict := (lt_div_iff₀ (m.walkWeight_pos closed)).2 violation
  exact fun bounded => strict.not_ge (m.circulation_div_walkWeight_le bounded closed)

private theorem follows_append {first middle last : Fin cells}
    {before after : List (Step faces)} (left : m.follows first middle before = true)
    (right : m.follows middle last after = true) :
    m.follows first last (before ++ after) = true := by
  induction before generalizing first with
  | nil =>
    have same : first = middle := by simpa [follows] using left
    subst first
    exact right
  | cons s rest ih =>
    simp only [follows, Bool.and_eq_true, decide_eq_true_eq] at left
    simp [follows, left.1, ih left.2]

private theorem follows_reverse {first last : Fin cells} {walk : List (Step faces)}
    (valid : m.follows first last walk = true) :
    m.follows last first (reverseWalk walk) = true := by
  induction walk generalizing first with
  | nil => simpa [reverseWalk, follows, eq_comm] using valid
  | cons s rest ih =>
    simp only [follows, Bool.and_eq_true, decide_eq_true_eq] at valid
    rcases valid with ⟨rfl, valid⟩
    rw [reverseWalk_cons]
    apply m.follows_append (ih valid)
    simp [follows]

private theorem isClosed_reverse_of_isClosed {walk : List (Step faces)}
    (closed : m.isClosed walk = true) : m.isClosed (reverseWalk walk) = true := by
  obtain ⟨nonempty, first, valid⟩ := (m.isClosed_iff walk).1 closed
  exact (m.isClosed_iff _).2 ⟨by simpa [reverseWalk] using nonempty, first, m.follows_reverse valid⟩

theorem isClosed_reverse (walk : List (Step faces)) :
    m.isClosed (reverseWalk walk) = m.isClosed walk := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro closed
    simpa using m.isClosed_reverse_of_isClosed closed
  · exact m.isClosed_reverse_of_isClosed

theorem walkWeight_reverse (walk : List (Step faces)) :
    m.walkWeight (reverseWalk walk) = m.walkWeight walk := by
  simp [walkWeight, reverseWalk, List.map_map, Function.comp_def, List.sum_reverse]

theorem circulation_reverse (walk : List (Step faces)) :
    m.circulation (reverseWalk walk) = -(m.circulation walk) := by
  induction walk with
  | nil => simp [reverseWalk, circulation]
  | cons s rest ih =>
    simp only [reverseWalk_cons, circulation, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Step.reverse_face, Step.signed_reverse]
      at ih ⊢
    rw [ih, neg_add_rev]

/-- Reversal preserves the weight, flips the circulation, and preserves acceptance. -/
theorem checkLower_reverse (t : ℚ) (walk : List (Step faces)) :
    m.checkLower t (reverseWalk walk) = m.checkLower t walk := by
  apply Bool.eq_iff_iff.mpr
  simp [checkLower_iff, isClosed_reverse, walkWeight_reverse, circulation_reverse]

end Model

namespace Square

/-- A cycle whose exact circulation survives the cancellation of the first two words. -/
def model : Model 4 4 where
  face f := ⟨f, f + 1, ![(2 : ℚ) ^ 53, -(2 : ℚ) ^ 53, 1, 0] f, 1, 1, by decide, by decide⟩

def pressure : Fin 4 → ℚ := ![0, 2 ^ 53 - 1 / 4, -1 / 2, 1 / 4]

def walk : List (Step 4) := [⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩]

theorem checkUpper_at_quarter : model.checkUpper (1 / 4) pressure = true := by decide +kernel

theorem checkLower_iff (t : ℚ) : model.checkLower t walk = true ↔ 0 ≤ t ∧ t < 1 / 4 := by
  have closed : model.isClosed walk = true := by decide +kernel
  have weight : model.walkWeight walk = 4 := by decide +kernel
  have circulation : model.circulation walk = 1 := by decide +kernel
  rw [Model.checkLower_iff, closed, weight, circulation, abs_one,
    ← lt_div_iff₀ (by decide : (0 : ℚ) < 4)]
  simp

end Square

namespace JoinedSquares

/-- Two squares sharing face 3, with the faces in the host fixture's stored orientations. -/
def model : Model 6 7 where
  face f := ⟨![0, 0, 1, 1, 2, 3, 4] f, ![1, 3, 2, 4, 5, 4, 5] f,
    ![0, -1, 1, (2 : ℚ) ^ 53, -(2 : ℚ) ^ 53, (2 : ℚ) ^ 53, -(2 : ℚ) ^ 54] f,
    1, 1, by decide, by decide⟩

def left : List (Step 7) := [⟨0, true⟩, ⟨3, true⟩, ⟨5, false⟩, ⟨1, false⟩]

def right : List (Step 7) := [⟨2, true⟩, ⟨4, true⟩, ⟨6, false⟩, ⟨3, false⟩]

def perimeter : List (Step 7) :=
  [⟨0, true⟩, ⟨2, true⟩, ⟨4, true⟩, ⟨6, false⟩, ⟨5, false⟩, ⟨1, false⟩]

def pressure : Fin 6 → ℚ := ![0, -1 / 3, 1 / 3, -2 / 3, 2 ^ 53 - 1 / 3, -(2 : ℚ) ^ 53]

theorem plaquettes_rejected_at_quarter :
    model.checkLower (1 / 4) left = false ∧ model.checkLower (1 / 4) right = false := by
  decide +kernel

theorem perimeter_checkLower_iff (t : ℚ) :
    model.checkLower t perimeter = true ↔ 0 ≤ t ∧ t < 1 / 3 := by
  have closed : model.isClosed perimeter = true := by decide +kernel
  have weight : model.walkWeight perimeter = 6 := by decide +kernel
  have circulation : |model.circulation perimeter| = 2 := by decide +kernel
  have fraction : (2 : ℚ) / 6 = 1 / 3 := by decide +kernel
  rw [Model.checkLower_iff, closed, weight, circulation,
    ← lt_div_iff₀ (by decide : (0 : ℚ) < 6), fraction]
  simp

theorem checkUpper_at_third : model.checkUpper (1 / 3) pressure = true := by
  decide +kernel

end JoinedSquares

end Navier.Semantics.PressureGradientCertificate

/--
info: 'Navier.Semantics.PressureGradientCertificate.Model.checkUpper_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.Semantics.PressureGradientCertificate.Model.checkUpper_iff

/--
info: 'Navier.Semantics.PressureGradientCertificate.Model.checkLower_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.Semantics.PressureGradientCertificate.Model.checkLower_sound

/--
info: 'Navier.Semantics.PressureGradientCertificate.Square.checkUpper_at_quarter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.Semantics.PressureGradientCertificate.Square.checkUpper_at_quarter

/--
info: 'Navier.Semantics.PressureGradientCertificate.Square.checkLower_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.Semantics.PressureGradientCertificate.Square.checkLower_iff

/--
info: 'Navier.Semantics.PressureGradientCertificate.Model.checkLower_reverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.Semantics.PressureGradientCertificate.Model.checkLower_reverse
