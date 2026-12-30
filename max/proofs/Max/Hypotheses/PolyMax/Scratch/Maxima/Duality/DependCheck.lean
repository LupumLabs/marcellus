import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Order.Basic

/-! # A finite integer check for a proposed S1 violation

The input consists of at most ten strengths and sites, two indices for the
marked negative sites and two observation points. A candidate also supplies
its two vectors of positive, integral source distances. All computations use
integers, including the two sets of five moment equations. There is no bound
on the magnitude of the integers. The equivalence to the geometric question
is proved independently of this checker, in the following modules.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependCheck

set_option autoImplicit false

abbrev Point := ℤ × ℤ

/-- Gradient, followed by the xx, xy, yy entries of the symmetric moment. -/
abbrev Moments := Point × ℤ × ℤ × ℤ

variable {n : ℕ}

/-- The number n includes the two marks. -/
structure Data (n : ℕ) where
  p : Fin n → Point
  q : Fin n → ℤ
  k : Fin n
  l : Fin n
  x : Point
  y : Point
  r : Fin n → ℤ
  s : Fin n → ℤ

def cross (z w : Point) : ℤ := z.1 * w.2 - z.2 * w.1

def rangeSq (z : Point) : ℤ := z.1 ^ 2 + z.2 ^ 2

def distances (p : Fin n → Point) (x : Point) (r : Fin n → ℤ) : Prop :=
  ∀ i, 0 < r i ∧ r i ^ 2 = rangeSq (p i - x)

instance (p : Fin n → Point) (x : Point) (r : Fin n → ℤ) :
    Decidable (distances p x r) := by unfold distances; infer_instance

/-- Denominator of the full moment vector. -/
def denominator (r : Fin n → ℤ) : ℤ := ∏ j, r j ^ 5

/-- Product with the current label omitted. -/
def without (r : Fin n → ℤ) (i : Fin n) : ℤ := ∏ j ∈ Finset.univ.erase i, r j ^ 5

/-- A single column after clearing the common denominator. -/
def column (z : Point) (r w : ℤ) : Moments :=
  ((w * r ^ 2 * z.1, w * r ^ 2 * z.2), w * z.1 ^ 2, w * z.1 * z.2, w * z.2 ^ 2)

def target (D : ℤ) : Moments := ((0, 0), -D, 0, -D)

def equations (p : Fin n → Point) (q : Fin n → ℤ) (x : Point) (r : Fin n → ℤ) : Prop :=
  (∑ i, column (p i - x) (r i) (q i * without r i)) = target (denominator r)

instance (p : Fin n → Point) (q : Fin n → ℤ) (x : Point) (r : Fin n → ℤ) :
    Decidable (equations p q x r) := by unfold equations; infer_instance

/-- Sign, incidence, metric and moment checks for a single proposed violation. -/
def passes (d : Data n) : Prop :=
  n ≤ 10 ∧ (∀ i j, d.p i = d.p j → i = j) ∧ d.k ≠ d.l ∧
  d.q d.k < 0 ∧ d.q d.l < 0 ∧ (∀ i, i ≠ d.k → i ≠ d.l → 0 < d.q i) ∧
  cross (d.p d.l - d.p d.k) (d.x - d.p d.k) *
    cross (d.p d.l - d.p d.k) (d.y - d.p d.k) < 0 ∧
  distances d.p d.x d.r ∧ distances d.p d.y d.s ∧
  equations d.p d.q d.x d.r ∧ equations d.p d.q d.y d.s

instance (d : Data n) : Decidable (passes d) := by unfold passes; infer_instance

def check (d : Data n) : Bool := decide (passes d)

theorem check_iff (d : Data n) : check d = true ↔ passes d := decide_eq_true_iff

/-- The open universal rejection statement. The check is finite at each input. -/
def Rejects : Prop := ∀ {n : ℕ} (d : Data n), check d = false

end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependCheck
