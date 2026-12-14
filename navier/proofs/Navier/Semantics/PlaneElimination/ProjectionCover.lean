import Mathlib.Data.Complex.Basic
import Navier.Semantics.PlaneElimination.Eliminant

/-! # Closed interval covers of an eliminant's roots

A split covers the shared endpoint. A discarded interval needs absence of roots
on its closed extent. The ordinate can lie in an extension of the ordered field
used for the cover. -/

open Polynomial Set
open scoped Polynomial.Bivariate

namespace Navier.Semantics.PlaneElimination

/-- The retained intervals for one input interval and one root predicate.
The checked discard premise covers both endpoints of its panel. -/
inductive IntervalRootCover {A : Type*} [LinearOrder A] (root : A → Prop) :
    A → A → List (A × A) → Prop
  | retain {a b : A} (ordered : a ≤ b) : IntervalRootCover root a b [(a, b)]
  | discard {a b : A} (ordered : a ≤ b) (rootFree : ∀ x ∈ Icc a b, ¬root x) :
      IntervalRootCover root a b []
  | split {a m b : A} {left right : List (A × A)}
      (lower : IntervalRootCover root a m left) (upper : IntervalRootCover root m b right) :
      IntervalRootCover root a b (left ++ right)

/-- Every root in the input interval lies in a retained panel. -/
theorem IntervalRootCover.mem_of_root {A : Type*} [LinearOrder A] {root : A → Prop}
    {a b x : A} {kept : List (A × A)} (cover : IntervalRootCover root a b kept)
    (hx : x ∈ Icc a b) (hr : root x) :
    ∃ panel ∈ kept, x ∈ Icc panel.1 panel.2 := by
  induction cover with
  | @retain a b _ => exact ⟨(a, b), by simp, hx⟩
  | discard _ rootFree => exact (rootFree x hx hr).elim
  | @split a m b left right lower upper ihLower ihUpper =>
    rcases le_total x m with lo | hi
    · obtain ⟨panel, member, inside⟩ := ihLower ⟨hx.1, lo⟩
      exact ⟨panel, List.mem_append_left _ member, inside⟩
    · obtain ⟨panel, member, inside⟩ := ihUpper ⟨hi, hx.2⟩
      exact ⟨panel, List.mem_append_right _ member, inside⟩

/-- Root exclusion in the ordered coordinate field covers common zeros with
ordinates in any algebra admitting the indicated injective map. -/
theorem Eliminant.mem_horizontal_cover {R A B : Type*} [CommRing R] [CommRing A] [LinearOrder A]
    [CommRing B] [Algebra R A] [Algebra R B] {p q : R[X][Y]} {r : R[X]}
    (certificate : Eliminant p q r) (includeLeft : A →ₐ[R] B)
    (injective : Function.Injective includeLeft)
    {a b s : A} {η : B} {kept : List (A × A)}
    (cover : IntervalRootCover (fun x : A => aeval x r = 0) a b kept)
    (hs : s ∈ Icc a b) (hp : p.aevalAeval (includeLeft s) η = 0)
    (hq : q.aevalAeval (includeLeft s) η = 0) :
    ∃ panel ∈ kept, s ∈ Icc panel.1 panel.2 := by
  apply cover.mem_of_root hs
  have hz := certificate.aeval_eq_zero hp hq
  rw [aeval_algHom_apply] at hz
  exact injective (hz.trans (map_zero includeLeft).symm)

/-- Pointwise tests on the two open halves can miss a root at the join. -/
theorem open_panel_gap :
    (∀ x ∈ Ioo (-1 : ℝ) 0 ∪ Ioo 0 1, (X : ℤ[X]).aeval x ≠ 0) ∧
    ∃ x ∈ Icc (-1 : ℝ) 1, (X : ℤ[X]).aeval x = 0 := by
  constructor
  · intro x hx
    rw [aeval_X]
    rcases hx with lower | upper
    · exact lower.2.ne
    · exact upper.1.ne'
  · exact ⟨0, by norm_num, aeval_X 0⟩

/-- A real-plane exclusion can discard a real abscissa with a complex ordinate. -/
theorem complex_ordinate_control :
    let p : ℤ[X][Y] := Y ^ 2 + 1
    let q : ℤ[X][Y] := C X
    Eliminant p q X ∧ commonZeros p q ℝ = ∅ ∧ (0, Complex.I) ∈ commonZeros p q ℂ := by
  dsimp only
  refine ⟨⟨X_ne_zero, 0, 1, by simp⟩, eq_empty_iff_forall_notMem.2 ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨hp, _⟩
    simp only [map_add, map_pow, map_one, aevalAeval_Y] at hp
    nlinarith only [hp, sq_nonneg y]
  · constructor
    · simp only [map_add, map_pow, map_one, aevalAeval_Y, Complex.I_sq, neg_add_cancel]
    · simp only [aevalAeval_C, aeval_X]

end Navier.Semantics.PlaneElimination

/-- info: 'Navier.Semantics.PlaneElimination.Eliminant.mem_horizontal_cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.Eliminant.mem_horizontal_cover
