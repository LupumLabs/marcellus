import Max.Hypotheses.PolyMax.Parabola.Arc
import Max.Hypotheses.PolyMax.Projective.Level.Rolle
import Max.Hypotheses.PolyMax.Projective.Level.Shared
import Mathlib.Data.Nat.Choose.Bounds

/-! # Nondegenerate equilibria off the plane are counted by the turns

The quartic of an equilibrium off the plane of the parabola has the three rows
and no cubic coefficient. A turn is a quartic with the three rows that has a
tangent direction with unit drift of the third moment and zero cubic
coefficient. `free_bound` counts the equilibria off the plane whose quartic
shares no root with its Cauchy transform: at most twice a polynomial in the
number of charges plus twice the number of turns without shared root.
`nondegenerate_bound` is the case of the nondegenerate equilibria, whose
quartics share no root and by `not_turn` are not turns. With at most four sign
changes of the charges no quartic of an equilibrium off the plane shares a root,
and `outside_bound` counts all equilibria off the plane.
-/

namespace Max.Hypotheses.PolyMax.Parabola

open Electrostatics Polynomial Set
open scoped Classical

set_option autoImplicit false
noncomputable section

open Challenge Projective Projective.Moments

variable {n : ℕ} {t c : Fin (n+1) → ℝ} {x : Space}

/-- The quartics with the three rows that share no root with their Cauchy transform
and are turns. -/
def turns (t c : Fin (n+1) → ℝ) : Set ℝ[X] :=
  {Q ∈ Phase.rows t c (3/2) 2 3 | Level.Free t c (3/2) Q ∧ Level.Turn t c (3/2) 1 Q}

/-- For increasing parameters and nonzero charges with at most four sign changes, the
quartic of an equilibrium off the plane shares no root with its Cauchy transform. -/
theorem free_of_changes (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (few : Level.changes c ≤ 4)
    (h : x ∈ outside t c) : Level.Free t c (3/2) (quartic x) :=
  Level.free_of_changes ht nz (quartic_mem_level h).1 few

/-- The quartic of a nondegenerate equilibrium off the plane is not a turn. -/
theorem not_turn (h : x ∈ outside t c)
    (nd : HasNondegenerateHessianAt (potential c (site ∘ t)) x) :
    ¬Level.Turn t c (3/2) 1 (quartic x) := by
  rintro ⟨P,tan,one,zero⟩
  refine tangent_cubic h nd tan ?_ zero
  rintro rfl
  simp [Level.drift] at one

/-- For n+1 nonzero charges at increasing parameters, the equilibria off the plane
whose quartic shares no root with its Cauchy transform number at most
2 C(v,2) (1 + (n+1) n^2 + 2 C(w,2)) plus twice the number of turns without shared
root. Here v and w are half the number of sign changes, rounded up and down. -/
theorem free_bound (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) :
    {x ∈ outside t c | Level.Free t c (3/2) (quartic x)}.encard ≤
      2 * ((((Level.changes c + 1)/2).choose 2 *
        (1 + (n+1)*n^2 + 2*(budget c).choose 2) : ℕ) + (turns t c).encard) := by
  have sub : physical t c ∩ {Q | Level.Free t c (3/2) Q} ⊆
      {Q ∈ Phase.rows t c (3/2) (1+1) (2*1+1) | Level.Free t c (3/2) Q ∧ Q.coeff (2*1+1) = 0} :=
    fun Q h => ⟨h.1.1,h.2,h.1.2.1⟩
  exact (count t c {Q | Level.Free t c (3/2) Q}).le.trans (mul_le_mul_right
    ((Set.encard_le_encard sub).trans (Level.turn_bound ht nz (by norm_num) 1 0)) _)

private theorem crude (c : Fin (n+1) → ℝ) :
    ((Level.changes c + 1)/2).choose 2 * (1 + (n+1)*n^2 + 2*(budget c).choose 2) ≤
      (n+1)^5 := by
  have small : Level.changes c ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  have left : ((Level.changes c + 1)/2).choose 2 ≤ (n+1)^2 :=
    (Nat.choose_le_pow _ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  have right : (budget c).choose 2 ≤ n^2 :=
    (Nat.choose_le_pow _ 2).trans (Nat.pow_le_pow_left (by rw [Level.budget_eq]; omega) 2)
  calc
    _ ≤ (n+1)^2 * (n+1)^3 := Nat.mul_le_mul left (by nlinarith)
    _ = (n+1)^5 := by ring

/-- For n+1 nonzero charges at increasing parameters, the nondegenerate equilibria off
the plane number at most 2 (n+1)^5 plus twice the number of turns without shared
root. -/
theorem nondegenerate_bound (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) :
    {x | x ∈ outside t c ∧ HasNondegenerateHessianAt (potential c (site ∘ t)) x}.encard ≤
      2 * (((n+1)^5 : ℕ) + (turns t c).encard) := by
  have sub : {x | x ∈ outside t c ∧ HasNondegenerateHessianAt (potential c (site ∘ t)) x} ⊆
      {x ∈ outside t c | Level.Free t c (3/2) (quartic x)} := fun x h => ⟨h.1,free h.1 h.2⟩
  refine (Set.encard_le_encard sub).trans ((free_bound ht nz).trans ?_)
  exact mul_le_mul_right (add_le_add (Nat.cast_le.mpr (crude c)) le_rfl) _

/-- For n+1 nonzero charges at increasing parameters with at most four sign changes,
the equilibria off the plane number at most 2 (3 + (n+1) n^2) plus twice the number
of turns without shared root. -/
theorem outside_bound (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (few : Level.changes c ≤ 4) :
    (outside t c).encard ≤ 2 * ((3 + (n+1)*n^2 : ℕ) + (turns t c).encard) := by
  have all : outside t c ⊆ {x ∈ outside t c | Level.Free t c (3/2) (quartic x)} :=
    fun x h => ⟨h,free_of_changes ht nz few h⟩
  have left : ((Level.changes c + 1)/2).choose 2 ≤ 1 :=
    Nat.choose_le_choose 2 (show (Level.changes c + 1)/2 ≤ 2 by omega)
  have right : (budget c).choose 2 ≤ 1 :=
    Nat.choose_le_choose 2 (show budget c ≤ 2 by rw [Level.budget_eq]; omega)
  have const : ((Level.changes c + 1)/2).choose 2 * (1 + (n+1)*n^2 + 2*(budget c).choose 2) ≤
      3 + (n+1)*n^2 :=
    (Nat.mul_le_mul left (show 1 + (n+1)*n^2 + 2*(budget c).choose 2 ≤ 3 + (n+1)*n^2 by
      omega)).trans (one_mul _).le
  refine (Set.encard_le_encard all).trans ((free_bound ht nz).trans ?_)
  exact mul_le_mul_right (add_le_add (Nat.cast_le.mpr const) le_rfl) _

end
end Max.Hypotheses.PolyMax.Parabola
