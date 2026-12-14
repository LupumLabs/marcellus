import Max.Heat.HarmonicLiftAnnulus
import Max.Heat.HarmonicLiftReset

/-!
# Width two at the last possible saving

From the fourth height of a triangular plateau, rejection rules out
every width above two. At width one the fresh subtree alone is too
expensive. At width two the exterior must fit within its exact price.
-/

namespace Max.HarmonicLiftReset

open TreeLies HarmonicLiftRoot HarmonicLiftDensity HarmonicLiftOutsideShift HarmonicLiftAnnulus

set_option autoImplicit false

variable {n r t k : ℕ}

/-- A fixed positive width saving at least one question from the
root-two budget, counting the guessed digits and the checkpoint. -/
def Saving (n t : ℕ) : Prop :=
  ∃ r k, 1 ≤ r ∧ r ≤ n ∧ Opening n r t k ∧ r+1+k ≤ 2*n + 3*t - 4

theorem Saving.game (saving : Saving n t) : Game n t (2*n + 3*t - 4) := by
  obtain ⟨_,_,_,_,win,room⟩ := saving
  exact win.game.pad room

private theorem enough (offset : capacity (shift n+3) + 4 ≤ n)
    (boundary : t + shift n + 4 = n) : 3 ≤ t := by
  have := tall_enough (shift n)
  unfold threshold at this
  omega

private theorem subtree (offset : capacity (shift n+3) + 4 ≤ n)
    (boundary : t + shift n + 4 = n) (pos : 1 ≤ r) (le : r ≤ 2) :
    cost (n-r) t = 2*(n-r) + 3*t - 3 := by
  have := enough offset boundary
  have shift_le : shift n ≤ shift (n-r) := (shift_iff (by omega : 4 ≤ n-r)).mpr (by omega)
  exact price (by omega) (by omega)

/-- The fresh subtree at width two costs the entire continuation budget. -/
theorem inside_price (offset : capacity (shift n+3) + 4 ≤ n)
    (boundary : t + shift n + 4 = n) : cost (n-2) t = 2*n + 3*t - 7 := by
  rw [subtree offset boundary (by decide) le_rfl]
  omega

/-- Both width and continuation budget are forced. -/
theorem width_two (offset : capacity (shift n+3) + 4 ≤ n)
    (boundary : t + shift n + 4 = n) (pos : 1 ≤ r) (fit : r ≤ n)
    (win : Opening n r t k) (room : r+1+k ≤ 2*n + 3*t - 4) :
    r = 2 ∧ k = 2*n + 3*t - 7 := by
  have := enough offset boundary
  obtain ⟨no,yes⟩ := (opening_iff fit (by omega)).mp win
  have lower := plateau (t := t-1) offset (by omega) (by omega)
  have rejected := cost_le.mpr no
  have le : r ≤ 2 := by omega
  have accepted := cost_le.mpr (yes.inside fit)
  rw [subtree offset boundary pos le] at accepted
  omega

/-- Rejection must save exactly one at the previous allowance.
Acceptance has to absorb the exterior for no additional questions. -/
theorem saving_iff (offset : capacity (shift n+3) + 4 ≤ n)
    (boundary : t + shift n + 4 = n) :
    Saving n t ↔ cost n (t-1) = 2*n + 3*t - 7 ∧ Accepted n 2 t (2*n + 3*t - 7) := by
  have := enough offset boundary
  constructor
  · rintro ⟨r,k,pos,fit,win,room⟩
    obtain ⟨rfl,rfl⟩ := width_two offset boundary pos fit win room
    obtain ⟨no,yes⟩ := (opening_iff fit (by omega)).mp win
    have lower := plateau (t := t-1) offset (by omega) (by omega)
    exact ⟨le_antisymm (cost_le.mpr no) (by omega), yes⟩
  rintro ⟨no,yes⟩
  have fit : 2 ≤ n := by omega
  exact ⟨2,_,by decide,fit,(opening_iff fit (by omega)).mpr ⟨cost_le.mp no.le,yes⟩,by omega⟩

theorem fourteen : Saving 14 8 ↔ cost 14 7 = 45 ∧ Accepted 14 2 8 45 := by
  have test (d : ℕ) := shift_iff (d := d) (by decide : 4 ≤ 14)
  have low := (test 2).mpr (by decide)
  have high := mt (test 3).mp (by decide)
  have eq : shift 14 = 2 := by omega
  exact saving_iff (n := 14) (t := 8) (by rw [eq]; decide) (by omega)

end Max.HarmonicLiftReset
