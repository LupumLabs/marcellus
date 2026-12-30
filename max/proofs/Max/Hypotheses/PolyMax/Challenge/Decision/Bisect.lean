import Mathlib.Data.Nat.Basic

/-! # Last true threshold in a bounded interval

An interval of width zero costs no queries. Each query discards
at least half the remaining width.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Decision

set_option autoImplicit false

def lastTrue (test : ℕ → Bool) (lo width : ℕ) : ℕ :=
  if width = 0 then lo else
    let step := (width + 1) / 2
    if test (lo + step) then lastTrue test (lo + step) (width - step)
    else lastTrue test lo (step - 1)
termination_by width
decreasing_by all_goals omega

theorem lastTrue_eq {test : ℕ → Bool} {m lo width : ℕ}
    (spec : ∀ k, test k = true ↔ k ≤ m) (a : lo ≤ m) (b : m ≤ lo + width) :
    lastTrue test lo width = m := by
  induction width using Nat.strong_induction_on generalizing lo with
  | h w ih =>
    rw [lastTrue]
    split
    · omega
    dsimp only
    split
    · rename_i ok
      exact ih _ (by omega) ((spec _).mp ok) (by omega)
    rename_i no
    have := mt (spec _).mpr no
    exact ih _ (by omega) a (by omega)

end Max.Hypotheses.PolyMax.Challenge.Decision
