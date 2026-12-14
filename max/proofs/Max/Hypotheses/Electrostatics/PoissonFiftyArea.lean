import Max.Hypotheses.Electrostatics.MotzkinGram

/-! # Probability area on the unit sphere through degree six

All even moments have a common denominator of 105. The harmonic
interpretation of this table is proved in `PoissonFifty`.
-/

namespace Max.Hypotheses.Electrostatics.Motzkin.PoissonFifty

open TwoShell Matrix

set_option autoImplicit false
noncomputable section

def areaNumerator : Exponent → ℕ
  | (0, 0, 0) => 105
  | (2, 0, 0) | (0, 2, 0) | (0, 0, 2) => 35
  | (4, 0, 0) | (0, 4, 0) | (0, 0, 4) => 21
  | (2, 2, 0) | (2, 0, 2) | (0, 2, 2) => 7
  | (6, 0, 0) | (0, 6, 0) | (0, 0, 6) => 15
  | (4, 2, 0) | (4, 0, 2) | (2, 4, 0) | (2, 0, 4) | (0, 4, 2) | (0, 2, 4) => 3
  | (2, 2, 2) => 1
  | _ => 0

def area (e : Exponent) : ℝ := (areaNumerator e : ℝ) / 105

def areaGram : Matrix Index Index ℝ := of fun i j => area (basis i + basis j)

theorem area_radius (e : Exponent) (h : e.1 + e.2.1 + e.2.2 ≤ 4) :
    area (e + (2, 0, 0)) + area (e + (0, 2, 0)) + area (e + (0, 0, 2)) = area e := by
  have check : ∀ a b c : Fin 5, a.val + b.val + c.val ≤ 4 →
      areaNumerator (a.val + 2, b.val, c.val) + areaNumerator (a.val, b.val + 2, c.val) +
      areaNumerator (a.val, b.val, c.val + 2) = areaNumerator (a.val, b.val, c.val) := by decide
  rcases e with ⟨a, b, c⟩
  change a + b + c ≤ 4 at h
  unfold area
  rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add]
  exact congrArg (fun n : ℕ => (n : ℝ) / 105)
    (check ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ h)

end
end Max.Hypotheses.Electrostatics.Motzkin.PoissonFifty
