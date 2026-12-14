import Mathlib.Data.Nat.Basic

/-! One multiplicity per prefix in a complete binary tree. -/

namespace Max.PrefixDesign

set_option autoImplicit false

/-- The incoming edge counts tests of this prefix, including the empty
prefix at the root. Children are ordered by the next digit. -/
inductive Design : ℕ → Type
  | leaf (weight : ℕ) : Design 0
  | fork {n : ℕ} (weight : ℕ) (left right : Design n) : Design (n+1)

namespace Design

def cost : {n : ℕ} → Design n → ℕ
  | _, leaf w => w
  | _, fork w l r => w + l.cost + r.cost

/-- Minimum number of positive readings for one leaf. -/
def near : {n : ℕ} → Design n → ℕ
  | _, leaf w => w
  | _, fork w l r => w + min l.near r.near

/-- Only the nearest leaves can bind the cross-child distance constraint. -/
def Separated (d : ℕ) : {n : ℕ} → Design n → Prop
  | _, leaf _ => True
  | _, fork _ l r => l.Separated d ∧ r.Separated d ∧ d ≤ l.near + r.near

end Design

end Max.PrefixDesign
