import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic

/-! The loopless atomic transfer model for refundable directed reserves. -/

namespace Max.DirectedRedistribution

open scoped BigOperators

set_option autoImplicit false

universe u

/-- A firing spends its full outgoing degree and transfers the declared amounts atomically. -/
structure Network (V : Type u) where
  amount : V → V → ℕ
  loopless : ∀ v, amount v v = 0

namespace Network

variable {V : Type u}

/-- The reserve shares the inventory and must be restored at the destination. -/
def inventory (x reserve : V → ℕ) (v : V) : ℤ :=
  (x v : ℤ) + reserve v

theorem inventory_nonnegative (x reserve : V → ℕ) (v : V) :
    0 ≤ inventory x reserve v :=
  add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

variable [Fintype V]

def degree (G : Network V) (v : V) : ℕ :=
  ∑ w, G.amount v w

/-- Firing `v` subtracts column `v`. -/
def laplacian (G : Network V) (z : V → ℤ) (v : V) : ℤ :=
  (G.degree v : ℤ) * z v - ∑ u, (G.amount u v : ℤ) * z u

def Equivalent (G : Network V) (x y : V → ℕ) : Prop :=
  ∃ z : V → ℤ, G.laplacian z = fun v => (x v : ℤ) - y v

variable [DecidableEq V]

def displacement (G : Network V) (v w : V) : ℤ :=
  (G.amount v w : ℤ) - if w = v then (G.degree v : ℤ) else 0

def step (G : Network V) (s : V → ℤ) (v : V) : V → ℤ :=
  s + G.displacement v

@[simp] theorem step_self (G : Network V) (s : V → ℤ) (v : V) :
    G.step s v v = s v - G.degree v := by
  simp [step, displacement, G.loopless, sub_eq_add_neg]

theorem step_other (G : Network V) (s : V → ℤ) {v w : V} (h : w ≠ v) :
    G.step s v w = s w + G.amount v w := by
  simp [step, displacement, h]

/-- Check the full outgoing degree before each firing. -/
def Legal (G : Network V) (s : V → ℤ) : List V → Prop
  | [] => True
  | v :: word => (G.degree v : ℤ) ≤ s v ∧ G.Legal (G.step s v) word

def run (G : Network V) (s : V → ℤ) : List V → (V → ℤ)
  | [] => s
  | v :: word => G.run (G.step s v) word

def Reachable (G : Network V) (s t : V → ℤ) : Prop :=
  ∃ word, G.Legal s word ∧ G.run s word = t

def Universal (G : Network V) (reserve : V → ℕ) : Prop :=
  ∀ x y, G.Equivalent x y → G.Reachable (inventory x reserve) (inventory y reserve)

theorem step_nonnegative (G : Network V) (s : V → ℤ) (nonnegative : ∀ v, 0 ≤ s v)
    (v : V) : (G.degree v : ℤ) ≤ s v ↔ ∀ w, 0 ≤ G.step s v w := by
  constructor
  · intro enabled w
    by_cases h : w = v
    · subst w
      simpa using enabled
    · rw [G.step_other s h]
      exact add_nonneg (nonnegative w) (Int.natCast_nonneg _)
  · intro after
    simpa using after v

@[simp] theorem run_append (G : Network V) (s : V → ℤ) (first rest : List V) :
    G.run s (first ++ rest) = G.run (G.run s first) rest := by
  induction first generalizing s with
  | nil => rfl
  | cons v first ih => simp [run, ih]

theorem legal_append (G : Network V) (s : V → ℤ) (first rest : List V) :
    G.Legal s (first ++ rest) ↔ G.Legal s first ∧ G.Legal (G.run s first) rest := by
  induction first generalizing s with
  | nil => simp [Legal, run]
  | cons v first ih => simp [Legal, run, ih, and_assoc]

theorem run_nonnegative (G : Network V) (s : V → ℤ) (word : List V)
    (nonnegative : ∀ v, 0 ≤ s v) (legal : G.Legal s word) : ∀ v, 0 ≤ G.run s word v := by
  induction word generalizing s with
  | nil => exact nonnegative
  | cons v word ih =>
    exact ih _ ((G.step_nonnegative s nonnegative v).mp legal.1) legal.2

end Network

end Max.DirectedRedistribution
