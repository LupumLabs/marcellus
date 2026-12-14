import Navier.CyclicTail.Direct

/-! The four cyclic representatives for the corrected cube-five form. -/

namespace Navier.CyclicTail.Lattice.Five

set_option autoImplicit false

abbrev Key := Wave × Fin 3
abbrev Sector := Fin 3 → Bool

def representative (σ : Sector) : Prop :=
  σ = ![false, false, false] ∨ σ = ![false, false, true] ∨
  σ = ![false, true, true] ∨ σ = ![true, true, true]

def inCore (k : Wave) : Prop :=
  (∀ i, 0 ≤ k i) ∧ tail k ∧ ¬outsideCube 5 k

def valid (σ : Sector) (u : Key) : Prop :=
  inCore u.1 ∧ ∀ i, u.1 i = 0 →
    (u.1 (i - 1) + (if u.2 = i then 1 else 0) + (if σ i then 1 else 0)) % 2 = 0

def mult (k : Wave) : ℕ := ∏ i, if k i = 0 then 1 else 2

noncomputable section

def q : ℝ := 311547 / 1000000
def t : ℝ := 16 / 125

def impulse (u : Key) : Lattice := lp.single 2 u.1 (EuclideanSpace.single u.2 1)

def coeff (u v : Key) : ℝ :=
  (max (mult u.1) (mult v.1) : ℕ) * Direct.entry 5 q t (impulse u) (impulse v)

def Positive (σ : Sector) : Prop :=
  ∀ (S : Finset Key), (∀ u ∈ S, valid σ u) → ∀ x : Key → ℝ,
    0 ≤ ∑ u ∈ S, ∑ v ∈ S, coeff u v * x u * x v

end

end Navier.CyclicTail.Lattice.Five
