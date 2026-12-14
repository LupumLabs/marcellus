import Mathlib.Algebra.BigOperators.Ring.Finset
import Max.Arithmetic.DirectedRedistribution

/-! Translation and canonical endpoint pairs for refundable directed reserves. -/

namespace Max.DirectedRedistribution.Network

open scoped BigOperators

set_option autoImplicit false

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem step_preserves_total (G : Network V) (s : V → ℤ) (v : V) :
    ∑ w, G.step s v w = ∑ w, s w := by
  simp only [step, Pi.add_apply, displacement, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have spent : (∑ w, if w = v then (G.degree v : ℤ) else 0) = G.degree v := by
    simp
  rw [spent, ← Nat.cast_sum, ← degree, sub_self, add_zero]

theorem run_preserves_total (G : Network V) (s : V → ℤ) (word : List V) :
    ∑ w, G.run s word w = ∑ w, s w := by
  induction word generalizing s with
  | nil => rfl
  | cons v word ih => rw [run, ih, G.step_preserves_total]

theorem step_add (G : Network V) (s offset : V → ℤ) (v : V) :
    G.step (s + offset) v = G.step s v + offset :=
  add_right_comm s offset (G.displacement v)

theorem run_add (G : Network V) (s offset : V → ℤ) (word : List V) :
    G.run (s + offset) word = G.run s word + offset := by
  induction word generalizing s with
  | nil => rfl
  | cons v word ih => simp only [run, G.step_add, ih]

theorem legal_add (G : Network V) (s offset : V → ℤ) (word : List V)
    (nonnegative : ∀ v, 0 ≤ offset v) (legal : G.Legal s word) : G.Legal (s + offset) word := by
  induction word generalizing s with
  | nil => trivial
  | cons v word ih =>
    refine ⟨legal.1.trans (le_add_of_nonneg_right (nonnegative v)), ?_⟩
    rw [G.step_add]
    exact ih _ legal.2

theorem reachable_add (G : Network V) {s t : V → ℤ} (reach : G.Reachable s t)
    (offset : V → ℤ) (nonnegative : ∀ v, 0 ≤ offset v) :
    G.Reachable (s + offset) (t + offset) := by
  obtain ⟨word, legal, run⟩ := reach
  exact ⟨word, G.legal_add s offset word nonnegative legal, by rw [G.run_add, run]⟩

theorem reachable_trans (G : Network V) {s t u : V → ℤ}
    (first : G.Reachable s t) (second : G.Reachable t u) : G.Reachable s u := by
  obtain ⟨a, ha, ea⟩ := first
  obtain ⟨b, hb, eb⟩ := second
  exact ⟨a ++ b, (G.legal_append s a b).mpr ⟨ha, ea ▸ hb⟩, by rw [G.run_append, ea, eb]⟩

/-- For each signed lattice difference, the endpoints with disjoint support suffice. -/
theorem universal_iff_canonical (G : Network V) (reserve : V → ℕ) :
    G.Universal reserve ↔ ∀ b : V → ℤ, (∃ z, G.laplacian z = b) →
      G.Reachable (inventory (fun v => (b v).toNat) reserve)
        (inventory (fun v => (-b v).toNat) reserve) := by
  constructor
  · intro universal b ⟨z, hz⟩
    apply universal
    refine ⟨z, hz.trans ?_⟩
    ext v
    change b v = (Int.toNat (b v) : ℤ) - (Int.toNat (-b v) : ℤ)
    omega
  · intro canonical x y ⟨z, hz⟩
    let b : V → ℤ := fun v => (x v : ℤ) - y v
    let offset : V → ℤ := fun v => (min (x v) (y v) : ℕ)
    have nonnegative (v : V) : 0 ≤ offset v := Int.natCast_nonneg _
    have xCanonical : inventory (fun v => (b v).toNat) reserve + offset = inventory x reserve := by
      ext v
      simp only [inventory, Pi.add_apply, b, offset]
      omega
    have yCanonical : inventory (fun v => (-b v).toNat) reserve + offset = inventory y reserve := by
      ext v
      simp only [inventory, Pi.add_apply, b, offset]
      omega
    rw [← xCanonical, ← yCanonical]
    exact G.reachable_add (canonical b ⟨z, hz⟩) offset nonnegative

/-- A nonzero lattice difference whose canonical source is frozen refutes the reserve. -/
theorem not_universal_of_frozen_canonical (G : Network V) (reserve : V → ℕ) (z : V → ℤ)
    (nonzero : G.laplacian z ≠ 0)
    (frozen : ∀ v, inventory (fun w => (G.laplacian z w).toNat) reserve v < G.degree v) :
    ¬ G.Universal reserve := by
  intro universal
  obtain ⟨word, legal, reaches⟩ :=
    (G.universal_iff_canonical reserve).mp universal _ ⟨z, rfl⟩
  cases word with
  | nil =>
    apply nonzero
    ext v
    have atVertex := congrFun reaches v
    simp only [run, inventory] at atVertex
    change G.laplacian z v = 0
    omega
  | cons v word =>
    exact (not_le_of_gt (frozen v)) legal.1

end Max.DirectedRedistribution.Network
