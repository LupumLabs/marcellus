import Navier.CyclicTail.FiveGram

/-! Bound the kernel reduction cache to one batch of rows. -/

namespace Navier.CyclicTail.Lattice.Five

set_option autoImplicit false

def batch (codes : ℕ) (raw : ℕ → ℕ) (n b : ℕ) : Bool :=
  (List.range (min 16 (n - 16*b))).all fun k => checkRow codes raw (16*b + k)

theorem positive_of_batches {σ : Sector} {codes n : ℕ} (raw : ℕ → ℕ)
    (hi : indexing σ codes n = true) (hn : n ≤ 512)
    (batches : ∀ b < (n + 15) / 16, batch codes raw n b = true) : Positive σ := by
  apply positive_of_rows raw hi hn
  intro i h
  have hb := batches (i / 16) (by omega)
  rw [batch, List.all_eq_true] at hb
  simpa only [Nat.div_add_mod] using hb (i % 16) (List.mem_range.mpr (by omega))

end Navier.CyclicTail.Lattice.Five
