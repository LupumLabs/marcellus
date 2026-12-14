import Max.Heat.HarmonicLiftRobust
import Max.Heat.ParityProbes

/-!
# Pools of distinct harmonic ladders

One reading is the parity of the lift bits across the pool. Errors and
erasures apply to these pooled bits. A known parity of the pool size
suffices to reuse any robust singleton batch unchanged.
-/

namespace Max.HarmonicLiftParity

open HarmonicLiftBatches HarmonicLiftFeedback HarmonicLiftExterior HarmonicLiftRobust
open ParityProbes RobustProbes

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n m : ℕ}

theorem laminar (model : Represented ask n) : Laminar ask ↑(words n) := by
  have full := tree [] n (ask := ask) (by simpa using model)
  rw [extensions_nil, ← words_eq] at full
  obtain ⟨f, sub, size, lam⟩ := tree_leaves full
  have eq := Finset.eq_of_subset_of_card_le (Finset.coe_subset.mp sub)
    (by rw [size, words_card])
  rwa [← eq]

theorem twoEdge_laminar (n : ℕ) : Laminar twoEdge ↑(words n) := by
  intro p q x hx y hy _ _ px py qx _ _
  exact (twoEdge_unique n p ⟨hx, px⟩ ⟨hy, py⟩) ▸ qx

theorem corrects_iff_singleton (lam : Laminar ask ↑(words n)) (r : Fin 2) {k u t : ℕ}
    (q : Fin k → Q) :
    Corrects (parity ask) q (pools ↑(words n) r) u t ↔ Corrects ask q {w | w.length = n} u t := by
  rw [corrects_iff, pools_iff lam.compatible, words_eq, corrects_iff]

theorem prescribed_size (lam : Laminar ask ↑(words n)) (pos : 0 < m) (small : m < 2^n)
    (k u t : ℕ) :
    Batch (parity ask) (fixed (words n) m) k u t ↔ Batch ask {w | w.length = n} k u t := by
  apply exists_congr
  intro q
  rw [corrects_iff, fixed_iff lam.compatible pos (by rwa [words_card]), words_eq, corrects_iff]

private theorem transfer (lam : Laminar ask ↑(words n)) (r : Fin 2) (k u t : ℕ) :
    Batch (parity ask) (pools ↑(words n) r) k u t ↔ Batch ask {w | w.length = n} k u t :=
  exists_congr (corrects_iff_singleton lam r)

theorem fixed_port (n k u t : ℕ) (r : Fin 2) :
    Batch (parity twoEdge) (pools ↑(words n) r) k u t ↔
      n = 0 ∨ (2^n - 1) * high u t + low u t ≤ k :=
  (transfer (twoEdge_laminar n) r k u t).trans (HarmonicLiftRobust.fixed_port n k u t)

theorem mixed_drives (n k u t : ℕ) (r : Fin 2) :
    Batch (parity mixed) (pools ↑(words n) r) k u t ↔
      n = 0 ∨ (2^n - 1) * high u t + low u t ≤ k := by
  rw [transfer _ r, HarmonicLiftRobust.mixed_drives]
  exact laminar (fun ⟨a, b, c⟩ => .inl ⟨a, b, c, fun _ _ => Iff.rfl⟩)

theorem free_ports (n k u t : ℕ) (r : Fin 2) :
    Batch (parity Lift) (pools ↑(words n) r) k u t ↔
      n = 0 ∨ (2^n - 1) * high u t + low u t ≤ k :=
  (transfer (laminar (divider_drive n)) r k u t).trans (HarmonicLiftRobust.free_ports n k u t)

theorem bounded_ports (n k u t : ℕ) (r : Fin 2) :
    Batch (parity (bounded n)) (pools ↑(words n) r) k u t ↔
      n = 0 ∨ (2^n - 1) * high u t + low u t ≤ k :=
  (transfer (laminar (fun d => divider_drive n d.val)) r k u t).trans
    (HarmonicLiftRobust.bounded_ports n k u t)

end Max.HarmonicLiftParity
