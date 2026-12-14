import Max.Heat.HarmonicLiftParity
import Max.Heat.UnrestrictedParity

/-!
# Recovering an arbitrary pool of distinct harmonic ladders

The empty pool is possible. A divider can read the pool size modulo two
by testing the empty prefix. Two-edge probes accept at most one ladder.
-/

namespace Max.HarmonicLiftPools

open HarmonicLiftBatches HarmonicLiftFeedback HarmonicLiftExterior HarmonicLiftRobust
open ParityProbes RobustProbes

set_option autoImplicit false

private theorem nonempty (n : ℕ) : (words n).Nonempty :=
  Finset.card_pos.mp (by rw [words_card]; exact Nat.pow_pos (by decide))

theorem exact_budget {Q : Type*} {ask : Q → Word → Prop} {n : ℕ}
    (model : Represented ask n) (selects : Selects ask n) (k u t : ℕ) :
    Batch (parity ask) (unrestricted (words n)) k u t ↔ 2^n * high u t + low u t ≤ k := by
  rw [← words_card]
  refine ⟨laminar_lower (HarmonicLiftParity.laminar model) (nonempty n), fun h => ?_⟩
  obtain ⟨p, all⟩ := selects [] (by simp)
  exact unrestricted_upper (singletons selects) p
    (fun _ x hx => (all x (mem_words.mp hx)).mpr rfl)
    (by unfold high low; omega) (by unfold high low; omega) h

theorem fixed_port (n k u t : ℕ) :
    Batch (parity twoEdge) (unrestricted (words n)) k u t ↔ 2^n * (u + 2*t + 1) ≤ k := by
  rw [← words_card]
  refine ⟨singleton_lower (twoEdge_unique n) (nonempty n), fun h => ?_⟩
  obtain ⟨x, hx⟩ := nonempty n
  obtain ⟨p, _⟩ := twoEdge_singletons n x hx
  exact unrestricted_upper (l := 0) (twoEdge_singletons n) p
    (fun zero => (Nat.lt_irrefl _ zero).elim) (Nat.zero_le _) rfl h

theorem mixed_drives (n k u t : ℕ) :
    Batch (parity mixed) (unrestricted (words n)) k u t ↔ 2^n * high u t + low u t ≤ k :=
  exact_budget (fun ⟨a, b, c⟩ => .inl ⟨a, b, c, fun _ _ => Iff.rfl⟩) (mixed_selects n) k u t

theorem free_ports (n k u t : ℕ) :
    Batch (parity Lift) (unrestricted (words n)) k u t ↔ 2^n * high u t + low u t ≤ k :=
  exact_budget (divider_drive n) (divider_selects n) k u t

theorem bounded_ports (n k u t : ℕ) :
    Batch (parity (bounded n)) (unrestricted (words n)) k u t ↔
      2^n * high u t + low u t ≤ k :=
  exact_budget (fun d => divider_drive n d.val) (bounded_selects n) k u t

/-- Even the empty word must be distinguished from an empty pool. -/
theorem zero_digits (k u t : ℕ) :
    Batch (parity mixed) (unrestricted (words 0)) k u t ↔ u + 2*t + 1 ≤ k := by
  rw [mixed_drives, pow_zero, Nat.one_mul]
  unfold high low
  omega

/-- Four possible ladders, one hidden error. -/
theorem four_ladders (k : ℕ) (r : Fin 2) :
    (Batch (parity twoEdge) (pools ↑(words 2) r) k 0 1 ↔ 7 ≤ k) ∧
    (Batch (parity (bounded 2)) (unrestricted (words 2)) k 0 1 ↔ 9 ≤ k) ∧
    (Batch (parity twoEdge) (unrestricted (words 2)) k 0 1 ↔ 12 ≤ k) := by
  rw [HarmonicLiftParity.fixed_port, bounded_ports, fixed_port]
  simp [high, low]

end Max.HarmonicLiftPools
