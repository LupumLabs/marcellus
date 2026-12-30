import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Valuation
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Upper

/-! # Lower bound and determinant contradiction

At depth s with s log p greater than one, divisibility by p^(s w) gives log
absolute value at least w on every nonzero integer. For a full determinant the
gain is at least 199/600 of N K L when L is at least 200. This contradicts the
ordinary branch's strict upper bound at the scheduled parameters.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Lower

open Pullback Character Schedule Envelope LogBounds Valuation
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

variable {p s w n K L B : ℕ} {d : ℤ} {γ c : Triple}

theorem size (hd : d ≠ 0) (h : (p : ℤ) ^ w ∣ d) : p ^ w ≤ d.natAbs := by
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr hd)
  simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h

theorem logarithm (S : RealLogSpec) (hp : 0 < p) (hs : 1 < (s : ℝ) * S.L p)
    (hd : d ≠ 0) (h : (p : ℤ) ^ (s * w) ∣ d) :
    (w : ℝ) ≤ S.L d.natAbs := by
  have hlog := S.monoOn_pos (Nat.cast_pos.mpr (Nat.pow_pos hp : 0 < p ^ (s * w)))
    (Nat.cast_le.mpr (size hd h))
  rw [Nat.cast_pow, S.map_pow (Nat.cast_pos.mpr hp), Nat.cast_mul] at hlog
  linarith only [hlog, mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg w)]

theorem gain_le (K : ℕ) (hL : 200 ≤ L) :
    199 * jetRowCount K L * K * L ≤ 600 * gain K L := by
  have h : 6 * gain K L = jetRowCount K L * (2 * K + 1) * (L - 1) :=
    ((jet_degree_spectrum_closed_forms K L).2.2.1 (by omega)).2.2
  have h₁ : 199 * L ≤ 200 * (L - 1) := by omega
  have h₂ := Nat.mul_le_mul_left (jetRowCount K L * K) h₁
  calc
    _ ≤ jetRowCount K L * K * (200 * (L - 1)) := by linarith only [h₂]
    _ ≤ 100 * (jetRowCount K L * (2 * K + 1) * (L - 1)) := by
      linarith only [Nat.zero_le (jetRowCount K L * (L - 1))]
    _ = _ := by rw [← h]; ring

theorem gain_lower (K : ℕ) (hL : 200 ≤ L) :
    (199 / 600 : ℝ) * jetRowCount K L * K * L ≤ gain K L := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (gain_le K hL)
  push_cast at h
  linarith

variable [hp : Fact p.Prime]

theorem determinant_bound (S : RealLogSpec) (hs : 0 < s) (even : p = 2 → 3 ≤ s)
    (hL : 200 ≤ L) (hg : ∀ i, (p : ℤ) ^ s ∣ γ i - 1) (hc : ¬(p : ℤ) ∣ c 2)
    (hV : (p : ℤ) ^ (s * (order L * L - 1)) ∣ difference γ c)
    {e : Selection L} (he : determinant c γ e ≠ 0) :
    (199 / 600 : ℝ) * jetRowCount (order L) L * order L * L ≤
      S.L (determinant c γ e).natAbs :=
  (gain_lower _ hL).trans (logarithm S hp.out.pos (depth_log S hp.out.two_le hs even) he
    (Valuation.integer hs hg hc hV (fun j => (e j).val)))

/-- With high valuation, every square minor on the prescribed grid vanishes. -/
theorem vanishes (S : RealLogSpec) (hs : 0 < s) (even : p = 2 → 3 ≤ s)
    (hn : 20 ≤ n) (hb : 0 < B) (ceil : S.L (2 * B) ≤ n)
    (hg : ∀ i, 0 < γ i) (prod : S.L (product γ) ≤ 26)
    (principal : ∀ i, (p : ℤ) ^ s ∣ γ i - 1) (hc : ¬(p : ℤ) ∣ c 2)
    (h : vecInfNorm c ≤ B)
    (hV : (p : ℤ) ^ (s * (order (100 * n) * (100 * n) - 1)) ∣ difference γ c)
    (e : Selection (100 * n)) : determinant c γ e = 0 := by
  by_contra he
  have lower := determinant_bound S hs even (by omega) principal hc hV he
  have upper := Upper.strict S hn hb ceil hg prod h he
  dsimp only at upper
  linarith only [upper, lower, show (0 : ℝ) ≤
    jetRowCount (order (100 * n)) (100 * n) * (order (100 * n) : ℝ) * ↑(100 * n : ℕ)
    by positivity]

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Lower
