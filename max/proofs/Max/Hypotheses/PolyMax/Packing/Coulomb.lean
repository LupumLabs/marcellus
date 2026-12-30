import Max.Hypotheses.PolyMax.Packing.Coulomb.Reduction
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Conditional packing bounds for positive Coulomb equilibria

Assume `LocalBound p q C`, the local radius-squared estimate. Then
`Selection.weighted_le` and `Selection.quadratic` bound the global sum of
squared normalized radii. Here we estimate the part of the sum coming
from equilibria whose nearest-site distance is at most D/√T.
-/

namespace Max.Hypotheses.PolyMax.Packing

open Finset

set_option autoImplicit false
noncomputable section

private theorem exists_split {T : ℝ} (ht : 1 ≤ T) :
    ∃ J : ℕ, (J:ℝ) * (1 / (4*T)) + 4 / scale J ≤
      (Real.log T / Real.log 2 + 6) / (4*T) := by
  have tp := zero_lt_one.trans_le ht
  obtain ⟨j, lo, hi⟩ := exists_mem_Ico_zpow tp (by norm_num : (1:ℝ) < 2)
  change scale j ≤ T at lo
  change T < scale (j+1) at hi
  have zero : 0 ≤ j := by
    have e := scale_mono.lt_iff_lt.mp ((show scale 0 ≤ T by simpa [scale] using ht).trans_lt hi)
    omega
  have size : (j : ℝ) ≤ Real.log T / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), ← Real.log_zpow]
    exact Real.log_le_log (scale_pos j) lo
  let J := j.toNat + 4
  have val : (J:ℤ) = j + 4 := by omega
  have bound : (J:ℝ) ≤ Real.log T / Real.log 2 + 4 := by
    have e : (J:ℝ) = (j:ℝ) + 4 := by exact_mod_cast val
    linarith
  have big : 8*T ≤ scale J := by
    rw [val, show j+4 = j+1+1+1+1 by omega, scale_succ, scale_succ, scale_succ]
    linarith
  refine ⟨J, ?_⟩
  calc
    _ ≤ (Real.log T / Real.log 2 + 4) * (1 / (4*T)) + 4 / (8*T) :=
      add_le_add (mul_le_mul_of_nonneg_right bound (by positivity))
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) big)
    _ = _ := by ring

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {Z : Finset Space} {r : Space → ℝ} {C T : ℝ}

/-- For sufficiently large T, a sharper estimate on a subfamily with
nearest-site distance at most D/√T.
Here C includes the dependence on site count of the local packing law. -/
theorem Selection.thin_le (sel : Selection p q Z r) (pos : ∀ i, 0 < q i)
    (b : LocalBound p q C) (ht : 1 ≤ T)
    (thin : ∀ x ∈ Z, ∃ i, T * dist x (p i) ^ 2 ≤ lengthSq p q x) :
    ∑ x ∈ Z, r x ^ 2 / lengthSq p q x ≤
      160 * C * ((n:ℝ) - 1) * (Real.log T / Real.log 2 + 6) / T := by
  have tp := zero_lt_one.trans_le ht
  have hu : 0 ≤ 1 / (4*T) := by positivity
  obtain ⟨S, net⟩ := exists_net (sites p)
  obtain ⟨A, center, far, cost⟩ := sel.reduce pos b net hu (by
    intro x hx a g
    obtain ⟨i, hi⟩ := thin x hx
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    have hs := scale_pos a.1
    have d := pow_le_pow_left₀ (by positivity) (g.low i) 2
    linarith only [mul_le_mul_of_nonneg_left d tp.le, hi])
  obtain ⟨J, good⟩ := exists_split ht
  have hc := b.nonneg
  have hP : 1 ≤ ((sites p).card : ℝ) := by exact_mod_cast card_pos.mpr (sites_nonempty p)
  have bound := net.sum_capped_le (sites_nonempty p) A center far hu J
  have card : ((sites p).card : ℝ) ≤ n := by exact_mod_cast sites_card p
  have hj := scale_pos J
  refine cost.trans ?_
  calc
    _ ≤ 64 * C * (10 * ((n:ℝ) - 1) * ((Real.log T / Real.log 2 + 6) / (4*T))) := by
      refine mul_le_mul_of_nonneg_left (bound.trans ?_) (by positivity)
      exact mul_le_mul (by linarith) good (by positivity) (by linarith)
    _ = _ := by ring

end
end Max.Hypotheses.PolyMax.Packing
