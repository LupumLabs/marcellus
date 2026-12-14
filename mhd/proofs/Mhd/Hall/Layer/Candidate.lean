import Mhd.Hall.Layer.Norm

/-! Transfer a layered endpoint enclosure to the stored candidate. -/

namespace Mhd.HallLayer

open HallAdjoint (dot)
open HallAdjoint.Periodic (cartesian pair)
open HallMidpoint NativeHallGuide

/-- The represented endpoint `u` has a line residual bound `r`. The candidate
`w` may differ from `u` by `s` in every component at every site. -/
theorem candidate_bound {n ny nz : ℕ} {u v w : Density (Site n ny nz)} {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : densityL2 (u - v) ^ 2 ≤ 4 * (ny : ℝ) * nz * r ^ 2)
    (hd : ∀ i, |(w i).1 - (u i).1| ≤ s ∧ |(w i).2.1 - (u i).2.1| ≤ s ∧
      |(w i).2.2 - (u i).2.2| ≤ s) :
    densityL2 (w - v) ≤ 2 * Real.sqrt ((ny : ℝ) * nz) * r +
      Real.sqrt (3 * (n : ℝ) * ny * nz) * s := by
  let m : Grid (Site n ny nz) := ⟨cartesian n ny nz, (1, 1, 1), by norm_num⟩
  have ht := HallGuideCovariance.nativeSize_add_le m (u - v) (w - u)
  rw [add_comm (u - v), sub_add_sub_cancel] at ht
  simp only [nativeSize_eq_densityL2, m, Grid.volume, one_mul, Real.sqrt_one] at ht
  refine ht.trans (add_le_add ?_ ?_)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    exact h.trans_eq (by ring)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [densityL2_sq, pair, mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ ∑ _i : Site n ny nz, (s ^ 2 + s ^ 2 + s ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        obtain ⟨hx, hy, hz⟩ := hd i
        have bound {a : ℝ} (ha : |a| ≤ s) : a ^ 2 ≤ s ^ 2 :=
          sq_le_sq.mpr (ha.trans (le_abs_self _))
        simp only [dot, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, ← sq]
        exact add_le_add (add_le_add (bound hx) (bound hy)) (bound hz)
      _ = _ := by simp [Site]; ring

end Mhd.HallLayer
