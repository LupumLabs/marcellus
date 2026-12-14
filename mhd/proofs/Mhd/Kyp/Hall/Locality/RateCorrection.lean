import Mhd.Kyp.Hall.Locality.FiniteRate
import Mhd.Kyp.Hall.Locality.GapExpansion

/-!
# Three corrections to the sharp quadratic Hall rate

The constant term combines 1/3 from the inverse gap with −1/8 from
the modal budget. The next coefficient combines 1/15 and 247/6272.
The cubic term is unchanged by replacing the sine by its argument.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Real Filter Topology

private theorem correction {x a : ℝ} (hx : 0 < x) (hu : x ≤ 1)
    (h : let r := sin x
         Real.sqrt (147/32) * (gapProfile r - r^4/16) ≤ a ∧
         a ≤ Real.sqrt (147/32) * (gapProfile r + r^4)) :
    let p := 1/x^2 + 5/24 + 9977*x^2/94080 + cubicCoefficient*x^3
    Real.sqrt (147/32) * (p - x^4/4) ≤ a ∧
    a ≤ Real.sqrt (147/32) * (p + 17*x^4/16) := by
  obtain ⟨lo,hi⟩ := inverse_gap_bounds hx hu
  have hs : 0 < sin x := sin_pos_of_pos_of_le_two hx (by linarith)
  have he := sin_gt_sub_cube hx hu
  have lb : x^2 - x^4/2 ≤ sin x^2 := by
    linarith only [sq_nonneg (sin x - x),mul_le_mul_of_nonneg_left he.le hx.le]
  have lc : x^3 - x^4 ≤ sin x^3 := by
    linarith only [mul_nonneg (sub_nonneg.mpr (sin_le hx.le)) (sub_nonneg.mpr
      (pow_le_pow_left₀ hs.le (sin_le hx.le) 2)),
      mul_le_mul_of_nonneg_left he.le (sq_nonneg x), mul_le_mul_of_nonneg_left lb hx.le,
      mul_le_of_le_one_right (pow_pos hx 4).le hu,pow_pos hx 4]
  have e := mul_le_mul_of_nonneg_left lc cubic_bounds.1.le
  have u (n : ℕ) := pow_le_pow_left₀ hs.le (sin_le hx.le) n
  constructor
  · apply le_trans _ h.1
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    unfold gapProfile
    linarith only [lo,lb,u 4,e,mul_le_mul_of_nonneg_right cubic_bounds.2 (pow_pos hx 4).le,
      pow_pos hx 4]
  · apply le_trans h.2
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    unfold gapProfile
    linarith only [hi,u 2,u 4,mul_le_mul_of_nonneg_left (u 3) cubic_bounds.1.le]

/-- A four-term formula with an explicit error interval on every cycle
from eight sites onwards. The length is twice m. -/
theorem rate_correction {m : ℕ} (hm : 4 ≤ m) {rates : Set ℝ}
    (lo : strictRates m ⊆ rates) (hi : rates ⊆ weakRates m) :
    let x := π / (m:ℝ)
    let p := (m:ℝ)^2/π^2 + 5/24 + 9977*x^2/94080 + cubicCoefficient*x^3
    Real.sqrt (147/32) * (p - x^4/4) ≤ sInf rates ∧
    sInf rates ≤ Real.sqrt (147/32) * (p + 17*x^4/16) := by
  have mp : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hu := div_le_one_of_le₀ (pi_le_four.trans mp) hp.le
  have h := correction (by positivity) hu (finite_rate_bounds (by omega : 3 ≤ m) lo hi)
  simpa only [div_pow,one_div,inv_div] using h

/-- The first odd inverse power has a strictly positive coefficient,
including when contrast can be chosen separately at each size. -/
theorem correction_limit (rates : ℕ → Set ℝ)
    (h : ∀ m, 4 ≤ m → strictRates m ⊆ rates m ∧ rates m ⊆ weakRates m) :
    Tendsto (fun m : ℕ => (m:ℝ)^3 *
      (sInf (rates m) - Real.sqrt (147/32) *
        ((m:ℝ)^2/π^2 + 5/24 + 9977*(π/(m:ℝ))^2/94080))) atTop
      (𝓝 (Real.sqrt (147/32) * (cubicCoefficient*π^3))) := by
  let T := Real.sqrt (147/32)
  let L := T * (cubicCoefficient*π^3)
  have hx := tendsto_const_div_atTop_nhds_zero_nat π
  have lo : Tendsto (fun m : ℕ => L - T*π^3/4 * (π/(m:ℝ))) atTop (𝓝 L) := by
    simpa using (hx.const_mul (T*π^3/4)).const_sub L
  have hi : Tendsto (fun m : ℕ => L + T*17*π^3/16 * (π/(m:ℝ))) atTop (𝓝 L) := by
    simpa using (hx.const_mul (T*17*π^3/16)).const_add L
  apply lo.squeeze' hi
  all_goals
    filter_upwards [eventually_ge_atTop 4] with m hm
    obtain ⟨a,b⟩ := rate_correction hm (h m hm).1 (h m hm).2
    have mp : (0:ℝ) < m := by exact_mod_cast show 0 < m by omega
    dsimp only [L,T] at *
  · have c := mul_le_mul_of_nonneg_left a (pow_pos mp 3).le
    field_simp at c ⊢
    linarith only [c]
  · have c := mul_le_mul_of_nonneg_left b (pow_pos mp 3).le
    field_simp at c ⊢
    linarith only [c]

end
end Mhd.Kyp.Hall.Model.Cycle
