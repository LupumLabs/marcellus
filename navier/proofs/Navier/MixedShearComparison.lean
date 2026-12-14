import Navier.MixedShearReturn

/-!
# replacing the rational channel by a quadratic one

Both responses have unit boundary at physical site one. All sums here start
at physical site two. The difference has zero boundary flux at both ends.
-/

namespace Navier.MixedShearReturn

open Filter Topology QuadraticShearReturn

noncomputable section

variable {s c r : ℝ} {f g z : ℕ → ℝ}

private theorem exterior_mass (s : ℝ) (i : ℕ) : s + 4 ≤ mass s (i + 1) := by
  unfold mass
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

private theorem quadratic_floor (s : ℝ) (hc : 0 < c) (i : ℕ) :
    (s + 5) / c ≤ mass (s + 1) (i + 1) / c := by
  apply div_le_div_of_nonneg_right _ hc.le
  linarith [exterior_mass (s + 1) i]

/-- The missing reciprocal in the quadratic diagonal has a uniform bound on the exterior. -/
theorem rational_gap (hs : 0 < s) (hc : 0 < c) (i : ℕ) :
    0 < rationalDiagonal s c i - mass (s + 1) (i + 1) / c ∧
      rationalDiagonal s c i - mass (s + 1) (i + 1) / c ≤ 1 / (c * (s + 3)) := by
  have hm : s + 3 ≤ mass s (i + 1) - 1 := by linarith [exterior_mass s i]
  have hp : 0 < mass s (i + 1) - 1 := (by positivity : 0 < s + 3).trans_le hm
  have he : rationalDiagonal s c i - mass (s + 1) (i + 1) / c =
      1 / (c * (mass s (i + 1) - 1)) := by
    rw [rationalDiagonal, show mass (s + 1) (i + 1) = mass s (i + 1) + 1 by unfold mass; ring]
    field_simp
    ring
  rw [he]
  exact ⟨by positivity, one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left hm hc.le)⟩

/-- Complete the square in the difference `x` and the perturbation `δ * w`. -/
private theorem young_drop {a b d δ : ℝ} (ha : 0 < a) (hd : a ≤ d)
    (hδ : 0 < δ) (hb : δ ≤ a * b) (x w : ℝ) :
    a * x ^ 2 ≤ a * (b ^ 2 * w ^ 2) + 2 * ((d * x + δ * w) * x) := by
  apply le_of_mul_le_mul_left _ ha
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hb 2) (sq_nonneg w),
    sq_nonneg (a * x + δ * w), mul_le_mul_of_nonneg_right hd (show 0 ≤ a * x ^ 2 by positivity)]

theorem Arm.summable_comparison (h : Arm s c r f g) (hs : 0 < s) (hc : 0 < c)
    (hz : Test (s + 1) c z) :
    Summable fun i => (W s g (i + 1) - z (i + 1)) ^ 2 := by
  have sw := (summable_nat_add_iff 1).mpr (h.summable_W hs)
  have sz := (summable_nat_add_iff 1).mpr
    (summable_sq_of_lower_bound (by positivity) (quadratic_floor s hc) (v := z) hz)
  refine .of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) ((sw.add sz).mul_left 2)
  linarith only [sq_nonneg (W s g (i + 1) + z (i + 1))]

/-- The relative squared error depends only on the diagonal gap and the quadratic floor. -/
theorem Arm.comparison_relative (h : Arm s c r f g) (hs : 0 < s) (hc : 0 < c)
    (hz : Test (s + 1) c z) :
    (∑' i, (W s g (i + 1) - z (i + 1)) ^ 2) ≤
      (1 / ((s + 3) * (s + 5))) ^ 2 * ∑' i, W s g (i + 1) ^ 2 := by
  let a := (s + 5) / c
  let b := 1 / ((s + 3) * (s + 5))
  let x := W s g - z
  have ha : 0 < a := by unfold a; positivity
  have hw := h.rational_response hs hc
  have step (i : ℕ) : a * x (i + 1) ^ 2 ≤
      a * (b ^ 2 * W s g (i + 1) ^ 2) + 2 * (flux x i - flux x (i + 1)) := by
    obtain ⟨hp, hb⟩ := rational_gap hs hc i
    have hab : 1 / (c * (s + 3)) = a * b := by unfold a b; field_simp
    refine (young_drop ha (quadratic_floor s hc i) hp (hb.trans_eq hab)
      (x (i + 1)) (W s g (i + 1))).trans_eq ?_
    simp only [flux, x, Pi.sub_apply]
    rw [hw.2.1 i, hz.2.1 i]
    ring
  have sw := (summable_nat_add_iff 1).mpr (h.summable_W hs)
  have sx : Summable fun i => x (i + 1) ^ 2 := h.summable_comparison hs hc hz
  have hx : Tendsto x atTop (𝓝 0) := by
    have ht := hw.2.2.sub hz.2.2
    rw [sub_zero] at ht
    exact ht
  have hf : Tendsto (flux x) atTop (𝓝 0) := by
    have ht := hx.mul (hx.comp (tendsto_add_atTop_nat 1))
    rw [zero_mul] at ht
    exact ht
  have h0 : flux x 0 = 0 := by simp [flux, x, hw.1, hz.1]
  have ht := (tendsto_const_nhds (x := flux x 0)).sub hf
  have hlim := ((sw.hasSum.mul_left (b ^ 2)).mul_left a).tendsto_sum_nat.add (ht.const_mul 2)
  rw [h0, sub_zero, mul_zero, add_zero] at hlim
  apply le_of_mul_le_mul_left _ ha
  refine le_of_tendsto_of_tendsto' (sx.hasSum.mul_left a).tendsto_sum_nat hlim fun n => ?_
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub', h0]
    using Finset.sum_le_sum (s := Finset.range n) (fun i _ => step i)

/-- The rational diagonal shares the quadratic lower bound, so the exterior
norm estimate can use `s + 5` in place of the report's `s + 4`. -/
theorem Arm.exterior_W_bound (h : Arm s c r f g) (hs : 0 < s) (hc : 0 < c) :
    (∑' i, W s g (i + 1) ^ 2) ≤ (c / (s + 5)) ^ 2 := by
  have hd (i : ℕ) : (s + 5) / c ≤ rationalDiagonal s c i :=
    (quadratic_floor s hc i).trans (sub_pos.mp (rational_gap hs hc i).1).le
  have hd' : 0 < (s + 5) / c := by positivity
  have hw := h.rational_response hs hc
  have hp := positive_of_lower_bound hd' hd hw
  have h1 : (s + 5) / c * W s g 1 ≤ 1 := by
    have he := hw.2.1 0
    rw [hw.1] at he
    exact (mul_le_mul_of_nonneg_right (hd 0) (hp 1).le).trans
      ((le_add_of_nonneg_right (hp 2).le).trans_eq he.symm)
  have sw := (summable_nat_add_iff 1).mpr (h.summable_W hs)
  have hb := hasSum_le (fun i => mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _))
    (sw.hasSum.mul_left ((s + 5) / c)) (weighted_energy_of_lower_bound hd' hd hw)
  have ht := (mul_le_mul_of_nonneg_left hb hd'.le).trans h1
  field_simp at ht ⊢
  linarith only [ht]

/-- Explicit squared error for the quadratic replacement, with no terminal cut. -/
theorem Arm.comparison_explicit (h : Arm s c r f g) (hs : 0 < s) (hc : 0 < c)
    (hz : Test (s + 1) c z) :
    (∑' i, (W s g (i + 1) - z (i + 1)) ^ 2) ≤
      (c / ((s + 3) * (s + 5) ^ 2)) ^ 2 := by
  refine (h.comparison_relative hs hc hz).trans
    ((mul_le_mul_of_nonneg_left (h.exterior_W_bound hs hc) (sq_nonneg _)).trans_eq ?_)
  field_simp

end

end Navier.MixedShearReturn

/-- info: 'Navier.MixedShearReturn.Arm.comparison_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.MixedShearReturn.Arm.comparison_relative

/-- info: 'Navier.MixedShearReturn.Arm.comparison_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.MixedShearReturn.Arm.comparison_explicit
