import Navier.CyclicTail.HarmonicWeight
import Navier.CyclicTail.WeightedReturn
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-! From enclosures on the velocity pairs g(±j e₁) = ±cⱼ e₂ to a
uniform bound on the low block of the inverse. -/

namespace Navier.CyclicTail.Lattice

open ContinuousLinearMap

set_option autoImplicit false

noncomputable section

structure Envelope (W : ℕ → ℝ) : Prop where
  zero : W 0 = 1
  mono : Monotone W
  submul : ∀ i j, W (i + j) ≤ W i * W j

namespace Envelope

theorem geometric {q : ℝ} (hq : 1 ≤ q) : Envelope (fun j => q ^ j) where
  zero := pow_zero _
  mono := fun _ _ ij => pow_le_pow_right₀ hq ij
  submul := fun _ _ => (pow_add _ _ _).le

theorem exponential {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Envelope (fun j => Real.exp (ρ * j)) where
  zero := by simp
  mono := fun _ _ ij => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast ij) hρ)
  submul := fun i j => by simp [mul_add, Real.exp_add]

/-- The scale u allows a smaller first step while preserving the power. -/
theorem algebraic {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    Envelope (fun j => (1 + u * j) ^ a) where
  zero := by simp
  mono := by
    intro i j ij
    exact Real.rpow_le_rpow (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast ij) hu) _) ha
  submul := by
    intro i j
    rw [← Real.mul_rpow (by positivity) (by positivity), Nat.cast_add]
    apply Real.rpow_le_rpow (by positivity) _ ha
    linarith only [mul_nonneg (show 0 ≤ u * i by positivity) (show 0 ≤ u * j by positivity)]

variable {W : ℕ → ℝ} (h : Envelope W)

/-- A bounded diagonal suffices even when W itself is unbounded. -/
def capped (W : ℕ → ℝ) (m R t : ℕ) : ℝ :=
  W (min (t - m) (R + 1 - m))

include h

theorem one_le (j : ℕ) : 1 ≤ W j := h.zero ▸ h.mono (Nat.zero_le j)

theorem ratio (m R : ℕ) {a b j : ℕ} (hab : a ≤ b + j) :
    capped W m R a ≤ W j * capped W m R b := by
  unfold capped
  exact (h.mono (show min (a - m) (R + 1 - m) ≤ j + min (b - m) (R + 1 - m) by omega)).trans
    (h.submul _ _)

theorem profile (m R : ℕ) :
    DirectionalProfile (capped W m R) m (W 1 - 1) (W (R + 1 - m)) where
  one_le := fun _ => h.one_le _
  le_cap := fun _ => h.mono (min_le_right _ _)
  flat := fun t ht => by simp [capped, Nat.sub_eq_zero_of_le ht, h.zero]
  forward := fun t => by rw [add_sub_cancel]; exact h.ratio m R le_rfl
  reverse := fun t => by rw [add_sub_cancel]; exact h.ratio m R (by omega)

private theorem jump (m R : ℕ) (i : Fin 3) (j : ℕ) (k : Wave) (s : Bool) :
    capped W m R (k i).natAbs ≤ W j * capped W m R (jumpInput j s k i).natAbs := by
  apply h.ratio
  by_cases hi : i = 0 <;> cases s <;> simp [jumpInput, sign, hi] <;> omega

/-- A summable majorant can include slack for coefficient uncertainty.
The sum defining E converges in operator norm. The solve radius is N+1. -/
theorem harmonic_return {N m : ℕ} (hm : 3 ≤ m) (hN : m ≤ N + 1)
    (c budget : ℕ → ℝ) {η C : ℝ}
    (hb : ∀ j, 2 * |c j| * (1 / 3 + (j : ℝ) / 9) * W j ≤ budget j)
    (hs : Summable budget) (cap : ∑' j, budget j ≤ η)
    (ha : 3 * (W 1 - 1) / ((m : ℝ) - 1) + η < 16 / 25)
    (hC : 0 ≤ C) (hc : 3 * (3 / 2 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * C ^ 2) :
    let α := 3 * (W 1 - 1) / ((m : ℝ) - 1) + η
    let E := ∑' j, harmonic j (c j)
    HasSum (fun j => harmonic j (c j)) E ∧
    LowReturnBound E (N + 1) (3 * (C + α) / (W (N + 2 - m) * (16 / 25 - α)) ^ 2) := by
  intro α E
  have caps := (Summable.of_nonneg_of_le (fun j => by
    have := h.one_le j
    positivity) hb hs).hasSum
  have hE : HasSum (fun j => harmonic j (c j)) E :=
    (harmonic_series_summable c W h.one_le caps.summable).hasSum
  have norm : ‖E‖ ≤ η := by
    refine le_trans (hE.norm_le_of_bounded hs.hasSum ?_) cap
    intro j
    exact (harmonic_norm j (c j)).trans
      ((le_mul_of_one_le_right (by positivity) (h.one_le j)).trans (hb j))
  let d := h.profile m (N + 1)
  refine ⟨hE, d.return_block hm hN ?_ E norm ?_ ha hC hc⟩
  · intro t ht
    exact congrArg W (min_eq_right (show N + 1 + 1 - m ≤ t - m by omega))
  · intro i x
    have b := harmonic_series_weighted c W (d.T i) (fun k => capped W m (N + 1) (k i).natAbs)
      (fun _ => d.pos _) (d.T_apply i) (h.jump m (N + 1) i) hE caps x
    have cost := mul_le_mul_of_nonneg_right ((hasSum_le hb caps hs.hasSum).trans cap)
      (norm_nonneg (d.T i x))
    exact ⟨b.1.trans cost, b.2.trans cost⟩

end Envelope

/-- Width one and a weighted budget of 10⁻³. A rational geometric
minorant makes the final comparison exact. -/
theorem analytic_cube29 (c : ℕ → ℝ)
    (hs : Summable (fun j => 2 * |c j| * (1 / 3 + (j : ℝ) / 9) * Real.exp j))
    (cap : ∑' j, 2 * |c j| * (1 / 3 + (j : ℝ) / 9) * Real.exp j ≤ 1 / 1000) :
    let E := ∑' j, harmonic j (c j)
    HasSum (fun j => harmonic j (c j)) E ∧ LowReturnBound E 29 (1 / 10 ^ 14) := by
  have h := Envelope.geometric (q := 27 / 10) (by norm_num)
  have major (j : ℕ) :
      2 * |c j| * (1 / 3 + (j : ℝ) / 9) * (27 / 10) ^ j ≤
      2 * |c j| * (1 / 3 + (j : ℝ) / 9) * Real.exp j := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_one (j : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) Real.exp_one_gt_d9.le) j
  obtain ⟨sum, block⟩ := h.harmonic_return (N := 28) (m := 10) (C := 13 / 140)
    (by decide) (by decide) c _ major hs cap (by norm_num) (by norm_num) (by norm_num)
  exact ⟨sum, block.mono (by norm_num)⟩

end

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.Envelope.harmonic_return' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Envelope.harmonic_return

/-- info: 'Navier.CyclicTail.Lattice.analytic_cube29' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.analytic_cube29
