import Max.Hypotheses.PolyMax.Conditioned.Perturbation.Near

/-! # Exponential counts require doubly exponentially small neighborhoods -/

namespace Max.Hypotheses.PolyMax.Conditioned.Perturbation

open Electrostatics MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

open Filter

private theorem linear {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * n ≤ Real.exp (a*n) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*c/a^2))]
    with n h
  have low := (div_le_iff₀ (by positivity : 0 < a^2)).mp h
  calc
    _ ≤ (a*n/2)^2 := by nlinarith [mul_le_mul_of_nonneg_right low (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    _ ≤ (Real.exp (a*n/2))^2 :=
      pow_le_pow_left₀ (by positivity) ((le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp _)) _
    _ = _ := by rw [sq,← Real.exp_add,add_halves]

private theorem budget_small {ε δ : ℝ} (pos : 0 < δ) (gap : 3*δ < ε) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let b := ⌊Real.exp (δ*n)⌋₊
      C*n*(Nat.clog 2 n+(3*b+b)+1)^3 ≤ ⌊Real.exp (ε*n)⌋₊ := by
  filter_upwards [linear pos 1,linear (sub_pos.mpr gap) (C * 216),eventually_gt_atTop 0]
    with n small low hn
  intro b
  rw [one_mul] at small
  have nb : n ≤ b := Nat.le_floor small
  have log : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have size : Nat.clog 2 n+(3*b+b)+1 ≤ 6*b := by omega
  refine (Nat.mul_le_mul_left (C*n) (Nat.pow_le_pow_left size 3)).trans (Nat.le_floor ?_)
  push_cast
  calc
    _ = (C*216*(n:ℝ)) * (b:ℝ)^3 := by ring
    _ ≤ Real.exp ((ε-3*δ)*n) * Real.exp (δ*n)^3 :=
      mul_le_mul low (pow_le_pow_left₀ (by positivity)
        (Nat.floor_le (Real.exp_pos _).le) _) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add]; push_cast; congr 1; ring

/-- Even at radius 2^(-exp(δ n)), a count above exp(ε n) costs
doubly exponentially small probability, for every δ below ε/3. -/
theorem rare {ε δ : ℝ} (pos : 0 < δ) (gap : 3*δ < ε) :
    ∀ᶠ n : ℕ in atTop,
      let b := ⌊Real.exp (δ*n)⌋₊
      ∀ (p : Fin n → Space), (∀ i, ‖p i‖ ≤ 1) →
      ∀ q : Fin n → ℝ, (∀ i, q i ≠ 0) →
      law p b {z | (⌊Real.exp (ε*n)⌋₊ : ℕ∞) < {x | Equilibrium z q x}.encard} <
        (1/2 : ℝ≥0∞)^b := by
  obtain ⟨C,h⟩ := tail
  filter_upwards [budget_small pos gap C,eventually_gt_atTop 0] with n le hn
  intro b p hp q hq
  refine lt_of_le_of_lt (measure_mono ?_) (h hn p hp q hq b b)
  intro z hz
  exact lt_of_le_of_lt (ENat.coe_le_coe.mpr le) hz

/-- A normalized array can always be moved off the high-count set
at the same scale, preserving every signed strength. -/
theorem escape {ε δ : ℝ} (pos : 0 < δ) (gap : 3*δ < ε) :
    ∀ᶠ n : ℕ in atTop,
      let b := ⌊Real.exp (δ*n)⌋₊
      ∀ (p : Fin n → Space), (∀ i, ‖p i‖ ≤ 1) →
      ∀ q : Fin n → ℝ, (∀ i, q i ≠ 0) →
      ∃ z : Fin n → Space, (∀ i, dist (z i) (p i) ≤ 1/2^b) ∧ Function.Injective z ∧
      (∑ i, q i • z i) ≠ 0 ∧ (∀ x, Equilibrium z q x → Nondegenerate z q x) ∧
      {x | Equilibrium z q x}.encard ≤ (⌊Real.exp (ε*n)⌋₊ : ℕ∞) := by
  obtain ⟨C,h⟩ := regular_near
  filter_upwards [budget_small pos gap C,eventually_gt_atTop 0] with n le hn
  intro b p hp q hq
  obtain ⟨z,near,inj,dip,reg,count⟩ := h hn p hp q hq b
  refine ⟨z,near,inj,dip,reg,count.trans (ENat.coe_le_coe.mpr (le_trans ?_ le))⟩
  gcongr
  omega

end
end Max.Hypotheses.PolyMax.Conditioned.Perturbation
