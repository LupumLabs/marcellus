import Max.Heat.HarmonicLiftSaturation
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The unrestricted price per digit at high lie density

No schedule or stack restriction enters the minimum. At density one
the credit can approach the threshold from below, so a finite exact
formula valid only above the threshold does not suffice. -/

namespace Max.HarmonicLiftDensity

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftRoot HarmonicLiftBacktrack Filter
open scoped Topology

set_option autoImplicit false

variable {n t k u : ℕ} {Q : Type*} {ask : Q → Word → Prop}

noncomputable def cost (n t : ℕ) : ℕ := sInf {k | Game n t k}

theorem attained (n t : ℕ) : Game n t (cost n t) :=
  Nat.sInf_mem (s := {k | Game n t k}) ⟨_, fixed (prefix_selects n) (by decide : 0 < 1) t 0⟩

theorem cost_le : cost n t ≤ k ↔ Game n t k :=
  ⟨fun le => (attained n t).pad le, fun win => Nat.sInf_le (s := {k | Game n t k}) win⟩

/-- The empty word can stop immediately, regardless of erasures. -/
theorem budget (model : Represented ask n) (sel : Selects ask n) :
    Sequential ask {x | x.length = n} k u t ↔ (if n = 0 then 0 else cost n t + u) ≤ k := by
  by_cases zero : n = 0
  · subst n
    simp only [if_true, Nat.zero_le, iff_true]
    apply done
    intro x hx y hy
    simp [initial, apply_ite (0 < ·)] at hx hy
    exact hx.trans hy.symm
  rw [if_neg zero]
  by_cases one : n = 1
  · subst n
    have eq : cost 1 t = 1+2*t := by
      have sharp (j : ℕ) := HarmonicLiftThreeSurvivors.one_iff (k := j) (prefix_selects 1) (u := 0) (t := t)
      exact le_antisymm (cost_le.mpr ((sharp _).mpr le_rfl)) ((sharp _).mp (attained 1 t))
    rw [eq, HarmonicLiftThreeSurvivors.one_iff sel]
  constructor
  · intro win
    have bound := HarmonicLiftThreeSurvivors.necessary (by omega : 2 ≤ n) win
    have := cost_le.mpr (transfer model (by omega) win)
    omega
  intro room
  have support : ∀ x, 0 < initial {x : Word | x.length = n} t x → x.length = n := by
    intro x hx
    by_contra miss
    simp [initial, miss] at hx
  have win := HarmonicLiftOrbit.of_cut sel support ((attained n t).pad (m := k-u) (by omega))
  simpa only [Sequential, Nat.sub_add_cancel (show u ≤ k by omega)] using win.retry u

theorem bounds (large : 2 ≤ n) (t : ℕ) :
    n + 3*t + min t n ≤ cost n t + 3 ∧ cost n t ≤ 2*n + 3*t := by
  constructor
  · have := HarmonicLiftSaturation.necessary (prefix_represented n) large (attained n t)
    omega
  apply cost_le.mpr
  apply (fixed (prefix_selects n) (by decide : 0 < 1) t 0).pad
  simp [fixedCost]
  split <;> omega

theorem per_digit {lies erasures : ℕ → ℕ} {ρ ε : ℝ}
    (density : Tendsto (fun n => (lies n : ℝ) / n) atTop (𝓝 ρ)) (high : 1 ≤ ρ)
    (visible : Tendsto (fun n => (erasures n : ℝ) / n) atTop (𝓝 ε)) :
    Tendsto (fun n => ((cost n (lies n) + erasures n : ℕ) : ℝ) / n)
      atTop (𝓝 (2 + 3*ρ + ε)) := by
  have vanishes : Tendsto (fun n : ℕ => 3 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have one : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_self (by positivity : (n : ℝ) ≠ 0)).symm
  have triple := density.const_mul 3
  have lower := (((one.add triple).add (density.min one)).sub vanishes).add visible
  rw [min_eq_right high, show 1 + 3*ρ + 1 - 0 = 2 + 3*ρ by ring] at lower
  have upper := (((one.const_mul 2).add triple).add visible)
  rw [mul_one] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have h : (n : ℝ) + 3*lies n + min (lies n : ℝ) n ≤ (cost n (lies n) : ℝ) + 3 := by
      exact_mod_cast (bounds hn (lies n)).1
    rw [Nat.cast_add, add_div, min_div_div_right (Nat.cast_nonneg n)]
    have := div_le_div_of_nonneg_right h (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
    simp only [add_div, mul_div_assoc] at this
    linarith
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h : (cost n (lies n) : ℝ) ≤ 2*n + 3*lies n := by exact_mod_cast (bounds hn (lies n)).2
  have := div_le_div_of_nonneg_right h (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  simp only [Nat.cast_add, add_div, mul_div_assoc] at this ⊢
  exact add_le_add_left this _

end Max.HarmonicLiftDensity
