import Max.Hypotheses.PolyMax.Conditioned.Sampling
import Mathlib.Data.Nat.Log

/-! # A uniform quantile bound for the entire equilibrium set

The sample cost is the number of sites times the cube of the sum of
two bit lengths. These are the site count's logarithm and the requested
logarithmic inverse probability. The strengths need no bit budget.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics MeasureTheory
open scoped ENNReal

set_option autoImplicit false

private theorem balance {n A : ℝ} {K s b t : ℕ} (hn : 0 < n) (hA : 0 < A)
    (base : n ≤ 2^b) (large : 2 * A < 2^K) (bits : s + K ≤ 3*t) :
    let δ := 1 / (n * 2^t)
    A * ((n * δ)^3 + n^4 / (δ^3 * 2^(7*b+6*t))) < (1/2 : ℝ)^s := by
  intro δ
  have one : (n * δ)^3 = 1 / (2 : ℝ)^(3*t) := by
    unfold δ
    rw [mul_comm 3 t,pow_mul]
    field_simp
  have two : n^4 / (δ^3 * 2^(7*b+6*t)) ≤ 1 / (2 : ℝ)^(3*t) := by
    unfold δ
    rw [pow_add,mul_comm 7 b,pow_mul,mul_comm 6 t,pow_mul,mul_comm 3 t,pow_mul]
    field_simp
    exact pow_le_pow_left₀ hn.le base _
  rw [one]
  calc
    _ ≤ A * (1 / (2 : ℝ)^(3*t) + 1 / 2^(3*t)) := by gcongr
    _ = 2*A / 2^(3*t) := by ring
    _ < 2^K / 2^(3*t) := by gcongr
    _ ≤ 2^K / 2^(s+K) := by gcongr; norm_num
    _ = _ := by rw [pow_add,div_pow,one_pow]; field_simp

/-- Localizing the law to density 2^b costs b extra probability bits. -/
theorem SectionBound.tail_bits :
    ∃ K : ℕ, ∀ {n b : ℕ}, 0 < n → ∀ {μ : Measure (Fin n → Space)},
      SectionBound μ (2^b) → (∀ᵐ p ∂μ, ∀ i, ‖p i‖ ≤ 2) →
      ∀ q : Fin n → ℝ, (∀ i, q i ≠ 0) → ∀ s : ℕ,
      let L := 7 * Nat.clog 2 n + 6 * ((b+s+K+2)/3)
      μ {p | ((budget n L + 1 : ℕ) : ℕ∞) < {x | Equilibrium p q x}.encard} <
        (1/2 : ℝ≥0∞)^s := by
  obtain ⟨A,hA,h⟩ := SectionBound.sampling
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (2*A) (show (1:ℝ) < 2 by norm_num)
  refine ⟨K,?_⟩
  intro n b hn μ law bounded q hq s L
  let t := (b+s+K+2)/3
  let δ := 1 / ((n : ℝ) * 2^t)
  have hδ : δ ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (one_le_pow₀ (by norm_num)))
    |>.trans (by norm_num)
  refine (h hn law bounded q hq δ (by unfold δ; positivity) hδ L).trans_lt ?_
  have hpow : (n : ℝ) ≤ 2^Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have hbal := balance (by positivity) hA hpow hK (show b + s + K ≤ 3*t by unfold t; omega)
  have lt := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hbal
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)] at lt
  rw [ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at lt
  refine (ENNReal.mul_lt_mul_right (by positivity) (by finiteness) lt).trans_eq ?_
  rw [pow_add,← mul_assoc,one_div,← ENNReal.inv_pow,ENNReal.mul_inv_cancel
    (by positivity) (by finiteness),one_mul]

/-- Two additional derivative bits per probability bit suffice up to rounding. -/
theorem tail_bits :
    ∃ K : ℕ, ∀ n : ℕ, 0 < n → ∀ q : Fin n → ℝ, (∀ i, q i ≠ 0) → ∀ s : ℕ,
      let L := 7 * Nat.clog 2 n + 6 * ((s+K+2)/3)
      configLaw n {p | ((budget n L + 1 : ℕ) : ℕ∞) < {x | Equilibrium p q x}.encard} <
        (1/2 : ℝ≥0∞)^s := by
  obtain ⟨K,h⟩ := SectionBound.tail_bits
  refine ⟨K,?_⟩
  intro n hn q hq s
  simpa using h (b := 0) hn (by simpa using SectionBound.cube n)
    (ae_config_norm_le n) q hq s

private theorem quantile_le (n K s : ℕ) (hn : 0 < n) :
    budget n (7 * Nat.clog 2 n + 6 * ((s+K+2)/3)) + 1 ≤
      (constant * (2*K+7)^3 + 1) * n * (Nat.clog 2 n + s + 1)^3 := by
  have bits : 7 * Nat.clog 2 n + 6 * ((s+K+2)/3) + 1 ≤
      (2*K+7) * (Nat.clog 2 n + s + 1) := by
    rw [add_mul, mul_add (2*K)]
    omega
  have extra : 1 ≤ n * (Nat.clog 2 n + s + 1)^3 := Nat.succ_le_of_lt (by positivity)
  refine (Nat.add_le_add (budget_le _ _) le_rfl).trans ?_
  calc
    _ ≤ constant * n * ((2*K+7) * (Nat.clog 2 n + s + 1))^3 +
        n * (Nat.clog 2 n + s + 1)^3 := Nat.add_le_add
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bits _)) extra
    _ = _ := by ring

/-- Section control permits dependent sites. A large count can include
degenerate roots or infinitely many equilibria. -/
theorem SectionBound.tail :
    ∃ C : ℕ, ∀ {n b : ℕ}, 0 < n → ∀ {μ : Measure (Fin n → Space)},
      SectionBound μ (2^b) → (∀ᵐ p ∂μ, ∀ i, ‖p i‖ ≤ 2) →
      ∀ q : Fin n → ℝ, (∀ i, q i ≠ 0) → ∀ s : ℕ,
      μ {p | ((C * n * (Nat.clog 2 n + (b+s) + 1)^3 : ℕ) : ℕ∞) <
        {x | Equilibrium p q x}.encard} < (1/2 : ℝ≥0∞)^s := by
  obtain ⟨K,h⟩ := SectionBound.tail_bits
  refine ⟨constant * (2*K+7)^3 + 1,?_⟩
  intro n b hn μ law bounded q hq s
  refine lt_of_le_of_lt (measure_mono ?_) (h hn law bounded q hq s)
  intro p hp
  simp only [Set.mem_setOf_eq] at hp ⊢
  exact lt_of_le_of_lt (Nat.cast_le.mpr (quantile_le n K (b+s) hn)) hp

/-- The upper tail for independent uniform cube sites. -/
theorem tail :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ q : Fin n → ℝ, (∀ i, q i ≠ 0) → ∀ s : ℕ,
      configLaw n {p | ((C * n * (Nat.clog 2 n + s + 1)^3 : ℕ) : ℕ∞) <
        {x | Equilibrium p q x}.encard} < (1/2 : ℝ≥0∞)^s := by
  obtain ⟨C,h⟩ := SectionBound.tail
  refine ⟨C,?_⟩
  intro n hn q hq s
  simpa using h (b := 0) hn (by simpa using SectionBound.cube n)
    (ae_config_norm_le n) q hq s

end Max.Hypotheses.PolyMax.Conditioned
