import Max.Hypotheses.PolyMax.Annulus.Survival.Count
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A uniform exponential base below two with a single anchor -/

namespace Max.Hypotheses.PolyMax.Annulus.Survival

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

private theorem absorb (B : ℕ) {c : ℝ} (pc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.log 2 ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, c*n ≤ (m:ℝ) →
      budget n m B ≤ Real.exp ((Real.log 2 - δ)*n) := by
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  let δ := min 1 c * Real.log 2 / 2
  have pos : 0 < δ := by unfold δ; positivity
  have less : δ < Real.log 2 := by
    unfold δ
    linarith [mul_le_mul_of_nonneg_right (min_le_left 1 c) hl.le]
  refine ⟨δ,pos,less,?_⟩
  let K := Real.exp 4 * 64 * (2*(B:ℝ)+5)
  have pk : 0 < K := by unfold K; positivity
  have asym := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 3
    (Real.one_lt_exp_iff.mpr pos)
  filter_upwards [asym.bound (inv_pos.mpr pk)] with n hn m hm
  have le : K*(n:ℝ)^3 ≤ Real.exp (n*δ) := by
    rw [Real.exp_nat_mul,← le_inv_mul_iff₀ pk]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^3),
      abs_of_nonneg (by positivity : 0 ≤ (Real.exp δ)^n)] using hn
  have saving : 2 * δ * n ≤ m * Real.log 2 := by
    calc
      _ = (min 1 c * n) * Real.log 2 := by unfold δ; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (min_le_right 1 c) (Nat.cast_nonneg _)).trans hm) hl.le
  calc
    _ = K*(n:ℝ)^3 * (2^n / 2^m) := by unfold budget K; ring
    _ ≤ Real.exp (n*δ) * (2^n / 2^m) := by gcongr
    _ ≤ _ := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul
        (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
        Real.log_exp,Real.log_exp,Real.log_pow,Real.log_pow]
      linarith

/-- Fix a polynomial bound on the geometric and relative strength scale
at just one label. No lower bound on the remaining strengths is needed. -/
theorem below_two (A : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.log 2 ∧ ∀ᶠ n : ℕ in atTop, ∀ {p : Fin n → Space}
      {q : Fin n → ℝ} {o : Fin n} {M : ℝ}, Function.Injective p → Anchor p q o M →
      M ≤ (n:ℝ)^A →
      (isolatedLocus p q).encard ≤ (⌊Real.exp ((Real.log 2 - δ)*n)⌋₊ : ℕ) := by
  let B := 1024 * A * 800
  obtain ⟨c,T,pos,cmp⟩ := count B
  obtain ⟨δ,pδ,less,rate⟩ := absorb B pos
  refine ⟨δ,pδ,less,?_⟩
  let X (n : ℕ) := (n:ℝ)^(((1024:ℕ):ℝ)⁻¹)
  have tend : Tendsto X atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [rate,tend.eventually (eventually_ge_atTop (max 2 T))]
    with n hr hX p q o M hp h scale
  have power : X n ^ 1024 = n :=
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (by decide)
  have cover : M^800 ≤ X n^B := by
    unfold B
    rw [pow_mul,pow_mul,power]
    exact pow_le_pow_left₀ (by linarith [h.two]) scale _
  obtain ⟨m,size,le⟩ := cmp (le_trans (le_max_left ..) hX) (le_trans (le_max_right ..) hX)
    power.le cover hp h
  exact Set.encard_le_coe_iff_finite_ncard_le.mpr
    ⟨(isolated_equilibria_finite p q).1,Nat.le_floor (le.trans (hr size))⟩

end
end Max.Hypotheses.PolyMax.Annulus.Survival
