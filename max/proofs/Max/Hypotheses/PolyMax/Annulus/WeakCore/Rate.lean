import Max.Hypotheses.PolyMax.Annulus.WeakCore.Count
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Polynomial and subexponential regimes for a weak tail -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

open Filter Topology ComplexRoots

set_option autoImplicit false
noncomputable section

open Electrostatics ComplexDegree Finset

variable {n d m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {M : ℝ}
  {o : Fin n} {T : Finset (Fin n)}

private theorem cubic (k : ℕ) (hk : 4 ≤ k) : degree k ≤ 2^k * (2*k^3) := by
  have sum : 9 * (k-1) * (k-2) + 16 ≤ 16 * k^2 := by
    have le : 9 * (k-1) * (k-2) ≤ 9*k*k :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le ..)) (Nat.sub_le ..)
    have size : 4^2 ≤ k^2 := Nat.pow_le_pow_left hk _
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
  rw [degree_eq]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le ..)) sum).trans_eq (by ring)

/-- Keeping the cubic factor in the smaller variable exposes the linear
dependence on the total number of sites. -/
theorem explicit (scale : Scale p o M) (gap : Gap q o T (2*M)) :
    (isolatedLocus p q).ncard ≤ 16384 * n * (T.card+14)^3 * 2^T.card := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  refine ((linear scale gap).trans (Nat.mul_le_mul_left _
    (cubic (T.card+14) (by omega)))).trans_eq ?_
  rw [pow_add]
  ring

private theorem envelope (scale : Scale p o M) (gap : Gap q o T (2*M)) :
    (isolatedLocus p q).ncard ≤ 55296000 * n^4 * 2^T.card := by
  have size : T.card ≤ n := T.card_le_univ.trans (by simp)
  have pos := card_pos.mpr (show T.Nonempty from ⟨o,gap.anchor⟩)
  calc
    _ ≤ _ := explicit scale gap
    _ ≤ 16384 * n * (15*n)^3 * 2^T.card := by gcongr; omega
    _ = _ := by ring

/-- In particular a logarithmic core suffices at the stated power gap. -/
theorem polynomial (scale : Scale p o M) (gap : Gap q o T (2*M))
    (size : 2^T.card ≤ n^d) :
    (isolatedLocus p q).encard ≤ (55296000 * n^(4+d) : ℕ) := by
  refine Set.encard_le_coe_iff_finite_ncard_le.mpr
    ⟨(isolated_equilibria_finite p q).1,(envelope scale gap).trans ?_⟩
  rw [pow_add,← mul_assoc]
  exact Nat.mul_le_mul_left _ size

/-- Uniform in the geometric scale. Its cost occurs only in the gap. -/
theorem subexponential {ε : ℝ} (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ {p : Fin n → Space} {q : Fin n → ℝ}
      {M : ℝ} {o : Fin n} {T : Finset (Fin n)}, Scale p o M → Gap q o T (2*M) →
      (T.card : ℝ) ≤ δ*n → (isolatedLocus p q).encard ≤ (⌊Real.exp (ε*n)⌋₊ : ℕ) := by
  have lg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ := ε / 2 / Real.log 2
  have pos : 0 < δ := by unfold δ; positivity
  have asym := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 4
    (Real.one_lt_exp_iff.mpr (half_pos pe))
  refine ⟨δ,pos,?_⟩
  filter_upwards [asym.bound (by norm_num : 0 < (55296000:ℝ)⁻¹)] with n hn p q M o T h g sz
  have first : 55296000 * (n:ℝ)^4 ≤ Real.exp (n*(ε/2)) := by
    rw [Real.exp_nat_mul,← le_inv_mul_iff₀ (by norm_num : (0:ℝ) < 55296000)]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^4),
      abs_of_nonneg (by positivity : 0 ≤ Real.exp (ε/2)^n)] using hn
  have second : (2:ℝ)^T.card ≤ Real.exp (n*(ε/2)) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_pow,Real.log_exp]
    calc
      _ ≤ δ*n * Real.log 2 := mul_le_mul_of_nonneg_right sz lg.le
      _ = _ := by unfold δ; field_simp
  refine Set.encard_le_coe_iff_finite_ncard_le.mpr
    ⟨(isolated_equilibria_finite p q).1,(envelope h g).trans (Nat.le_floor ?_)⟩
  push_cast
  exact (mul_le_mul first second (by positivity) (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore
