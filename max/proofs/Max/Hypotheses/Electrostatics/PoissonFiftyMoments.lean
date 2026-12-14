import Max.Hypotheses.Electrostatics.PoissonFiftyArea
import Max.Hypotheses.Electrostatics.PoissonFiftyAtoms
import Mathlib.Tactic.LinearCombination

/-! # A dual certificate for the degree-six moments

The difference between the desired functional and evaluation on the
scaled atoms factors through the Laplacian. Its values on harmonic
polynomials therefore vanish. A second certificate compares probability
area with evaluation at the origin by the same argument.
-/

namespace Max.Hypotheses.Electrostatics.Motzkin.PoissonFifty

open TwoShell

set_option autoImplicit false
noncomputable section

private def center : Exponent → ℕ
  | (0, 0, 0) => 210
  | (2, 0, 0) | (0, 2, 0) | (0, 0, 2) => 21
  | (4, 0, 0) | (0, 4, 0) | (0, 0, 4) => 6
  | (2, 2, 0) | (2, 0, 2) | (0, 2, 2) => 2
  | _ => 0

private def correction : Exponent → ℕ
  | (0, 0, 0) => 3132360000
  | (2, 0, 0) | (0, 2, 0) => 391374720
  | (0, 0, 2) => 391885560
  | (4, 0, 0) | (0, 4, 0) => 117298446
  | (0, 0, 4) => 117582936
  | (2, 2, 0) => 39213722
  | (2, 0, 2) | (0, 2, 2) => 39177557
  | _ => 0

private def traceNum (d : Exponent → ℕ) (e : Exponent) : ℕ :=
  e.1 * (e.1 - 1) * d (e.1 - 2, e.2.1, e.2.2) +
  e.2.1 * (e.2.1 - 1) * d (e.1, e.2.1 - 2, e.2.2) +
  e.2.2 * (e.2.2 - 1) * d (e.1, e.2.1, e.2.2 - 2)

private theorem center_check (e : Exponent) (he : e.1 + e.2.1 + e.2.2 ≤ 6) :
    12 * areaNumerator e = 1260 * (0 ^ e.1 * 0 ^ e.2.1 * 0 ^ e.2.2) + traceNum center e := by
  have check : ∀ a b c : Fin 7, a.val + b.val + c.val ≤ 6 →
      12 * areaNumerator (a.val, b.val, c.val) =
        1260 * (0 ^ a.val * 0 ^ b.val * 0 ^ c.val) + traceNum center (a.val, b.val, c.val) := by
    decide
  exact check ⟨e.1, by omega⟩ ⟨e.2.1, by omega⟩ ⟨e.2.2, by omega⟩ he

private theorem atom_check (e : Exponent) (he : e.1 + e.2.1 + e.2.2 ≤ 6) :
    238894656 * areaNumerator e * atomDen e =
      25058880000 * atomNum e + (24640 * numerator e + traceNum correction e) * atomDen e := by
  have check : ∀ a b c : Fin 7, a.val + b.val + c.val ≤ 6 →
      let t := (a.val, b.val, c.val)
      238894656 * areaNumerator t * atomDen t =
        25058880000 * atomNum t + (24640 * numerator t + traceNum correction t) * atomDen t := by
    simp only [atomNum, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    decide
  exact check ⟨e.1, by omega⟩ ⟨e.2.1, by omega⟩ ⟨e.2.2, by omega⟩ he

def functional (m : Exponent → ℝ) : Poly →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ m

theorem functional_X (m : Exponent → ℝ) (a b c : ℕ) :
    functional m (X a b c) = m (a, b, c) := by
  simp [functional, X]

private theorem trace_X (d : Exponent → ℕ) (a b c : ℕ) :
    functional (fun e => (d e : ℝ)) (laplacian (X a b c)) = traceNum d (a, b, c) := by
  simp only [laplacian_X, laplaceMono, map_add, map_smul, smul_eq_mul, functional_X, second,
    traceNum, Nat.cast_add, Nat.cast_mul]

theorem agree {n : ℕ} (L R : Poly →ₗ[ℝ] ℝ)
    (h : ∀ a b c, a + b + c ≤ n → L (X a b c) = R (X a b c))
    (f : Poly) (hf : DegreeLE f n) : L f = R f := by
  conv_lhs => rw [← f.sum_single]
  conv_rhs => rw [← f.sum_single]
  rw [Finsupp.sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hs : Finsupp.single e (f e) = f e • X e.1 e.2.1 e.2.2 := by simp [X]
  rw [hs, map_smul, map_smul, h _ _ _ (hf e he)]

theorem area_harmonic (f : Poly) (hf : DegreeLE f 6) (hz : laplacian f = 0) :
    functional area f = eval 0 f := by
  let C := functional (fun e => (center e : ℝ))
  have h : functional area f =
      (eval 0 + (1 / 1260 : ℝ) • C.comp laplacian) f := by
    apply agree _ _ _ _ hf
    intro a b c habc
    have he := congrArg Nat.cast (α := ℕ) (β := ℝ) (center_check (a, b, c) habc)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_zero] at he
    rw [functional_X, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, eval_X]
    simp only [C, trace_X, monomial, Pi.zero_apply, smul_eq_mul, area]
    linear_combination he / 1260
  simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, hz, map_zero,
    smul_zero, add_zero] using h

theorem mixture_harmonic (f : Poly) (hf : DegreeLE f 6) (hz : laplacian f = 0) :
    1001 / 1000 * functional area f - ∑ i, weight i * eval ((1 / 2 : ℝ) • direction i) f =
      1 / 1000 * functional moment f := by
  let C := functional (fun e => (correction e : ℝ))
  let S := ∑ i, weight i • eval ((1 / 2 : ℝ) • direction i)
  have h : ((1001 / 1000 : ℝ) • functional area - S) f =
      ((1 / 1000 : ℝ) • functional moment + (1 / 25058880000 : ℝ) • C.comp laplacian) f := by
    apply agree _ _ _ _ hf
    intro a b c habc
    have he := congrArg Nat.cast (α := ℕ) (β := ℝ) (atom_check (a, b, c) habc)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at he
    have hd : (atomDen (a, b, c) : ℝ) ≠ 0 := by unfold atomDen; positivity
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, S, C,
      LinearMap.sum_apply, LinearMap.comp_apply, smul_eq_mul, functional_X, eval_X, atom_moment,
      area, moment, trace_X]
    apply (mul_left_inj' hd).mp
    rw [sub_mul, div_mul_cancel₀ _ hd]
    linear_combination he / 25058880000
  simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    S, LinearMap.sum_apply, hz, map_zero, mul_zero, add_zero, smul_eq_mul] using h

end
end Max.Hypotheses.Electrostatics.Motzkin.PoissonFifty
