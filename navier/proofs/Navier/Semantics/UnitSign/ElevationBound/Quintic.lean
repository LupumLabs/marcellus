import Navier.Semantics.UnitSign.Elevation

/-! L7 fails at `d = 5`: relative depth `⌈log₂ (2 R / d)⌉` is not enough. The quintic
`P = 1 + 27360 X^3 - 465120 X^4 + 3720960 X^5` has degree-`20` Bernstein coefficients
`2 m (m - 1) (m - 2) (m - 4) (m - 5) + 1 ≥ 1` on `[0, 1]`, so `[0, 1]` passes at formal degree
`20`, while its descendant `[0, 1/8]`, at relative depth `3 = ⌈log₂ (40 / 5)⌉`, has degree-`5`
coefficient `-43/128` at index `4`. The coefficient sequence is `2 f(m) + 1` for the quintic
`f(m) = m (m - 1) (m - 2) (m - 4) (m - 5)`, which is `≥ 0` at every natural `m` and vanishes at
five of them; the shift by `1` makes the ends positive. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure

set_option autoImplicit false

noncomputable section

namespace ElevationBound

/-- The quintic of the `d = 5` counterexample. -/
def quinticPoly : ℝ[X] :=
  C 1 + C 27360 * X ^ 3 - C 465120 * X ^ 4 + C 3720960 * X ^ 5

theorem quinticPoly_coeff (n : ℕ) :
    quinticPoly.coeff n = if n = 0 then 1 else if n = 3 then 27360 else
      if n = 4 then -465120 else if n = 5 then 3720960 else 0 := by
  simp only [quinticPoly, coeff_add, coeff_sub, coeff_C, coeff_C_mul, coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | _ | n <;> simp

theorem quinticPoly_natDegree : quinticPoly.natDegree = 5 := by
  unfold quinticPoly
  compute_degree!

theorem quintic_bernstein_choose (k : Fin 21) :
    bernstein 20 quinticPoly k =
      1 + 24 * ((k : ℕ).choose 3 : ℝ) - 96 * ((k : ℕ).choose 4 : ℝ) +
        240 * ((k : ℕ).choose 5 : ℝ) := by
  unfold bernstein controls powers
  rw [Fin.sum_univ_eq_sum_range
    (fun i => quinticPoly.coeff i * (((k : ℕ).choose i : ℝ) / (20 : ℕ).choose i))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, quinticPoly_coeff]
  have c3 : ((20 : ℕ).choose 3 : ℝ) = 1140 := by
    exact_mod_cast (by decide : (20 : ℕ).choose 3 = 1140)
  have c4 : ((20 : ℕ).choose 4 : ℝ) = 4845 := by
    exact_mod_cast (by decide : (20 : ℕ).choose 4 = 4845)
  have c5 : ((20 : ℕ).choose 5 : ℝ) = 15504 := by
    exact_mod_cast (by decide : (20 : ℕ).choose 5 = 15504)
  norm_num [c3, c4, c5]
  ring

theorem quintic_bernstein (k : Fin 21) :
    bernstein 20 quinticPoly k =
      2 * k * (k - 1) * (k - 2) * (k - 4) * (k - 5) + 1 := by
  rw [quintic_bernstein_choose]
  fin_cases k <;> norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem quintic_passes : Passes 20 quinticPoly 0 1 := by
  unfold Passes
  simp only [restricted_unit, quintic_bernstein]
  refine ⟨fun k => ?_, by norm_num, by norm_num [Fin.last]⟩
  fin_cases k <;> norm_num

theorem quintic_sub_fails : restricted 5 quinticPoly 0 (1 / 8) 4 = -43 / 128 := by
  norm_num [restricted, controls, restrictAxis, powers, Fin.sum_univ_succ, quinticPoly_coeff,
    Nat.choose]

theorem quintic_root : LeafPositive 20 quinticPoly ⟨0, 0⟩ := by
  have e1 : (⟨0, 0⟩ : Leaf).low = 0 := by simp [Leaf.low]
  have e2 : (⟨0, 0⟩ : Leaf).width = 1 := by simp [Leaf.width]
  unfold LeafPositive
  rw [e1, e2]
  exact quintic_passes

theorem quintic_eighth_fails : ¬ LeafPositive 5 quinticPoly ⟨3, 0⟩ := by
  have e1 : (⟨3, 0⟩ : Leaf).low = 0 := by simp [Leaf.low]
  have e2 : (⟨3, 0⟩ : Leaf).width = 1 / 8 := by norm_num [Leaf.width]
  unfold LeafPositive
  rw [e1, e2]
  intro h
  have := h.1 4
  rw [quintic_sub_fails] at this
  norm_num at this

end ElevationBound

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.ElevationBound.quintic_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.ElevationBound.quintic_root

/-- info: 'Navier.Semantics.UnitSign.ElevationBound.quintic_eighth_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.ElevationBound.quintic_eighth_fails
