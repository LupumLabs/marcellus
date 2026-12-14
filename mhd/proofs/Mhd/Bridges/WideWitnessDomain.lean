import Mhd.Bridges.WideWitnessValues

/-! Strict parameter signs recovered from the extracted wide witness domain check. -/

namespace Mhd.RankOneKypWideWitness

open Aeneas Aeneas.Std Result RankOneKypWitnessArithmetic
open Mhd.Generated.RankOneKypWideWitness.grid_witness.kernel
open Mhd.Generated.RankOneKypWideWitness.wide_witness.kernel

private theorem denominator_positive {d : I128} (h : valid_denominator d = ok true) :
    0 < (d.val : ℝ) := by
  simp only [valid_denominator, bind_run, ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, _, hp, _⟩ := h
  exact_mod_cast (show 0 < d.val from hp)

/-- The inclusive machine bounds guard arithmetic. Only the strict rational
domain constraints are needed by the subsequent mathematical refinement. -/
theorem valid_parameters_domain {w : Witness} (h : valid_parameters w = ok true) : Domain w := by
  simp only [valid_parameters, bind_run] at h
  rcases h with ⟨d, hd, e, he, t, ht, f, hf, r, hr, m, hm, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
  split at h
  · rename_i hbounded
    simp only [Bool.and_eq_true] at hbounded
    obtain ⟨hd', he', ht', hf', hr', hm'⟩ :
        d = true ∧ e = true ∧ t = true ∧ f = true ∧ r = true ∧ m = true := by tauto
    subst d e t f r m
    simp only [bind_run] at h
    rcases h with ⟨tlo, htlo, thi, hthi, _, _, rlo, hrlo, rhi, hrhi,
      _, _, _, _, _, _, _, _, _, _, h⟩
    simp only [ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨htg, htt, hw, hrg, hrr, hmw⟩ :
        w.t.den < w.t.num ∧ tlo < thi ∧ 0#i128 < w.w.num ∧
          w.rho.den < w.rho.num ∧ rlo < rhi ∧ 0#i128 < w.margin.num := by tauto
    have htupper : 3 * w.t.num.val < 4 * w.t.den.val := by
      change tlo.val < thi.val at htt
      rwa [mul_val htlo, mul_val hthi] at htt
    have hrupper : 5 * w.rho.num.val < 7 * w.rho.den.val := by
      change rlo.val < rhi.val at hrr
      rwa [mul_val hrlo, mul_val hrhi] at hrr
    exact ⟨denominator_positive hd, denominator_positive he, denominator_positive ht,
      denominator_positive hf, denominator_positive hr, denominator_positive hm,
      by exact_mod_cast (show w.t.den.val < w.t.num.val from htg),
      by exact_mod_cast htupper, by exact_mod_cast (show 0 < w.w.num.val from hw),
      by exact_mod_cast (show w.rho.den.val < w.rho.num.val from hrg),
      by exact_mod_cast hrupper, by exact_mod_cast (show 0 < w.margin.num.val from hmw)⟩
  · simp at h

end Mhd.RankOneKypWideWitness
