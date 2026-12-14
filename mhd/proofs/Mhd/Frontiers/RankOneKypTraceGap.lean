import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The normalized rank-one KYP pencil stays uniformly away from `t = 1`. -/

namespace Mhd.RankOneKypTraceGap

open Matrix

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

private def top : Fin 4 → ℝ := ![1, 1, 0, 0]
private def bottom : Fin 4 → ℝ := ![0, 0, 1, 1]

/-- The two rotation blocks have one normalized, nonzero coupling. -/
def skew (a b : ℝ) : Mat4 :=
  !![0, a, -1, 0; -a, 0, 0, 0; 1, 0, 0, b; 0, 0, -b, 0]

private noncomputable def gram (d : Fin 4 → ℝ) (A : Mat4) : Mat4 :=
  A * diagonal d * Aᵀ

private theorem gram_diag (d : Fin 4 → ℝ) (A : Mat4) (i : Fin 4) :
    gram d A i i = ∑ j, d j * (A i j) ^ 2 := by
  unfold gram
  rw [mul_apply]
  simp only [mul_diagonal, transpose_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

private noncomputable def residual (U : Mat4) (t : ℝ) : Mat4 :=
  (15 / 4 : ℝ) • gram bottom (U - (6 / 5 : ℝ) • 1) +
    ((4 / 3 - t) / t) • gram top U +
    ((4 / 3 - t) / (t - 1)) • gram bottom (1 - (3 / 2 : ℝ) • U)

/-- The normalized residual at one frequency, for `1 < t < 4 / 3`.
For symmetric `U`, each Gram term is the corresponding two-sided projection in the reduced pencil. -/
noncomputable def pencil (U : Mat4) (a b W t : ℝ) : Mat4 :=
  let S := skew a b
  (2 * W) • (U * S - S * U) + diagonal ![-1, -1, 7 / 5, 7 / 5] - residual U t

private theorem gram_bottom_diag (A : Mat4) (i : Fin 4) :
    gram bottom A i i = (A i 2) ^ 2 + (A i 3) ^ 2 := by
  rw [gram_diag]
  norm_num [Fin.sum_univ_four, bottom, cons_val_two, cons_val_three]

private theorem gram_top_diag (A : Mat4) (i : Fin 4) :
    gram top A i i = (A i 0) ^ 2 + (A i 1) ^ 2 := by
  rw [gram_diag]
  norm_num [Fin.sum_univ_four, top, cons_val_two, cons_val_three]

private theorem trace_residual_le {U : Mat4} {a b W t : ℝ}
    (hfeasible : (pencil U a b W t).PosSemidef) : (residual U t).trace ≤ 4 / 5 := by
  have h := hfeasible.trace_nonneg
  have hj : (diagonal ![-1, -1, 7 / 5, 7 / 5] : Mat4).trace = 4 / 5 := by
    norm_num [trace, Fin.sum_univ_four, cons_val_two, cons_val_three]
  simpa only [pencil, trace_sub, trace_add, trace_smul, trace_mul_comm U (skew a b),
    sub_self, smul_zero, zero_add, hj, sub_nonneg] using h

/-- For a feasible pencil, the lower face `t = 1` has the stronger exclusion `t > 7 / 6`.
The trace budget and upper-block feasibility at `W` suffice. -/
theorem seven_sixths_lt_of_posSemidef {U : Mat4} {a b W t : ℝ}
    (hs : U.IsSymm) (ht : 1 < t) (ht' : t < 4 / 3)
    (hfeasible : (pencil U a b W t).PosSemidef) : 7 / 6 < t := by
  let N := residual U t
  let S := skew a b
  have htrace : N.trace ≤ 4 / 5 := trace_residual_le hfeasible
  have hα : 0 ≤ (4 / 3 - t) / t := by positivity
  have hβ : 0 ≤ (4 / 3 - t) / (t - 1) := by positivity
  have hres (i : Fin 4) :
      (15 / 4 : ℝ) * ((U - (6 / 5 : ℝ) • 1) i 2) ^ 2 +
      (15 / 4 : ℝ) * ((U - (6 / 5 : ℝ) • 1) i 3) ^ 2 +
      ((4 / 3 - t) / (t - 1)) * ((1 - (3 / 2 : ℝ) • U) i 2) ^ 2 +
      ((4 / 3 - t) / (t - 1)) * ((1 - (3 / 2 : ℝ) • U) i 3) ^ 2 ≤ N i i := by
    simp only [N, residual, add_apply, smul_apply, smul_eq_mul, gram_bottom_diag, gram_top_diag]
    nlinarith only [mul_nonneg hα (add_nonneg (sq_nonneg (U i 0)) (sq_nonneg (U i 1)))]
  have hNN (i : Fin 4) : 0 ≤ N i i := le_trans (by positivity) (hres i)
  have hs10 : U 1 0 = U 0 1 := congrFun (congrFun hs 0) 1
  have hs20 : U 2 0 = U 0 2 := congrFun (congrFun hs 0) 2
  have htop : 0 ≤ 4 * W * U 0 2 - 2 := by
    have h := add_nonneg (hfeasible.diag_nonneg (i := 0)) (hfeasible.diag_nonneg (i := 1))
    change 0 ≤ (2 * W) • (U * S - S * U) 0 0 + _ - N 0 0 +
      ((2 * W) • (U * S - S * U) 1 1 + _ - N 1 1) at h
    norm_num [S, skew, sub_apply, mul_apply, vecMul, dotProduct, Fin.sum_univ_four, smul_eq_mul,
      cons_val_two, cons_val_three, hs10, hs20] at h
    linarith only [h, hNN 0, hNN 1]
  have hz : U 0 2 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at htop
    norm_num at htop
  have hN0 : 0 < N 0 0 := by
    have h := hres 0
    have hfirst : (U - (6 / 5 : ℝ) • 1) 0 2 = U 0 2 := by
      have h02 : (0 : Fin 4) ≠ 2 := by decide
      simp [one_apply, h02]
    rw [hfirst] at h
    exact lt_of_lt_of_le (by positivity) h
  by_contra! ht_bad
  have hβ_one : 1 ≤ (4 / 3 - t) / (t - 1) := by
    rw [le_div_iff₀ (sub_pos.mpr ht)]
    linarith
  have hdiag (x : ℝ) :
      2 / 5 ≤ (15 / 4) * (x - 6 / 5) ^ 2 + ((4 / 3 - t) / (t - 1)) * (1 - (3 / 2) * x) ^ 2 := by
    nlinarith only [sq_nonneg (x - 1),
      mul_le_mul_of_nonneg_right hβ_one (sq_nonneg (1 - (3 / 2) * x))]
  have hN2 : (2 / 5 : ℝ) ≤ N 2 2 := by
    have h := hres 2
    have h23 : (2 : Fin 4) ≠ 3 := by decide
    norm_num [sub_apply, smul_apply, smul_eq_mul, one_apply, h23] at h
    linarith only [h, hdiag (U 2 2), show 0 ≤ (15 / 4 : ℝ) * (U 2 3) ^ 2 by positivity,
      mul_nonneg hβ (sq_nonneg (-(3 / 2 : ℝ) * U 2 3))]
  have hN3 : (2 / 5 : ℝ) ≤ N 3 3 := by
    have h := hres 3
    have h32 : (3 : Fin 4) ≠ 2 := by decide
    norm_num [sub_apply, smul_apply, smul_eq_mul, one_apply, h32] at h
    linarith only [h, hdiag (U 3 3), show 0 ≤ (15 / 4 : ℝ) * (U 3 2) ^ 2 by positivity,
      mul_nonneg hβ (sq_nonneg (-(3 / 2 : ℝ) * U 3 2))]
  rw [trace, Fin.sum_univ_four] at htrace
  change N 0 0 + N 1 1 + N 2 2 + N 3 3 ≤ 4 / 5 at htrace
  linarith only [htrace, hN0, hNN 1, hN2, hN3]

private theorem gram_diag_ge {d : Fin 4 → ℝ} (hd : ∀ j, 0 ≤ d j) (A : Mat4) (i : Fin 4) :
    d i * (A i i) ^ 2 ≤ gram d A i i := by
  rw [gram_diag]
  exact Finset.single_le_sum (fun j _ => mul_nonneg (hd j) (sq_nonneg _)) (Finset.mem_univ i)

private theorem bottom_diagonal_bound {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) :
    16 * β / (5 * (5 + 3 * β)) ≤ (15 / 4) * (x - 6 / 5) ^ 2 + β * (1 - (3 / 2) * x) ^ 2 := by
  have hden : 0 < 5 + 3 * β := by positivity
  calc
    _ ≤ 16 * β / (5 * (5 + 3 * β)) +
        (3 / 4) * (5 + 3 * β) * (x - (6 + 2 * β) / (5 + 3 * β)) ^ 2 :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by
      field_simp [hden.ne']
      ring

/-- The strict lower storage bound and one feasible frequency give an exact
polynomial test for the normalized parameter `t`. -/
theorem trace_gap_polynomial_pos_of_posSemidef {U : Mat4} {a b W t : ℝ}
    (hU : (U - (1 / 2 : ℝ) • 1).PosDef) (ht : 1 < t) (ht' : t < 4 / 3)
    (hfeasible : (pencil U a b W t).PosSemidef) : 0 < 54 * t ^ 2 - 67 * t + 4 := by
  let α := (4 / 3 - t) / t
  let β := (4 / 3 - t) / (t - 1)
  have ht0 : 0 < t := by linarith only [ht]
  have ht1 : 0 < t - 1 := sub_pos.mpr ht
  have ht2 : 0 < 2 * t - 1 := by linarith only [ht]
  have hα : 0 < α := div_pos (sub_pos.mpr ht') ht0
  have hβ : 0 ≤ β := (div_pos (sub_pos.mpr ht') ht1).le
  have htop (j : Fin 4) : 0 ≤ top j := by
    fin_cases j <;> norm_num [top, cons_val_two, cons_val_three]
  have hbottom (j : Fin 4) : 0 ≤ bottom j := by
    fin_cases j <;> norm_num [bottom, cons_val_two, cons_val_three]
  have hrow (i : Fin 4) :
      α * top i * (U i i) ^ 2 +
        bottom i * ((15 / 4) * (U i i - 6 / 5) ^ 2 + β * (1 - (3 / 2) * U i i) ^ 2) ≤
        residual U t i i := by
    have hfirst := gram_diag_ge hbottom (U - (6 / 5 : ℝ) • 1) i
    have hsecond := gram_diag_ge htop U i
    have hthird := gram_diag_ge hbottom (1 - (3 / 2 : ℝ) • U) i
    simp [sub_apply, smul_apply, smul_eq_mul] at hfirst hthird
    change _ ≤ (15 / 4) * gram bottom (U - (6 / 5 : ℝ) • 1) i i +
      α * gram top U i i + β * gram bottom (1 - (3 / 2 : ℝ) • U) i i
    linarith only [
      mul_le_mul_of_nonneg_left hfirst (show 0 ≤ (15 / 4 : ℝ) by norm_num),
      mul_le_mul_of_nonneg_left hsecond hα.le, mul_le_mul_of_nonneg_left hthird hβ]
  have hdiag (i : Fin 4) : 1 / 2 < U i i := by
    have hi := hU.diag_pos (i := i)
    simpa [sub_apply, smul_apply, smul_eq_mul, sub_pos] using hi
  have htop_row (i : Fin 4) (hi : top i = 1) (hj : bottom i = 0) :
      α / 4 < residual U t i i := by
    have hsq : (1 / 4 : ℝ) < (U i i) ^ 2 := by
      nlinarith only [hdiag i, sq_nonneg (U i i - 1 / 2)]
    exact lt_of_lt_of_le (by simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left hsq hα)
      (by simpa [hi, hj] using hrow i)
  have hbottom_row (i : Fin 4) (hi : top i = 0) (hj : bottom i = 1) :
      16 * β / (5 * (5 + 3 * β)) ≤ residual U t i i :=
    (bottom_diagonal_bound hβ (U i i)).trans (by simpa [hi, hj] using hrow i)
  have htrace := trace_residual_le hfeasible
  rw [trace, Fin.sum_univ_four] at htrace
  change residual U t 0 0 + residual U t 1 1 + residual U t 2 2 + residual U t 3 3 ≤ 4 / 5
    at htrace
  have hbudget : α / 2 + 32 * β / (5 * (5 + 3 * β)) < 4 / 5 := by
    have h0 := htop_row 0 (by norm_num [top]) (by norm_num [bottom])
    have h1 := htop_row 1 (by norm_num [top]) (by norm_num [bottom])
    have h2 := hbottom_row 2 (by norm_num [top, cons_val_two]) (by norm_num [bottom, cons_val_two])
    have h3 := hbottom_row 3 (by norm_num [top, cons_val_three]) (by norm_num [bottom, cons_val_three])
    calc
      _ = (α / 4 + α / 4) + (16 * β / (5 * (5 + 3 * β)) + 16 * β / (5 * (5 + 3 * β))) := by
        ring
      _ < (residual U t 0 0 + residual U t 1 1) + (residual U t 2 2 + residual U t 3 3) :=
        add_lt_add_of_lt_of_le (add_lt_add h0 h1) (add_le_add h2 h3)
      _ ≤ _ := by simpa [add_assoc] using htrace
  have hfactor : (5 + 3 * β) * (t - 1) = 2 * t - 1 := by
    dsimp [β]
    field_simp [ht1.ne']
    ring
  have hfrac : 32 * β / (5 * (5 + 3 * β)) = 32 * (4 / 3 - t) / (5 * (2 * t - 1)) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    rw [← hfactor]
    dsimp [β]
    field_simp [ht1.ne']
  rw [hfrac] at hbudget
  have hpoly :
      (4 / 5 - (α / 2 + 32 * (4 / 3 - t) / (5 * (2 * t - 1)))) *
        (6 * t * (2 * t - 1)) = 54 * t ^ 2 - 67 * t + 4 := by
    have hα_cancel : α / 2 * (6 * t * (2 * t - 1)) = 3 * (4 / 3 - t) * (2 * t - 1) := by
      dsimp [α]
      field_simp [ht0.ne']
      ring
    have hβ_cancel : 32 * (4 / 3 - t) / (5 * (2 * t - 1)) * (6 * t * (2 * t - 1)) =
        (192 / 5) * t * (4 / 3 - t) := by
      rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (by norm_num) ht2.ne')]
      ring
    rw [sub_mul, add_mul, hα_cancel, hβ_cancel]
    ring
  rw [← hpoly]
  exact mul_pos (sub_pos.mpr hbudget) (by positivity)

/-- With `1 < t < 4 / 3` and `U ≻ I/2`, feasibility at one frequency forces
`t > (67 + 5 √145)/108`. -/
theorem tau_lt_of_posSemidef {U : Mat4} {a b W t : ℝ}
    (hU : (U - (1 / 2 : ℝ) • 1).PosDef) (ht : 1 < t) (ht' : t < 4 / 3)
    (hfeasible : (pencil U a b W t).PosSemidef) : (67 + 5 * Real.sqrt 145) / 108 < t := by
  have hpoly := trace_gap_polynomial_pos_of_posSemidef hU ht ht' hfeasible
  have hright : 0 ≤ 108 * t - 67 := by linarith only [ht]
  have hsq : (5 * Real.sqrt 145) ^ 2 < (108 * t - 67) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith only [hpoly]
  have hlt := (sq_lt_sq₀ (by positivity) hright).mp hsq
  linarith only [hlt]

end Mhd.RankOneKypTraceGap
