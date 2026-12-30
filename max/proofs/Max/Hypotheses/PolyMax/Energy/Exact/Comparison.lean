import Max.Hypotheses.PolyMax.Energy.Exact.Kato

/-! # A pointwise comparison uniform at all field zeros

Write r = √(ρ² + δ), g = r^(3/4). Subtracting 16 δ^(1/8) (Δg + g r²)
from Δr leaves a function bounded above by Δρ on the regular domain
and by zero on the rest of the complement of the sites.
-/

namespace Max.Hypotheses.PolyMax.Energy.Exact

open Electrostatics Filter Topology Laplacian Ratio

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {δ : ℝ}

def correction (p : Fin n → Space) (q : Fin n → ℝ) (δ : ℝ) (x : Space) : ℝ :=
  (Δ (power p q δ)) x + power p q δ x * approx p q δ x ^ 2

private theorem quarter {r : ℝ} (hr : 0 < r) :
    (r^2) ^ (1/8 : ℝ) = r ^ (1/4 : ℝ) := by
  rw [← Real.rpow_natCast_mul hr.le, show (↑(2:ℕ) : ℝ) * (1/8) = 1/4 by norm_num]

private theorem scale {r : ℝ} (hr : 0 < r) (hδ : 0 < δ) (h : δ ≤ r^2) :
    δ / r^2 * r ^ (1/4 : ℝ) ≤ δ ^ (1/8 : ℝ) := by
  have h₁ := div_le_one_of_le₀ h (sq_nonneg r)
  have h₂ := Real.self_le_rpow_of_le_one (div_nonneg hδ.le (sq_nonneg r)) h₁
    (show (1/8 : ℝ) ≤ 1 by norm_num)
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ r ^ (1/4 : ℝ))).trans_eq ?_
  rw [← quarter hr, ← Real.mul_rpow (by positivity) (by positivity),
    div_mul_cancel₀ _ (by positivity)]

private theorem scalar {s r G D A B : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) (hδ : 0 < δ) (eq : r^2 = s^2 + δ)
    (hG : 0 ≤ G) (hD : 0 ≤ D) (k : G ≤ 3 * s * (D + s^3))
    (lap : A = s / r * D + δ / r^2 * (G / r))
    (pow : r ^ (1/4 : ℝ) * B = 3/4 * A - 3/16 * ((s / r)^2 * (G / r)) + r^3) :
    A ≤ 16 * r ^ (1/4 : ℝ) * B ∧ A - 16 * δ ^ (1/8 : ℝ) * B ≤ D := by
  have sr : s ≤ r := by nlinarith
  have a := div_le_one_of_le₀ sr hr.le
  have au := div_nonneg hs hr.le
  have lo : s/r * D ≤ A := lap.symm ▸ le_add_of_nonneg_right (by positivity)
  have hA := (mul_nonneg au hD).trans lo
  have g : G / r ≤ 3 * (A + r^3) := by
    calc
      _ ≤ 3 * s * (D + s^3) / r := div_le_div_of_nonneg_right k hr.le
      _ = 3 * (s/r * D + s/r * s^3) := by ring
      _ ≤ _ := by
        have small := (mul_le_of_le_one_left (by positivity : 0 ≤ s^3) a).trans
          (pow_le_pow_left₀ hs sr 3)
        gcongr
  have b := (mul_le_of_le_one_left (by positivity : 0 ≤ G/r)
    (pow_le_one₀ au a : (s/r)^2 ≤ 1)).trans g
  have bound : 3 * (A + r^3) ≤ 16 * r ^ (1/4 : ℝ) * B := by
    linarith only [pow, b, pow_nonneg hr.le 3]
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_right
    ((show 0 ≤ 3 * (A + r^3) by positivity).trans bound) (by positivity)
  refine ⟨le_trans (by linarith [pow_nonneg hr.le 3]) bound, sub_le_iff_le_add.mpr ?_⟩
  rw [lap]
  refine add_le_add (mul_le_of_le_one_left hD a) ?_
  calc
    _ ≤ δ / r^2 * (16 * r ^ (1/4 : ℝ) * B) :=
      mul_le_mul_of_nonneg_left (g.trans bound) (by positivity)
    _ = 16 * (δ / r^2 * r ^ (1/4 : ℝ)) * B := by ring
    _ ≤ _ := by
      have := scale hr hδ (by linarith [sq_nonneg s])
      gcongr

private theorem regular (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0)
    (hv : 0 < Kelvin.potential p q x) (hδ : 0 < δ) :
    (Δ (approx p q δ)) x ≤ 16 * (approx p q δ x) ^ (1/4 : ℝ) * correction p q δ x ∧
    (Δ (approx p q δ)) x - 16 * δ ^ (1/8 : ℝ) * correction p q δ x ≤ (Δ (ratio p q)) x := by
  have h := chain away nz hv.ne' hδ
  have hr := approx_pos p q hδ x
  refine scalar (s := ratio p q x) (div_nonneg (norm_nonneg _) hv.le) hr hδ
    (Real.sq_sqrt (by positivity)) (sq_nonneg _) (laplacian_ratio_nonneg away nz hv)
    (kato away nz hv) h.1 ?_
  rw [correction, mul_add, h.2, ← mul_assoc _ (power p q δ x), power, ← Real.rpow_add hr,
    show (1/4 : ℝ) + 3/4 = 1 by norm_num, Real.rpow_one]
  ring

private theorem bound [NeZero n] (hq : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) (hδ : 0 < δ) :
    (Δ (approx p q δ)) x ≤ 16 * (approx p q δ x) ^ (1/4 : ℝ) * correction p q δ x := by
  have hv := (potential_pos hq away).ne'
  have f := smooth away hv hδ
  have g := power_smooth away hv hδ
  have c : ContinuousAt (correction p q δ) x :=
    (laplacian_continuousAt g).add (g.continuousAt.mul (f.continuousAt.pow 2))
  have d : ContinuousAt (fun y => 16 * (approx p q δ y) ^ (1/4 : ℝ) * correction p q δ y) x :=
    (continuousAt_const.mul (f.continuousAt.rpow_const (Or.inr (by norm_num)))).mul c
  by_contra! neg
  have flat : approx p q δ =ᶠ[𝓝 x] fun _ => smoothNorm δ 0 := by
    filter_upwards [d.eventually_lt (laplacian_continuousAt f) neg,
      eventually_all.mpr fun i => eventually_ne_nhds (away i)] with y hy off
    by_cases zero : field p q y = 0
    · simp [approx,ratio,zero]
    exact False.elim (hy.not_ge (regular off zero (potential_pos hq off) hδ).1)
  have flat' : power p q δ =ᶠ[𝓝 x] fun _ => (smoothNorm δ 0) ^ (3/4 : ℝ) :=
    flat.mono fun _ h => congrArg (fun r : ℝ => r ^ (3/4 : ℝ)) h
  rw [correction, (InnerProductSpace.laplacian_congr_nhds flat).eq_of_nhds,
    (InnerProductSpace.laplacian_congr_nhds flat').eq_of_nhds,
    InnerProductSpace.laplacian_const, InnerProductSpace.laplacian_const,
    Pi.zero_apply, zero_add, power] at neg
  have := approx_pos p q hδ x
  exact neg.not_ge (by positivity)

/-- The same error bound holds at every field zero, with zero in place of Δρ. -/
theorem comparison [NeZero n] (hq : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) (hδ : 0 < δ) :
    (Δ (approx p q δ)) x - 16 * δ ^ (1/8 : ℝ) * correction p q δ x ≤
      if field p q x = 0 then 0 else (Δ (ratio p q)) x := by
  split_ifs with h
  · have e : δ = approx p q δ x ^ 2 := by
      simp [approx, smoothNorm, ratio, h, Real.sq_sqrt hδ.le]
    rw [sub_nonpos, congrArg (fun r : ℝ => r ^ (1/8 : ℝ)) e, quarter (approx_pos p q hδ x)]
    exact bound hq away hδ
  exact (regular away h (potential_pos hq away) hδ).2

end
end Max.Hypotheses.PolyMax.Energy.Exact
