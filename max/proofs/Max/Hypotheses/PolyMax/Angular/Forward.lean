import Max.Hypotheses.PolyMax.Angular.Bridge
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Forward control up to half the distance to the sites -/

namespace Max.Hypotheses.PolyMax.Angular

open Complex Electrostatics Doubling NormedSpace
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

/-- Sum the recurrence directly to reach the endpoint where the coarser
coefficient majorant would cease to be summable. -/
theorem sum_bound {m : ℕ} {u : ℕ → ℂ} {s v : ℂ} {B : ℝ}
    (h : Recurrence (1/8) m u) (hs : ‖s‖ ≤ 4) (ne : s ≠ 0)
    (hB : 0 ≤ B) (init : ∀ k < m, ‖u k‖ ≤ B)
    (series : HasSum (fun k => s^k * u k) v) :
    2 * ‖v‖ ≤ 16^m * B := by
  induction h generalizing B v with
  | zero =>
    have eq : v = 0 := series.unique (by simp)
    simpa [eq] using hB
  | @step u m z hz _ ih =>
    have init' (k : ℕ) (hk : k < m) : ‖diff z u k‖ ≤ 9/8 * B := by
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      exact (add_le_add (init _ (Nat.succ_lt_succ hk))
        (mul_le_mul hz (init k (by omega)) (norm_nonneg _) (by norm_num))).trans_eq (by ring)
    let v' := (v - u 0) / s - z * v
    have next : HasSum (fun k => s^k * diff z u k) v' := by
      have start := (hasSum_nat_add_iff' 1).mpr series
      simp only [Finset.sum_range_one,pow_zero,one_mul] at start
      apply ((start.div_const s).sub (series.mul_left z)).congr_fun
      intro k
      simp only [diff,pow_succ]
      field_simp
    have step := ih (by positivity) init' next
    have first := init 0 (Nat.succ_pos _)
    have top : ‖v‖ ≤ B + 4 * ‖v'‖ + 4 * (1/8) * ‖v‖ := by
      conv_lhs =>
        rw [show v = u 0 + s * v' + s * z * v by unfold v'; field_simp; ring]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
      · rw [norm_mul]
        exact add_le_add first (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
      · rw [norm_mul,norm_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hs hz (norm_nonneg _) (by norm_num))
          (norm_nonneg _)
    have le : B ≤ 16^m * B := le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num))
    rw [pow_succ]
    linarith

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ} {x b : Space}
  {t W : ℝ}

/-- A bound on a ball of radius t propagates to radius 4t with a cost
depending only on the number of sites. -/
theorem quadruple (ht : 0 < t) (far : ∀ i, 8*t ≤ dist x (p i))
    (small : ∀ y, dist y x ≤ t → |⟪b,field p q y⟫| ≤ W)
    (y : Space) (hy : dist y x ≤ 4*t) :
    |⟪b,field p q y⟫| ≤ (2^132)^Fintype.card ι * W := by
  have center := small x (by simpa using ht.le)
  have hW := (abs_nonneg _).trans center
  by_cases hyx : y = x
  · rw [hyx]
    exact center.trans (le_mul_of_one_le_left hW (one_le_pow₀ (by norm_num)))
  let s := ‖y-x‖ / t
  have ps : 0 < s := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyx)) ht
  have hs : s ≤ 4 := (div_le_iff₀ ht).mpr (by rwa [← dist_eq_norm])
  have clear (i : ι) : |s*t| < dist x (p i) := by
    rw [abs_of_pos (mul_pos ps ht)]
    nlinarith [far i]
  obtain ⟨F,hF⟩ := Frame.through (norm_normalize (sub_ne_zero.mpr hyx))
  have e : F.shift (s*t) x = y := by
    rw [Frame.shift, hF, show s*t = ‖y-x‖ from div_mul_cancel₀ _ ht.ne',
      norm_smul_normalize, add_sub_cancel]
  let m := 2 * Fintype.card ι
  let B := 2 * (2^62)^m * W
  have bound : (data p q x b t).Bounds m B := control ht far rfl hW small
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← e, ← (F.reconstruct clear q b).1]
  apply norm_mean_le
  intro ζ hζ
  let z := F.null ζ hζ
  have away (i : ι) := dist_pos.mp ((abs_nonneg _).trans_lt (clear i))
  have init (k : ℕ) (hk : k < m) : ‖z.componentMoment p q x b t k‖ ≤ B := by
    rw [← moment_eq away]
    exact bound z F.nu k hk
  have series : HasSum (fun k => (s:ℂ)^k * z.componentMoment p q x b t k)
      (F.generating p q x b (s*t) ζ) :=
    (F.series clear q b hζ).congr_fun fun k => (rescale p q x b z s t k).symm
  have res := sum_bound (z.component_recurrence F.nu ht far q b)
    (by rwa [Complex.norm_of_nonneg ps.le]) (ofReal_ne_zero.mpr ps.ne')
    (show 0 ≤ B from by unfold B; positivity) init series
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp
  apply res.trans_eq
  unfold B m
  rw [pow_mul, pow_mul, show (2:ℝ)^132 = 16^2 * (2^62)^2 by norm_num, mul_pow]
  ring

end
end Max.Hypotheses.PolyMax.Angular
