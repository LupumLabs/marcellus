import Max.Hypotheses.Electrostatics.KernelInterpolationCauchy
import Mathlib.MeasureTheory.Function.L2Space

/-! # Weighted mixed derivatives in L²

Young's inequality on the normalized squares gives the Hölder estimate
for exponents 3 and 3/2. The normalizing constants are envelope bounds,
so they remain positive even when an envelope vanishes identically.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open MeasureTheory

set_option autoImplicit false
noncomputable section

private theorem young {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ^ 3 ≤ y * z ^ 2) : x ≤ (y + 2 * z) / 3 := by
  rw [← pow_le_pow_iff_left₀ hx (by positivity) (by decide : 3 ≠ 0)]
  refine h.trans ?_
  linarith only [show 0 ≤ (y + 8 * z) * (y - z) ^ 2 by positivity]

private theorem normalized {C U V W d p m : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hd : 0 ≤ d) (h : (C * d) ^ 3 ≤ p * m ^ 2) (hw : U * V ^ 2 ≤ (C * W) ^ 3) :
    d ^ 2 ≤ W ^ 2 / 3 * (p ^ 2 / U ^ 2 + 2 * (m ^ 2 / V ^ 2)) := by
  have hs : (d / W) ^ 3 ≤ p / U * (m / V) ^ 2 := by
    have hh : d ^ 3 * (U * V ^ 2) ≤ p * m ^ 2 * W ^ 3 := by
      calc
        _ ≤ d ^ 3 * (C * W) ^ 3 := by gcongr
        _ = (C * d) ^ 3 * W ^ 3 := by ring
        _ ≤ _ := by gcongr
    rw [div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    exact hh
  have hs₂ : ((d / W) ^ 2) ^ 3 ≤ (p / U) ^ 2 * ((m / V) ^ 2) ^ 2 := by
    rw [← mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hs _
  have hi := young (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) hs₂
  rw [div_pow, div_pow, div_pow, div_le_iff₀ (by positivity)] at hi
  exact hi.trans_eq (by ring)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

open scoped Topology in
theorem measurable_word {a : ℕ} {H : X → (Fin a → ℂ) → ℂ}
    (hH : ∀ x z, AnalyticAt ℂ (H x) z) (hm : ∀ z, AEStronglyMeasurable (fun x => H x z) μ)
    (l : List (Fin a)) (z : Fin a → ℂ) :
    AEStronglyMeasurable (fun x => wordDeriv (H x) l z) μ := by
  induction l generalizing z with
  | nil => exact hm z
  | cons i l ih =>
    let p (u : ℂ) := z + u • (Pi.single i 1 : Fin a → ℂ)
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℂ))
      (f := fun u x => u⁻¹ • (wordDeriv (H x) l (p u) - wordDeriv (H x) l z))
      (fun u => ((ih (p u)).sub (ih z)).const_smul u⁻¹) (Filter.Eventually.of_forall fun x => ?_)
    simpa only [p, zero_add, zero_smul, add_zero] using
      (hasDerivAt_word (hH x) i l z 0).tendsto_slope_zero

/-- The L² consequence of the cubed pointwise bound, with positive upper
bounds on the two envelope norms. -/
theorem interpolation_L2 {D : X → ℂ} {P M : X → ℝ} {C U V W : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hw : U * V ^ 2 ≤ (C * W) ^ 3) (hd : AEStronglyMeasurable D μ)
    (hp : MemLp P 2 μ) (hm : MemLp M 2 μ)
    (hu : (∫ x, P x ^ 2 ∂μ) ≤ U ^ 2) (hv : (∫ x, M x ^ 2 ∂μ) ≤ V ^ 2)
    (h : ∀ x, (C * ‖D x‖) ^ 3 ≤ P x * M x ^ 2) :
    MemLp D 2 μ ∧ Real.sqrt (∫ x, ‖D x‖ ^ 2 ∂μ) ≤ W := by
  let g x := W ^ 2 / 3 * (P x ^ 2 / U ^ 2 + 2 * (M x ^ 2 / V ^ 2))
  have hg : Integrable g μ := ((hp.integrable_sq.div_const _).add
    ((hm.integrable_sq.div_const _).const_mul _)).const_mul _
  have hle (x : X) : ‖D x‖ ^ 2 ≤ g x := normalized hU hV hW (norm_nonneg _) (h x) hw
  have hi : Integrable (fun x => ‖D x‖ ^ 2) μ :=
    hg.mono' (hd.norm.pow 2) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hle x)
  refine ⟨(memLp_two_iff_integrable_sq_norm hd).mpr hi,
    (Real.sqrt_le_left hW.le).mpr ((integral_mono hi hg hle).trans ?_)⟩
  unfold g
  rw [integral_const_mul, integral_add (hp.integrable_sq.div_const _)
    ((hm.integrable_sq.div_const _).const_mul _), integral_const_mul, integral_div, integral_div]
  have u := (div_le_one (by positivity : 0 < U ^ 2)).mpr hu
  have v := (div_le_one (by positivity : 0 < V ^ 2)).mpr hv
  calc
    _ ≤ W ^ 2 / 3 * (1 + 2 * 1) := by gcongr
    _ = _ := by ring

open Real in
private theorem growth {a L : ℕ} {N B t ρ : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hd : N + 2 * B ≤ 6 * L) (hr : ρ = t / (100 * a)) :
    3 * exp (2 * a * ρ * N - t * L / 2) * (4 * exp (2 * a * ρ * B)) ^ 2 ≤
      (ρ ^ a * (4 * (100 * a / t) ^ a * exp (-(t * L) / 8))) ^ 3 := by
  have cancel : ρ * (100 * a / t) = 1 := by rw [hr]; field_simp
  have hs : 2 * a * ρ = t / 50 := by rw [hr]; field_simp; ring
  have hc : ρ ^ a * (4 * (100 * a / t) ^ a * exp (-(t * L) / 8)) =
      4 * exp (-(t * L) / 8) := by
    rw [← mul_assoc, mul_left_comm (ρ ^ a), ← mul_pow, cancel, one_pow, mul_one]
  rw [hc, hs, mul_pow, mul_pow, ← exp_nat_mul, ← exp_nat_mul, mul_mul_mul_comm, ← exp_add]
  apply mul_le_mul (by norm_num) _ (exp_pos _).le (by positivity)
  apply exp_le_exp.mpr
  norm_num
  linarith [mul_le_mul_of_nonneg_left hd ht.le, show 0 ≤ t * L by positivity]

/-- Weighted derivative estimate at the radius `ρ = t/(100a)`. The product
and the unweighted factor can have different growth rates N and B. -/
theorem weighted_word_of_growth {a L : ℕ} {N B t ρ : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hd : N + 2 * B ≤ 6 * L) (hr : ρ = t / (100 * a))
    {F H : X → (Fin a → ℂ) → ℂ} {P M : X → ℝ}
    (hF : ∀ x z, AnalyticAt ℂ (F x) z) (hH : ∀ x z, AnalyticAt ℂ (H x) z)
    (h0 : ∀ x, ‖F x 0‖ ≤ 1)
    (hP : ∀ x z, (∀ i, ‖z i‖ ≤ 2 * ρ) → ‖F x z * H x z‖ ≤ P x)
    (hM : ∀ x z, (∀ i, ‖z i‖ ≤ 2 * ρ) → ‖H x z‖ ≤ M x)
    (hp : MemLp P 2 μ) (hm : MemLp M 2 μ)
    (hu : Real.sqrt (∫ x, P x ^ 2 ∂μ) ≤ 3 * Real.exp (2 * a * ρ * N - t * L / 2))
    (hv : Real.sqrt (∫ x, M x ^ 2 ∂μ) ≤ 4 * Real.exp (2 * a * ρ * B))
    (hf : AEStronglyMeasurable (fun x => F x 0) μ)
    (hh : ∀ z, AEStronglyMeasurable (fun x => H x z) μ) :
    MemLp (fun x => F x 0 * wordDeriv (H x) (List.finRange a) 0) 2 μ ∧
      Real.sqrt (∫ x, ‖F x 0 * wordDeriv (H x) (List.finRange a) 0‖ ^ 2 ∂μ) ≤
        4 * (100 * a / t) ^ a * Real.exp (-(t * L) / 8) := by
  have hρ : 0 < ρ := by rw [hr]; positivity
  exact interpolation_L2 (by positivity) (by positivity) (by positivity)
    (growth ha ht hd hr) (hf.mul (measurable_word hH hh _ _)) hp hm
    (Real.sqrt_le_iff.mp hu).2 (Real.sqrt_le_iff.mp hv).2
    (fun x => mixed_interpolation hρ (hF x) (hH x) (h0 x) (hP x) (hM x))

/-- Weighted derivative estimate at the radius `ρ = t/(100a)`. The hypotheses
on `P` and `M` are the two polydisk envelopes and their series growth bounds. -/
theorem weighted_word_L2 {a L d : ℕ} {t ρ : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hd : 8 * d ≤ L) (hr : ρ = t / (100 * a))
    {F H : X → (Fin a → ℂ) → ℂ} {P M : X → ℝ}
    (hF : ∀ x z, AnalyticAt ℂ (F x) z) (hH : ∀ x z, AnalyticAt ℂ (H x) z)
    (h0 : ∀ x, ‖F x 0‖ ≤ 1)
    (hP : ∀ x z, (∀ i, ‖z i‖ ≤ 2 * ρ) → ‖F x z * H x z‖ ≤ P x)
    (hM : ∀ x z, (∀ i, ‖z i‖ ≤ 2 * ρ) → ‖H x z‖ ≤ M x)
    (hp : MemLp P 2 μ) (hm : MemLp M 2 μ)
    (hu : Real.sqrt (∫ x, P x ^ 2 ∂μ) ≤ 3 * Real.exp (2 * a * ρ * (L + d) - t * L / 2))
    (hv : Real.sqrt (∫ x, M x ^ 2 ∂μ) ≤ 4 * Real.exp (2 * a * ρ * L))
    (hf : AEStronglyMeasurable (fun x => F x 0) μ)
    (hh : ∀ z, AEStronglyMeasurable (fun x => H x z) μ) :
    MemLp (fun x => F x 0 * wordDeriv (H x) (List.finRange a) 0) 2 μ ∧
      Real.sqrt (∫ x, ‖F x 0 * wordDeriv (H x) (List.finRange a) 0‖ ^ 2 ∂μ) ≤
        4 * (100 * a / t) ^ a * Real.exp (-(t * L) / 8) := by
  apply weighted_word_of_growth (N := L + (d : ℝ)) (B := L) ha ht _ hr hF hH h0 hP hM hp hm hu hv hf hh
  have h : 8 * (d : ℝ) ≤ L := by exact_mod_cast hd
  linarith [Nat.cast_nonneg (α := ℝ) L]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
