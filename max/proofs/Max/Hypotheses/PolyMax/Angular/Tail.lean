import Max.Hypotheses.PolyMax.Angular.Extraction

/-! # Uniform Taylor remainder for every physical ray -/

namespace Max.Hypotheses.PolyMax.Angular

open Complex Electrostatics
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ} {x b : Space}
  {t s ρ B : ℝ} {m : ℕ}

private theorem tail_bound {u : ℕ → ℂ} {v : ℂ} (hB : 0 ≤ B)
    (hs : |s| ≤ ρ) (hr : ρ ≤ 2) (series : HasSum (fun k => (s:ℂ)^k * u k) v)
    (decay : ∀ k, ‖u k‖ ≤ 16^m * B * (1/4)^k) (d : ℕ) :
    ‖v - ∑ k ∈ Finset.range d, (s:ℂ)^k * u k‖ ≤ 2 * 16^m * B * (ρ/4)^d := by
  have hρ := (abs_nonneg s).trans hs
  have geom := (hasSum_geometric_of_lt_one (r := (1/2 : ℝ))
    (by norm_num) (by norm_num)).mul_left (16^m * B * (ρ/4)^d)
  apply le_trans ((hasSum_nat_add_iff' d |>.mpr series).norm_le_of_bounded geom ?_)
  · norm_num
    exact le_of_eq (by ring)
  intro k
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ ρ^(k+d) * (16^m * B * (1/4)^(k+d)) :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs _) (decay _) (norm_nonneg _) (by positivity)
    _ = 16^m * B * (ρ/4)^d * (ρ/4)^k := by
      rw [mul_left_comm, ← mul_pow, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

/-- At scale t, the recurrence for the null contractions controls the
truncation error simultaneously for all rays and all smaller scales. -/
theorem remainder (ht : 0 < t) (far : ∀ i, 8*t ≤ dist x (p i))
    (hm : m = 2 * Fintype.card ι) (hB : 0 ≤ B)
    (init : (data p q x b t).Bounds m B)
    (hs : |s| ≤ ρ) (hr : ρ ≤ 2) (F : Frame) (d : ℕ) :
    ‖(⟪b, field p q (F.shift (s*t) x)⟫ : ℂ) -
      ∑ k ∈ Finset.range d, (s:ℂ)^k * (data p q x b t).radial F k‖ ≤
        2 * 16^m * B * (ρ/4)^d := by
  subst m
  have clear (i : ι) : |s*t| < dist x (p i) := by
    rw [abs_mul, abs_of_pos ht]
    nlinarith [far i]
  have away (i : ι) := dist_pos.mp ((abs_nonneg _).trans_lt (clear i))
  obtain ⟨eq,cont⟩ := F.reconstruct clear q b
  let D := data p q x b t
  let A (k : ℕ) (ζ : ℂ) := (s:ℂ)^k * D.moment k (F.proj ζ)
  have c (k : ℕ) (_ : k ∈ Finset.range d) : Continuous (A k) :=
    continuous_const.mul (D.continuous F k)
  have e : (∑ k ∈ Finset.range d, (s:ℂ)^k * D.radial F k) =
      mean (fun ζ => ∑ k ∈ Finset.range d, A k ζ) := by
    rw [mean, Real.circleAverage_fun_sum
      (fun k hk => (c k hk).continuousOn.circleIntegrable zero_le_one)]
    exact Finset.sum_congr rfl fun k _ =>
      (mean_mul ((s:ℂ)^k) (fun ζ => D.moment k (F.proj ζ))).symm
  rw [← eq, e, mean, mean, ← Real.circleAverage_fun_sub (cont.circleIntegrable zero_le_one)
    ((continuous_finsetSum _ c).continuousOn.circleIntegrable zero_le_one)]
  apply norm_mean_le
  intro ζ hζ
  let z := F.null ζ hζ
  have uz : ‖z.u‖ = 1 := F.nu
  have init' (k : ℕ) (hk : k < 2 * Fintype.card ι) :
      ‖z.componentMoment p q x b t k‖ ≤ B := by
    rw [← moment_eq away]
    exact init z uz k hk
  have series : HasSum (fun k => (s:ℂ)^k * D.moment k (F.proj ζ))
      (F.generating p q x b (s*t) ζ) := by
    apply (F.series clear q b hζ).congr_fun
    intro k
    rw [rescale, ← moment_eq away]
    rfl
  apply tail_bound hB hs hr series
  intro k
  change ‖(data p q x b t).moment k z.coord‖ ≤ _
  rw [moment_eq away]
  exact (z.component_recurrence uz ht far q b).decay hB init' k

end
end Max.Hypotheses.PolyMax.Angular
