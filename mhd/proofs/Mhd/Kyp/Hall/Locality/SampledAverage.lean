import Mhd.Kyp.Hall.Locality.SampledDilation

/-!
# Averaging inward shifts

All shifts share one quadrature function. The sine multiplier of the
average is small even though a single shift may have a large sine part.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Finset

variable {m d e : ℕ} {f g : ℝ → ℝ} {η δ : ℝ}

theorem Harmonics.mono (hf : Harmonics d f) (h : d ≤ e) : Harmonics e f := by
  induction hf with
  | wave k hk => exact wave k (hk.trans h)
  | add _ _ a b => exact a.add b
  | scale a _ b => exact b.scale a

theorem average {s : Finset ℕ} {w : ℕ → ℝ}
    (hf : Good η m f) (hg : ∀ i : ℕ, i < m → |g (point m i)| ≤ 4)
    (hd : ∀ k ∈ s, Harmonics d (fun t => f t*cos (k*t) + g t*sin (k*t)))
    (hw : ∀ i, 0 ≤ w i) (hu : ∑ i ∈ s, w i = 1)
    (hs : ∀ t : ℝ, |∑ i ∈ s, w i*sin (i*t)| ≤ δ) : PassesAt m d (η+4*δ) := by
  let F (i : ℕ) (t : ℝ) := w i*(f t*cos (i*t) + g t*sin (i*t))
  apply passes_of_good (Harmonics.sum s F fun k hk => (hd k hk).scale _)
  refine ⟨by simpa [F,hf.1] using hu,?_⟩
  intro i hi him
  let t := point m i
  have hc : |∑ j ∈ s, w j*cos (j*t)| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hu.le)
    intro j _
    rw [abs_mul,abs_of_nonneg (hw j)]
    exact mul_le_of_le_one_right (hw j) (abs_cos_le_one _)
  have he : ∑ j ∈ s, F j t =
      f t*(∑ j ∈ s, w j*cos (j*t)) + g t*(∑ j ∈ s, w j*sin (j*t)) := by
    rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by unfold F; ring
  change |∑ j ∈ s, F j t| < _
  rw [he]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  exact add_lt_add_of_lt_of_le
    ((mul_le_of_le_one_right (abs_nonneg _) hc).trans_lt (hf.2 i hi him))
    (mul_le_mul (hg i him) (hs t) (abs_nonneg _) (by norm_num))

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
