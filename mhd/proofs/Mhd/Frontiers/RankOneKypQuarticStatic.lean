import Mhd.Frontiers.RankOneKypQuarticModel

/-! Exclusion of a static contact through price 77/20. -/

namespace Mhd.RankOneKypQuartic

open Set

noncomputable section

variable {A B t : ℝ}

private theorem static_diagonal (h : A * (g + t * B) = 1) (s : ℝ) :
    m₁₁ A B t s = s * (s * (g + t * B) - 3 + t * (A + 1 - s)^2) := by
  unfold m₁₁
  linear_combination (A - 2*s) * h

/-- At a static contact D(s)/s extends continuously to the right derivative. -/
private theorem static_slope (hf : Feasible A B t) (hA : 0 < A)
    (h : A * (g + t * B) = 1) : 15 ≤ t * (A * (28*A^2 + 13*A - 3)) := by
  let f := fun s : ℝ => (s * (g + t * B) - 3 + t * (A + 1 - s)^2) * m₂₂ B t s -
    t^2 * B * (2 * (A - s) + 1)^2
  have hc : ContinuousAt f 0 := by unfold f m₂₂; fun_prop
  have hz : 0 ≤ f 0 := by
    apply ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hd : s * f s = D A B t s := by
      rw [D, static_diagonal h]
      unfold f
      ring
    exact nonneg_of_mul_nonneg_right (hd.symm ▸ hf s hs.1.le) hs.1
  have he : 5 * A * f 0 = t * (A * (28*A^2 + 13*A - 3)) - 15 := by
    unfold f m₂₂ g
    unfold g at h
    linear_combination 5 * (-3 + t*(A+1)^2 - t*(2*A+1)^2) * h
  exact sub_nonneg.mp (he ▸ mul_nonneg (by positivity) hz)

private theorem static_lower (hA : 0 < A) (ht : 0 < t) (hc : t ≤ 77/20)
    (hs : 15 ≤ t * (A * (28*A^2 + 13*A - 3))) : 9/20 < A := by
  by_contra! hl
  have hu : A * (28*A^2 + 13*A - 3) ≤ 1917/500 := by
    rw [← sub_nonneg, show 1917/500 - A * (28*A^2 + 13*A - 3) =
      (9/20 - A) * (28*A^2 + 128*A/5 + 213/25) by ring]
    exact mul_nonneg (sub_nonneg.mpr hl) (by positivity)
  linarith only [hs, mul_le_mul_of_nonneg_left hu ht.le, hc]

private theorem static_upper (hA : 0 < A) (hl : 9/20 < A) (hu : A < 5/7)
    (hc : t ≤ 77/20) : 5/4 - 3*A + A*t*(A - 1/4)^2 < 0 := by
  have hq : 7700*A^2 - 385*A - 5692 < 0 := by
    linarith only [hA, pow_lt_pow_left₀ hu hA.le (by decide : (2 : ℕ) ≠ 0)]
  have he : 5/4 - 3*A + A*(77/20)*(A - 1/4)^2 =
      -307/10000 + (A - 9/20)*(7700*A^2 - 385*A - 5692)/2000 := by ring
  linarith only [he, mul_neg_of_pos_of_neg (sub_pos.mpr hl) hq,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hA.le) (sq_nonneg (A - 1/4))]

theorem Feasible.static_pos (hf : Feasible A B t) (hA : 0 < A) (hB : 0 < B)
    (ht : 0 < t) (hc : t ≤ 77/20) : 0 < D A B t 0 := by
  have hg : 0 < g := by norm_num [g]
  apply (hf 0 le_rfl).lt_of_ne
  intro hz
  rw [determinant_zero] at hz
  have h := sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_left (by positivity))
  have hl := static_lower hA ht hc (static_slope hf hA h)
  have hu : A < 5/7 := by
    unfold g at h
    linarith only [h, mul_pos hA (mul_pos ht hB)]
  have hn : m₁₁ A B t (5/4) < 0 := by
    rw [static_diagonal h]
    apply mul_neg_of_pos_of_neg (by norm_num)
    apply neg_of_mul_neg_right _ hA.le
    linarith only [h, static_upper hA hl hu hc]
  have hd := hf (5/4) (by norm_num)
  have hp : 0 < m₂₂ B t (5/4) := by unfold m₂₂; positivity
  exact (mul_neg_of_neg_of_pos hn hp).not_ge ((show 0 ≤ t^2 * B * (5/4) *
    (2 * (A - 5/4) + 1)^2 by positivity).trans (sub_nonneg.mp hd))

end
end Mhd.RankOneKypQuartic
