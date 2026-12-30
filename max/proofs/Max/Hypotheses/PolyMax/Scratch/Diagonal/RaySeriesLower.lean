import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesProduct

/-! # Effective lower bound for each isolated physical base

One normalized product over the other distinct bases suffices for
each singleton. Every other tie is allowed. This bound does not
apply to a single label inside a repeated cancelling base.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesLower

open RaySeriesFrame RaySeriesProduct RayRationalFrame Resolution.SplitScale
set_option autoImplicit false
noncomputable section

theorem weight {r H t z u C : ℝ} (q : ℝ) (rp : 0 < r) (hp : 0 < H)
    (up : 0 ≤ u) (cp : 0 < C) (hi : H ≤ 5*r)
    (axis : r ≤ 2*|z|) (rise : t ≤ C * H * u) :
    t * |q| / (1250*C*r^3) ≤ |q*z / H^3| * u := by
  rw [abs_div,abs_mul,abs_of_pos (pow_pos hp 3),div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ rp
  calc
    _ ≤ (C*H*u) * |q| * H^3 * (2*|z|) := by
      gcongr
    _ = (2*C*u*|q| * |z|) * H^4 := by ring
    _ ≤ (2*C*u*|q| * |z|) * (5*r)^4 := by gcongr
    _ = _ := by ring

theorem big (x y : Space) : ∃ k : Fin 3, dist x y ≤ 2*|(x-y) k| := by
  obtain ⟨k,_,top⟩ := Finset.exists_max_image Finset.univ (fun j => |(x-y) j|)
    Finset.univ_nonempty
  refine ⟨k,le_of_sq_le_sq ?_ (by positivity)⟩
  have h (j) := pow_le_pow_left₀ (abs_nonneg _) (top j (Finset.mem_univ _)) 2
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,mul_pow]
  simp only [sq_abs] at h ⊢
  linarith only [h 0,h 1,h 2,sq_nonneg ((x-y) k)]

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {a : Key n}
  {x : Space} {f : Chart n}

theorem rise (h : Fits p f x) (i : Fin n) :
    gap p x ≤ 2 * lengthAt p f i x * defect p f i x := by
  have lo := length_pos h.pos i
  have lead : height p f x ≤ lengthAt p f i x - dist x (p i) := by
    rw [lengthAt]
    linarith only [dist_triangle x (p f.1) (p i),h.upper]
  apply (nearest p x f.1).trans
  apply h.upper.trans
  apply (mul_le_mul_of_nonneg_left lead (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [defect]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (bound h i).1.le
    (show 0 ≤ dist x (p i) from dist_nonneg)]

theorem actual (h : Ready p q a x) (i : Fin n)
    (unique : ∀ j, defect p a.1 j x = defect p a.1 i x → j = i) :
    gap p x * |q i| / (2500 * dist x (p i)^3) * separated (bases p a.1 x) i ≤
      pivot p q a x := by
  obtain ⟨k,large⟩ := big x (p i)
  have r := h.cone.pos.trans_le (h.cone.lower.trans (h.cone.near i))
  refine le_trans ?_ (single h i unique k)
  have pay := weight (q i) r (length_pos h.cone.pos i)
    (inside h.cone i).1.le
    (by norm_num : (0:ℝ) < 2) (bound h.cone i).2 large (rise h.cone i)
  rw [show (1250:ℝ)*2 = 2500 by norm_num] at pay
  exact mul_le_mul_of_nonneg_right pay (nonnegative _ _)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesLower
