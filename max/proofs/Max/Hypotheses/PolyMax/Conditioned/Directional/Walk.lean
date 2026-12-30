import Max.Hypotheses.PolyMax.Angular

/-! # Short chains within a dyadic annulus

A transverse vector with a suitable sign connects any two directions
by two segments that stay away from the center. We use equal steps on
each segment so the loss in doubling is an absolute number of bits per
source, independent of the radius.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Directional

open NormedSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {r : ℝ} {u v : Space}

private theorem transverse (hr : 0 < r) (hu : ‖u‖ = r) (v : Space) :
    ∃ w : Space, ‖w‖ = r ∧ 0 ≤ ⟪u,w⟫ ∧ 0 ≤ ⟪w,v⟫ := by
  obtain ⟨F,e⟩ := Angular.Frame.through (norm_normalize (norm_pos_iff.mp (hr.trans_eq hu.symm)))
  let w := r • F.v
  have norm : ‖w‖ = r := by rw [show w = _ from rfl, norm_smul,Real.norm_of_nonneg hr.le,F.nv,mul_one]
  have orth : ⟪u,w⟫ = 0 := by
    have eq : ‖u‖ • F.u = u := by rw [e,norm_smul_normalize]
    rw [← eq]
    rw [real_inner_smul_left, show w = r • F.v from rfl, real_inner_smul_right,F.uv]
    ring
  rcases le_total 0 ⟪w,v⟫ with h|h
  · exact ⟨w,norm,orth.ge,h⟩
  exact ⟨-w,by rwa [norm_neg],by rw [inner_neg_right,orth,neg_zero],
    by rw [inner_neg_left]; exact neg_nonneg.mpr h⟩

private theorem segment_bounds (hr : 0 < r) (hu : r/2 ≤ ‖u‖) (hu' : ‖u‖ ≤ 2*r)
    (hv : r/2 ≤ ‖v‖) (hv' : ‖v‖ ≤ 2*r) (dot : 0 ≤ ⟪u,v⟫)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    r/4 ≤ ‖(1-t) • u + t • v‖ ∧ ‖(1-t) • u + t • v‖ ≤ 2*r := by
  have ht0 := sub_nonneg.mpr ht'
  have l : 0 ≤ ⟪(1-t) • u,t • v⟫ := by
    rw [real_inner_smul_left,real_inner_smul_right]
    positivity
  have a := norm_add_sq_real ((1-t) • u) (t • v)
  have b := norm_add_le ((1-t) • u) (t • v)
  rw [norm_smul,Real.norm_of_nonneg ht0, norm_smul,Real.norm_of_nonneg ht] at a b
  refine ⟨?_,by nlinarith [mul_le_mul_of_nonneg_left hu' ht0,mul_le_mul_of_nonneg_left hv' ht]⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [a]
  rcases le_total t (1/2) with h|h
  · have q : r/4 ≤ (1-t) * ‖u‖ :=
      (show r/4 = 1/2 * (r/2) by ring).le.trans (mul_le_mul (by linarith) hu (by positivity) ht0)
    nlinarith only [l,sq_nonneg (t * ‖v‖),pow_le_pow_left₀ (by positivity) q 2]
  have q : r/4 ≤ t * ‖v‖ :=
    (show r/4 = 1/2 * (r/2) by ring).le.trans (mul_le_mul h hv (by positivity) ht)
  nlinarith only [l,sq_nonneg ((1-t) * ‖u‖),pow_le_pow_left₀ (by positivity) q 2]

private theorem segment (hr : 0 < r) (hu : r/2 ≤ ‖u‖) (hu' : ‖u‖ ≤ 2*r)
    (hv : r/2 ≤ ‖v‖) (hv' : ‖v‖ ≤ 2*r) (dot : 0 ≤ ⟪u,v⟫) :
    ∃ a : ℕ → Space, a 0 = u ∧ a 128 = v ∧ ∀ j < 128,
      r/4 ≤ ‖a j‖ ∧ ‖a j‖ ≤ 2*r ∧ dist (a j) (a (j+1)) ≤ r/32 := by
  let a (j : ℕ) := (1-(j:ℝ)/128) • u + ((j:ℝ)/128) • v
  refine ⟨a,by simp [a],by norm_num [a],fun j hj => ?_⟩
  have hj' : (j:ℝ) ≤ 128 := by exact_mod_cast hj.le
  have h := segment_bounds hr hu hu' hv hv' dot (t := (j:ℝ)/128) (by positivity) (by linarith)
  refine ⟨h.1,h.2,?_⟩
  have eq : a j - a (j+1) = (1/128:ℝ) • (u-v) := by
    simp only [a,Nat.cast_add,Nat.cast_one]
    module
  rw [dist_eq_norm,eq,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/128)]
  linarith [norm_sub_le u v]

/-- Propagate any property by 256 short steps, using an initial and
final displacement whose lengths are within a factor of two. -/
theorem walk (hr : 0 < r) (hu : ‖u‖ = r) (hv : r/2 ≤ ‖v‖) (hv' : ‖v‖ ≤ 2*r)
    (P : ℕ → Space → Prop) (start : P 0 u)
    (step : ∀ k z w, r/4 ≤ ‖z‖ → ‖z‖ ≤ 2*r → dist z w ≤ r/32 → P k z → P (k+1) w) :
    P 256 v := by
  have apply_segment (a b : Space) (ha : r/2 ≤ ‖a‖) (ha' : ‖a‖ ≤ 2*r)
      (hb : r/2 ≤ ‖b‖) (hb' : ‖b‖ ≤ 2*r) (dot : 0 ≤ ⟪a,b⟫)
      (k : ℕ) (h : P k a) : P (k+128) b := by
    obtain ⟨z,h0,h1,hz⟩ := segment hr ha ha' hb hb' dot
    suffices ∀ j ≤ 128, P (k+j) (z j) by rw [← h1]; exact this 128 le_rfl
    intro j hj
    induction j with
    | zero => simpa only [h0,Nat.add_zero] using h
    | succ j ih =>
      obtain ⟨l,m,p⟩ := hz j hj
      exact step _ _ _ l m p (ih (by omega))
  obtain ⟨w,hw,a,b⟩ := transverse hr hu v
  exact apply_segment w v (by linarith) (by linarith) hv hv' b 128
    (apply_segment u w (by linarith) (by linarith) (by linarith) (by linarith) a 0 start)

end
end Max.Hypotheses.PolyMax.Conditioned.Directional
