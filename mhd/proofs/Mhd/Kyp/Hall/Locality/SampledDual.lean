import Mhd.Kyp.Hall.Locality.SampledTransfer

/-!
# Dual tests for local storage at a specified rate

Every signed rule reproducing one extra degree kills the sampled magnetic
gain. Positive weights detect the excess above its lower endpoint. The
charged residual forces an excess proportional to the inverse fourth power
of frequency, and the low-mode rigidity test can force more.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Mhd.HallCycle Real Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments RadiusBound

variable {m R : ℕ} [NeZero (2*m)] {B : Storage m} {l : ℝ}
  {w : Fin (m/2) → ℝ}

def gain (l : ℝ) (B : Storage m) (k : Fin (m/2)) :=
  2*l*gap (m := m) k*(tracePoly B).eval (node m k)/m

theorem gain_bounds (hm : 3 ≤ m) (hs : LiveSymm B) (hw : Weak 0 l B) (k : Fin (m/2)) :
    1 ≤ gain l B k ∧ gain l B k ≤ 7/5 ∧ 2*floorGain l (gap (m := m) k) ≤ gain l B k ∧
      15*(gain l B k)^2 ≤ 32*(l*gap (m := m) k)^2*(gain l B k-1) := by
  let h := gap (m := m) k
  let t := (tracePoly B).eval (node m k)
  have hm' : (0:ℝ) < m := by positivity
  have a : (2:ℝ)*m ≤ 4*l*h*t := by linarith only [(sampled_bounds hm hs hw k 0).1]
  have hl : l ≠ 0 := by intro he; rw [he] at a; linarith
  refine ⟨?_,?_,?_,?_⟩
  · rw [gain,le_div_iff₀ hm']
    linarith only [a]
  · rw [gain,div_le_iff₀ hm']
    exact (sampled_bounds hm hs hw k 0).2
  · rw [gain,le_div_iff₀ hm']
    linarith only [sampled_rigidity hm hs hw k]
  have b := (sampled_bounds hm hs hw k (15*t/(2*l*m))).1
  change (2-(l*(15*t/(2*l*m)))^2/15)*m ≤ l*(4*h-15*t/(2*l*m))*t at b
  have e : 15*t^2 ≤ 8*m*(2*l*h*t-m) := by
    rw [mul_sub l (4*h),show l*(15*t/(2*l*m)) = 15*t/(2*m) by field_simp] at b
    field_simp at b
    linarith only [b]
  change 15*(2*l*h*t/m)^2 ≤ 32*(l*h)^2*(2*l*h*t/m-1)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (l*h))]

open Polynomial

omit [NeZero (2*m)] in
theorem annihilate (hb : Radius R B) (hw : Moments (R/2+1) (node m) w) (l : ℝ) :
    ∑ i, w i * gain l B i = 0 := by
  let p := (1-X)*tracePoly B
  have hp : p.natDegree < R/2 + 1 + 1 := by
    have hc : (1-X : ℝ[X]).natDegree ≤ 1 := by
      exact natDegree_sub_le _ _ |>.trans (by simp)
    exact Nat.lt_succ_of_le ((natDegree_mul_le.trans
      (Nat.add_le_add hc (trace_degree hb))).trans (by omega))
  let a : Coeff (R/2+1) := fun i => p.coeff i.val
  have hv (x : ℝ) : value a x = (1-x)*(tracePoly B).eval x := by
    have h : value a x = p.eval x := by
      rw [eval_eq_sum_range' hp,← Fin.sum_univ_eq_sum_range]
      rfl
    rw [h]
    simp [p]
  have he (i) : gain l B i = l/m*value a (node m i) := by
    rw [gain,hv,gap]
    ring
  simp only [he,mul_left_comm (w _) (l/m),← Finset.mul_sum,hw.reproduce]
  rw [hv,sub_self,zero_mul,mul_zero]

/-- Excess gain on the positive part of any signed rule consumes the
entire available slack in its mass. -/
theorem dual (hm : 3 ≤ m) (hs : LiveSymm B) (hw : Weak 0 l B) (hb : Radius R B)
    (hr : Moments (R/2+1) (node m) w) :
    5 * ∑ i, max (w i) 0 * (gain l B i - 1) ≤ mass w - 6 := by
  have step (i) : 5*(max (w i) 0 * (gain l B i-1)) ≤
      |w i| - 6*w i + 5*(w i*gain l B i) := by
    rcases le_total 0 (w i) with h|h
    · rw [max_eq_left h,abs_of_nonneg h]
      exact le_of_eq (by ring)
    rw [max_eq_right h,abs_of_nonpos h]
    linarith only [mul_le_mul_of_nonpos_left (gain_bounds hm hs hw i).2.1 h]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => step i
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hr.total,
    annihilate hb hr l,mul_zero,mul_one,add_zero] at h
  exact h

theorem dual_rigidity (hm : 3 ≤ m) (hs : LiveSymm B) (hw : Weak 0 l B) (hb : Radius R B)
    (hr : Moments (R/2+1) (node m) w) :
    5 * ∑ i, max (w i) 0 * (2*floorGain l (gap (m := m) i) - 1) ≤ mass w - 6 := by
  refine le_trans ?_ (dual hm hs hw hb hr)
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (sub_le_sub_right (gain_bounds hm hs hw i).2.2.1 _)
      (le_max_right _ _)) (by norm_num)

/-- A finite-rate dual obstruction. The mass and every frequency in this
inequality depend solely on the sampled grid and the chosen rule. -/
theorem dual_rate (hm : 3 ≤ m) (hs : LiveSymm B) (hw : Weak 0 l B) (hb : Radius R B)
    (hr : Moments (R/2+1) (node m) w) :
    75 * ∑ i, max (w i) 0 / (gap (m := m) i)^2 ≤ 32*l^2*(mass w - 6) := by
  have step (i) : 15 * (max (w i) 0 / (gap (m := m) i)^2) ≤
      32*l^2 * (max (w i) 0*(gain l B i-1)) := by
    obtain ⟨a,_,_,b⟩ := gain_bounds hm hs hw i
    have h : 15 ≤ 32*(l*gap (m := m) i)^2*(gain l B i-1) := by
      linarith only [b,pow_le_pow_left₀ (by norm_num) a 2]
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos (gap_pos _))]
    linarith only [mul_le_mul_of_nonneg_left h (le_max_right (w i) 0)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => step i
  simp only [← Finset.mul_sum] at h
  linarith only [h,mul_le_mul_of_nonneg_left (dual hm hs hw hb hr) (sq_nonneg l)]

theorem mass_gt_six (hm : 3 ≤ m) (hs : LiveSymm B) (hw : Weak 0 l B) (hb : Radius R B)
    (hr : Moments (R/2+1) (node m) w) : 6 < mass w := by
  obtain ⟨j,hj⟩ : ∃ i, 0 < w i := by
    by_contra! h
    have h' := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    rw [hr.total] at h'
    norm_num at h'
  have hp : 0 < ∑ i, max (w i) 0 / (gap (m := m) i)^2 := by
    refine Finset.sum_pos' (fun i _ => div_nonneg (le_max_right _ _) (sq_nonneg _))
      ⟨j,Finset.mem_univ _,div_pos (hj.trans_le (le_max_left _ _)) (sq_pos_of_pos (gap_pos _))⟩
  exact sub_pos.mp (pos_of_mul_pos_right
    ((mul_pos (by norm_num) hp).trans_le (dual_rate hm hs hw hb hr)) (by positivity))

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
