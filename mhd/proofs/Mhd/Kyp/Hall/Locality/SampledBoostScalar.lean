import Mhd.Certificates.Polynomial.ChebyshevGrowth
import Mhd.Kyp.Hall.Locality.SampledDilation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Improving the sampled tolerance with extra degrees

Rescale the interval from -1 to the first live cosine onto [-1,1].
The missing constant mode maps to 1 + 2 tan²(π/m). A Chebyshev
polynomial of degree h on this new interval increases the value at
the constant mode by a factor of at least 1 + 18(h/m)² while keeping
the absolute values at every live sample at most one.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Polynomial Polynomial.Chebyshev Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments

variable {m d h : ℕ} {η : ℝ}

/-- Outside the interval the first differences grow at least linearly. -/
theorem chebyshev_growth {x : ℝ} (hx : 0 ≤ x) (h : ℕ) :
    1+(h:ℝ)^2*x ≤ (T ℝ h).eval (1+x) :=
  Mhd.Certificates.Polynomial.chebyshev_growth hx h

private theorem half_angle (hm : 3 ≤ m) : π/m < π/2 :=
  div_lt_div_of_pos_left pi_pos (by norm_num) (by exact_mod_cast (show 2 < m by omega))

private theorem mapped_node (hm : 3 ≤ m) (i : Fin (m/2)) :
    |(1+tan (π/m)^2)*(node m i+1)-1| ≤ 1 := by
  have hm' : 0 < m := by omega
  have hc : 0 < cos (π/m) := cos_pos_of_mem_Ioo
    ⟨by linarith only [pi_pos,show 0 < π/m by positivity],half_angle hm⟩
  have ht : 2*(π/m) ≤ angle m i := by
    rw [angle,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (by positivity))) (by positivity)
  have hu := cos_le_cos_of_nonneg_of_le_pi (by positivity) (angle_mem i).2 ht
  rw [cos_two_mul] at hu
  have he : (1+tan (π/m)^2)*cos (π/m)^2 = 1 := by
    rw [tan_eq_sin_div_cos,div_pow,add_mul,div_mul_cancel₀ _ (by positivity),one_mul,
      add_comm,sin_sq_add_cos_sq]
  rw [abs_le]
  constructor
  · have hl : 0 ≤ node m i+1 := by unfold node; linarith only [neg_one_le_cos (angle m i)]
    linarith only [mul_nonneg (by positivity : 0 ≤ 1+tan (π/m)^2) hl]
  unfold node
  linarith only [he,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1+tan (π/m)^2)]

/-- Multiplying by the normalized Chebyshev polynomial retains the
full exterior value, for any input tolerance and any extra degree. -/
theorem boost_chebyshev (hm : 3 ≤ m) (hp : PassesAt m d η) (h : ℕ) :
    PassesAt m (d+h) (η/(T ℝ h).eval (1+2*tan (π/m)^2)) := by
  let a := 1+tan (π/m)^2
  let b := (T ℝ h).eval (1+2*tan (π/m)^2)
  have hb : 0 < b := lt_of_lt_of_le (by positivity) (chebyshev_growth
    (show 0 ≤ 2*tan (π/m)^2 by positivity) h)
  let q : ℝ[X] := (T ℝ h).comp (C a*(X+1)-1)
  have hq : q.natDegree ≤ h := by
    refine natDegree_comp_le.trans ?_
    rw [natDegree_T,Int.natAbs_natCast]
    refine (Nat.mul_le_mul_left h (show (C a*(X+1)-1).natDegree ≤ 1 from ?_)).trans
      (Nat.mul_one h).le
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
      ((natDegree_add_le _ _).trans (by simp))) (by simp))
  have hq₁ : q.eval 1 = b := by
    simp only [q,eval_comp,eval_sub,eval_one,eval_mul,eval_C,eval_add,eval_X]
    unfold a b
    congr 1
    ring
  have hq' (i) : |q.eval (node m i)| ≤ 1 := by
    simp only [q,eval_comp,eval_sub,eval_one,eval_mul,eval_C,eval_add,eval_X]
    obtain ⟨hl,hu⟩ := abs_le.mp (mapped_node hm i)
    rw [← cos_arccos hl hu,T_real_cos]
    exact abs_cos_le_one _
  obtain ⟨p,hp₁,hs⟩ := hp
  obtain ⟨r,hr⟩ := (((Harmonics.of_coeff p).mul (Harmonics.of_polynomial hq)).scale (1/b)).to_coeff
  refine ⟨r,?_,?_⟩
  · simpa only [cos_zero,hp₁,hq₁,one_mul,one_div,inv_mul_cancel₀ hb.ne'] using hr 0
  intro i
  rw [node,hr,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1/b)]
  rw [one_div,← div_eq_inv_mul]
  exact div_lt_div_of_pos_right ((mul_le_of_le_one_right (abs_nonneg _) (hq' i)).trans_lt
    (hs i)) hb

/-- A purely rational improvement uniform in the old degree and tolerance. -/
theorem boost_at (hm : 3 ≤ m) (hp : PassesAt m d η) (h : ℕ) :
    PassesAt m (d+h) (η/(1+18*((h:ℝ)/m)^2)) := by
  have hm' : 0 < m := by omega
  have hπ : 3 < π := by
    have hs := sin_lt (show 0 < π/6 by positivity)
    rw [sin_pi_div_six] at hs
    linarith only [hs]
  have ht : 3/(m:ℝ) ≤ tan (π/m) :=
    (div_le_div_of_nonneg_right hπ.le (by positivity)).trans
      (le_tan (by positivity) (half_angle hm))
  have hb : 1+18*((h:ℝ)/m)^2 ≤ (T ℝ h).eval (1+2*tan (π/m)^2) := by
    refine le_trans ?_ (chebyshev_growth (by positivity) h)
    rw [show 18*((h:ℝ)/m)^2 = (h:ℝ)^2*(2*(3/(m:ℝ))^2) by ring]
    gcongr
  obtain ⟨a,ha,hs⟩ := boost_chebyshev hm hp h
  obtain ⟨p,_,hp⟩ := hp
  exact ⟨a,ha,fun i => (hs i).trans_le (div_le_div_of_nonneg_left
    ((abs_nonneg _).trans (hp i).le) (by positivity) hb)⟩

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
