import Mhd.Certificates.Polynomial.Endpoint
import Mhd.Kyp.Hall.Locality.SampledBoostScalar

/-!
# The first node of a minimum-mass rule

Raise just the first cap. A polynomial bounded at every other node
forces the new minimizing support to contain the first node. The
positive sign there lets us test arbitrary rules with a signed penalty.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Finset Polynomial Polynomial.Chebyshev Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments
open Mhd.Certificates.Polynomial.SignedMoments.Exchange

variable {m d : ℕ}

private theorem first_gap {k j : Fin (m/2)} (hk : k.val = 0) (hj : j.val = 1) :
    8/(m:ℝ)^2 < node m k - node m j := by
  have hm : 4 ≤ m := by omega
  let t := π/m
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ π/4 := div_le_div_of_nonneg_left pi_pos.le (by norm_num)
    (by exact_mod_cast hm)
  have hs : 2/(m:ℝ) < sin t := by
    convert mul_lt_sin ht (by linarith) using 1
    unfold t
    field_simp
  have hu : sin t ≤ sin (3*t) := by
    rcases le_total (3*t) (π/2) with h | h
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith)
    rw [← sin_pi_sub (3*t)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have he : node m k - node m j = 2*sin (3*t)*sin t := by
    rw [node,node,cos_sub_cos,show angle m k = 2*t by unfold t angle; rw [hk]; push_cast; ring,
      show angle m j = 4*t by unfold t angle; rw [hj]; push_cast; ring,
      show (2*t+4*t)/2 = 3*t by ring,show (2*t-4*t)/2 = -t by ring,sin_neg]
    ring
  rw [he,show 8/(m:ℝ)^2 = 2*(2/m)*(2/m) by ring]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (hs.trans_le hu)
    (by norm_num : (0:ℝ) < 2)) (by positivity) |>.trans
      (mul_lt_mul_of_pos_left hs (mul_pos (by norm_num) ((by positivity : 0 < 2/(m:ℝ)).trans
        (hs.trans_le hu))))

/-- A signed first-node estimate with a mass deficit term. The factor
8(d/m)² stays positive on every proportional degree scale. -/
theorem first_weight_stability (hd : 0 < d) (hu : d < m/2)
    (k : Fin (m/2)) (hk : k.val = 0) :
    ∃ v, Moments d (node m) v ∧ ∀ w, Moments d (node m) w →
      mass v + 8*((d:ℝ)/m)^2*(2/(node m k+1))^d ≤ mass w + 8*((d:ℝ)/m)^2*w k := by
  have hm : 4 ≤ m := by omega
  let j : Fin (m/2) := ⟨1,by omega⟩
  let b := node m j
  have hgap : 8/(m:ℝ)^2 < node m k-b := first_gap hk rfl
  have hb : b < node m k := sub_pos.mp ((by positivity : 0 < 8/(m:ℝ)^2).trans hgap)
  let f : ℝ[X] := (T ℝ d).comp (X-C b+1)
  have hf : f.natDegree ≤ d := by
    refine natDegree_comp_le.trans ?_
    rw [natDegree_T,Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left d ((natDegree_add_le _ _).trans (by simp))).trans
      (Nat.mul_one d).le
  have hprobe (i : Fin (m/2)) (hi : i ≠ k) : |f.eval (node m i)| ≤ 1 := by
    have hi' : node m i ≤ b := (node_strict m).antitone
      (show j ≤ i by have : i.val ≠ k.val := fun h => hi (Fin.ext h); change 1 ≤ i.val; omega)
    have hl : -1 ≤ node m i-b+1 := by
      linarith only [neg_one_le_cos (angle m i),node_lt_one j,
        show node m i = cos (angle m i) from rfl,show b = node m j from rfl]
    simp only [f,eval_comp,eval_add,eval_sub,eval_one,eval_X,eval_C]
    rw [← cos_arccos hl (by linarith only [hi']),T_real_cos]
    exact abs_cos_le_one _
  have he : 1+8*((d:ℝ)/m)^2 < f.eval (node m k) := by
    simp only [f,eval_comp,eval_add,eval_sub,eval_one,eval_X,eval_C]
    rw [add_comm (node m k-b),show 8*((d:ℝ)/m)^2 = (d:ℝ)^2*(8/(m:ℝ)^2) by ring]
    exact (add_lt_add_right (mul_lt_mul_of_pos_left hgap (by positivity : 0 < (d:ℝ)^2)) 1).trans_le
      (chebyshev_growth (sub_nonneg.mpr hb.le) d)
  have h := endpoint_stability (node_injective m) node_lt_one
    (fun i hi => node_strict m (show k < i by
      have : i.val ≠ k.val := fun h => hi (Fin.ext h)
      omega))
    (fun i => neg_one_le_cos (angle m i)) ((neg_one_le_cos (angle m j)).trans_lt hb)
    (by simpa using hu : d < Fintype.card (Fin (m/2))) (by positivity : 0 < 8*((d:ℝ)/m)^2)
    hf hprobe he
  norm_num at h
  exact h

/-- Every mass minimizer, including a nonsparse one, puts more than
one unit of positive weight on the first live frequency. -/
theorem optimal_first_weight (hd : 0 < d) {w : Fin (m/2) → ℝ}
    (hw : Moments d (node m) w) (hmin : ∀ v, Moments d (node m) v → mass w ≤ mass v)
    (k : Fin (m/2)) (hk : k.val = 0) : 1 < w k := by
  have hu : d < m/2 := by
    have h := (support_lower_bound (fun i => (node_lt_one i).ne) hw).trans (card_le_univ _)
    rw [Fintype.card_fin] at h
    omega
  obtain ⟨v,hv,h⟩ := first_weight_stability hd hu k hk
  have hm : 0 < m := by omega
  have ht : 0 < 8*((d:ℝ)/m)^2 := by positivity
  have hle : (2/(node m k+1))^d ≤ w k := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [h w hw,hmin v hv]
  have hpos : 0 < node m k+1 := by
    let j : Fin (m/2) := ⟨1,by omega⟩
    have hj : -1 ≤ node m j := neg_one_le_cos _
    have hkj := node_strict m (show k < j by change k.val < 1; omega)
    linarith only [hj,hkj]
  exact (one_lt_pow₀ ((one_lt_div hpos).mpr (by linarith only [node_lt_one k]))
    hd.ne').trans_le hle

/-- Map the interval from -1 to the second node onto [-1,1]. The
first node and target are both exterior, giving a signed estimate for
any mass budget without a minimum-mass hypothesis. -/
theorem first_weight_chebyshev {w : Fin (m/2) → ℝ} (hw : Moments d (node m) w)
    (k j : Fin (m/2)) (hk : k.val = 0) (hj : j.val = 1) (hb : -1 < node m j) :
    let z := fun x => 1+2*(x-node m j)/(1+node m j)
    (T ℝ d).eval (z 1) ≤ mass w + ((T ℝ d).eval (z (node m k))-1)*w k := by
  intro z
  let b := node m j
  let a := 2/(1+b)
  have hpos : 0 < 1+b := by unfold b; linarith only [hb]
  let f : ℝ[X] := (T ℝ d).comp (1+C a*(X-C b))
  have hf : f.natDegree ≤ d := by
    refine natDegree_comp_le.trans ?_
    rw [natDegree_T,Int.natAbs_natCast]
    refine (Nat.mul_le_mul_left d ((natDegree_add_le _ _).trans ?_)).trans (Nat.mul_one d).le
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  have he (t : ℝ) : f.eval t = (T ℝ d).eval (z t) := by
    simp only [f,eval_comp,eval_add,eval_one,eval_mul,eval_C,eval_sub,eval_X]
    congr 1
    unfold z a b
    ring
  have hbound (i : Fin (m/2)) (hi : i ≠ k) : |f.eval (node m i)| ≤ 1 := by
    have hi' : node m i ≤ b := (node_strict m).antitone (show j ≤ i by
      have : i.val ≠ k.val := fun h => hi (Fin.ext h)
      omega)
    have hl : -1 ≤ z (node m i) := by
      apply le_add_of_sub_left_le
      rw [le_div_iff₀ hpos]
      have hl' : -1 ≤ node m i := neg_one_le_cos _
      unfold b
      linarith only [hl']
    have hu : z (node m i) ≤ 1 :=
      add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hi')) hpos.le)
    rw [he,← cos_arccos hl hu,T_real_cos]
    exact abs_cos_le_one _
  rw [← he,← he,← reproduce_polynomial hw (Nat.lt_succ_of_le hf),mass,
    ← sum_erase_add _ _ (mem_univ k),← sum_erase_add univ (fun i => |w i|) (mem_univ k),
    add_assoc]
  refine add_le_add (sum_le_sum fun i hi => ?_) ?_
  · apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hbound i (mem_erase.mp hi).1)
  linarith only [le_abs_self (w k)]

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
