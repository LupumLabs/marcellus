import Mhd.Kyp.Hall.Locality.SampledComplementFirst
import Mhd.Kyp.Hall.Locality.SampledInverse
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform first weight in the critical bandwidth window

Map the interval ending at the second live node onto [-1,1].
The first node lies at most three quarters as far beyond one
as the missing site. Comparing the Chebyshev recurrences there
gives a bound for every reproducing rule of mass at most seven.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Polynomial Polynomial.Chebyshev Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments

variable {d m : ℕ} {x y : ℝ}

private theorem step (t : ℝ) (k : ℕ) :
    (T ℝ (↑(k+2:ℕ))).eval (1+t) =
      2*(1+t)*(T ℝ (↑(k+1:ℕ))).eval (1+t) - (T ℝ k).eval (1+t) := by
  push_cast
  rw [T_add_two]
  simp

private theorem compare_exterior (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 4*y ≤ 3*x) (d : ℕ) :
    1 + (d:ℝ)^2*x/10 + 13/240*(d:ℝ)^2*((d:ℝ)^2-1)*x^2 ≤
      (T ℝ d).eval (1+x) - 6/5*((T ℝ d).eval (1+y)-1) := by
  let u (k : ℕ) := (T ℝ k).eval (1+x)
  let v (k : ℕ) := (T ℝ k).eval (1+y)
  let r (k : ℕ) := u k - 6/5*(v k-1) -
    (1 + (k:ℝ)^2*x/10 + 13/240*(k:ℝ)^2*((k:ℝ)^2-1)*x^2)
  suffices 0 ≤ r d ∧ r d ≤ r (d+1) from sub_nonneg.mp this.1
  induction d with
  | zero =>
    simp only [r,u,v,zero_add,Nat.cast_zero,Nat.cast_one,T_zero,T_one,eval_one,eval_X]
    constructor <;> linarith only [hr]
  | succ d ih =>
    have h := ih.1.trans ih.2
    refine ⟨h,?_⟩
    have hl : 1 + ((d:ℝ)+1)^2*x/10 ≤ u (d+1) - 6/5*(v (d+1)-1) := by
      unfold r at h
      push_cast at h
      have ht : 0 ≤ ((d:ℝ)+1)^2-1 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
      linarith only [h,mul_nonneg (mul_nonneg (sq_nonneg ((d:ℝ)+1)) ht) (sq_nonneg x)]
    have hu : 1 + ((d:ℝ)+1)^2*x ≤ u (d+1) := by
      simpa only [u,Nat.cast_add,Nat.cast_one] using chebyshev_growth hx (d+1)
    have hv : 0 ≤ v (d+1) := (by positivity : 0 ≤ 1+(↑(d+1:ℕ):ℝ)^2*y).trans
      (chebyshev_growth hy (d+1))
    have hc : x/5 + 13/20*((d:ℝ)+1)^2*x^2 ≤
        2*x*u (d+1) - 12/5*y*v (d+1) := by
      linarith only [mul_le_mul_of_nonneg_left hl hx,mul_le_mul_of_nonneg_left hu hx,
        mul_le_mul_of_nonneg_right hr hv]
    have h₁ : u (d+2) = 2*(1+x)*u (d+1)-u d := step x d
    have h₂ : v (d+2) = 2*(1+y)*v (d+1)-v d := step y d
    have h₃ := ih.2
    unfold r at h₃ ⊢
    rw [h₁,h₂]
    push_cast at h₃ ⊢
    linarith only [hc,h₃]

private theorem exterior_lower (hd : 4 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 4*y ≤ 3*x) (hu : 10 ≤ (d:ℝ)^2*x) :
    453/64 ≤ (T ℝ d).eval (1+x) - 6/5*((T ℝ d).eval (1+y)-1) := by
  refine le_trans ?_ (compare_exterior hx hy hr d)
  have h : (4:ℝ)^2 ≤ (d:ℝ)^2 :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd) 2
  linarith only [hu,pow_le_pow_left₀ (by norm_num) hu 2,
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (d:ℝ)^2*x^2)]

private theorem second_node (hm : 9 ≤ m) (hl : 5/7 ≤ 2*(d:ℝ)/m)
    (k j : Fin (m/2)) (hk : k.val = 0) (hj : j.val = 1) :
    -1 < node m j ∧
    4*(node m k-node m j) ≤ 3*(1-node m j) ∧
    10 ≤ (d:ℝ)^2*(2*(1-node m j)/(1+node m j)) := by
  let t := 2*π/m
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < π/2 := by
    unfold t
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_lt_mul_of_pos_left
      (show (4:ℝ) < m by exact_mod_cast (show 4 < m by omega)) pi_pos]
  have hc := cos_pos_of_mem_Ioo ⟨by linarith only [ht,pi_pos],ht'⟩
  have ha : node m k = cos t := by
    rw [node,angle,hk]
    simp [t]
  have hb : node m j = 2*cos t^2-1 := by
    rw [node,← cos_two_mul]
    congr 1
    unfold angle t
    rw [hj]
    push_cast
    ring
  rw [ha,hb]
  refine ⟨by linarith only [sq_pos_of_pos hc],by linarith only [sq_nonneg (cos t-1)],?_⟩
  have he : 2*(1-(2*cos t^2-1))/(1+(2*cos t^2-1)) = 2*tan t^2 := by
    rw [tan_eq_sin_div_cos,div_pow,add_sub_cancel]
    field_simp
    linarith only [sin_sq_add_cos_sq t]
  have hp : 5/7*(3.14:ℝ) ≤ d*t := by
    rw [show (d:ℝ)*t = 2*d/m*π by unfold t; ring]
    exact mul_le_mul hl pi_gt_d2.le (by norm_num) (by positivity)
  rw [he]
  have h := hp.trans (mul_le_mul_of_nonneg_left (le_tan ht.le ht') (Nat.cast_nonneg d))
  linarith only [pow_le_pow_left₀ (by norm_num) h 2]

/-- All rules of mass at most seven satisfy a strict bound, without optimality or sparsity. -/
theorem first_weight_of_mass_le_seven (hm : 9 ≤ m) (hl : 5/7 ≤ 2*(d:ℝ)/m)
    {w : Fin (m/2) → ℝ} (hw : Moments d (node m) w) (hM : mass w ≤ 7)
    (k : Fin (m/2)) (hk : k.val = 0) : 6/5 < w k := by
  let j : Fin (m/2) := ⟨1,by omega⟩
  obtain ⟨hb,hr,hu⟩ := second_node hm hl k j hk rfl
  have hd : 4 ≤ d := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hl
    have : 5*m ≤ 2*d*7 := by exact_mod_cast hl
    omega
  let x := 2*(1-node m j)/(1+node m j)
  let y := 2*(node m k-node m j)/(1+node m j)
  have hp : 0 < 1+node m j := by linarith only [hb]
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (node_lt_one j).le)) hp.le
  have hy : 0 ≤ y := div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr
    (node_strict m (show k < j by change k.val < 1; omega)).le)) hp.le
  have he : 4*y ≤ 3*x := by
    unfold x y
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right hp]
    linarith only [hr]
  have hf := first_weight_chebyshev hw k j hk rfl hb
  change (T ℝ d).eval (1+x) ≤ mass w + ((T ℝ d).eval (1+y)-1)*w k at hf
  have hv : 0 ≤ (T ℝ d).eval (1+y)-1 :=
    sub_nonneg.mpr ((le_add_of_nonneg_right (by positivity)).trans (chebyshev_growth hy d))
  by_contra! h
  linarith only [exterior_lower hd hx hy he hu,hf,hM,mul_le_mul_of_nonneg_left h hv]

/-- Every minimum-mass rule in the window has first weight greater than 6/5. -/
theorem optimal_first_weight_window (hm : 9 ≤ m) (hd : d < m/2)
    (hl : 5/7 ≤ 2*(d:ℝ)/m) (hu : (2*(d:ℝ)+1)/m ≤ 3/4)
    {w : Fin (m/2) → ℝ} (hw : Moments d (node m) w)
    (hmin : ∀ v, Moments d (node m) v → mass w ≤ mass v)
    (k : Fin (m/2)) (hk : k.val = 0) : 6/5 < w k := by
  obtain ⟨⟨v,hv,he⟩,_,hM,_⟩ := minimumMass_spec hd
  refine first_weight_of_mass_le_seven hm hl hw ((hmin v hv).trans (he.le.trans ?_)) k hk
  have hp := zero_lt_one.trans_le hM
  have hx : 0 < bestError m d := by rw [bestError,if_pos hd]; positivity
  have ht := (bandwidth_lower hx).trans ((bestError_bracket (by omega) hd.le).2.trans hu)
  rw [div_le_div_iff₀ (by positivity) (by norm_num),bestError,if_pos hd] at ht
  field_simp at ht
  linarith only [ht]

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
