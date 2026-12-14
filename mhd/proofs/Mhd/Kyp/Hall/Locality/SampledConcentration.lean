import Mhd.Kyp.Hall.Locality.SampledScalar
import Mhd.Kyp.Hall.Locality.SampledWindows
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Concentration of reproducing rules

Reproducing the normalized Fejér kernel forces positive weight near
the first few samples. Weighted Cauchy gives an inverse-frequency cost.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Finset Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments

variable {m n d : ℕ} {w : Fin (m/2) → ℝ}

theorem fejer_le (hn : 0 < n) (t : ℝ) : fejer n t ≤ 1 := by
  rw [← fold_fejer hn ((n:ℝ)*t),fold]
  have h := single_le_sum (f := fun j : ℕ => fejer n ((n*t + j*(2*π))/n))
    (fun j _ => fejer_nonneg _ _) (mem_range.mpr hn)
  simpa only [Nat.cast_zero,zero_mul,add_zero,mul_div_cancel_left₀ t
    (by positivity : (n:ℝ) ≠ 0)] using h

/-- Telescoping the double sum gives the pointwise decay estimate
without division by the angle or an exceptional zero-frequency case. -/
theorem fejer_decay (hn : 0 < n) (t : ℝ) :
    (n:ℝ)^2*((1-cos t)/2)*fejer n t ≤ 1 := by
  let u (i j : ℕ) := cos (((i:ℝ)-j)*t)
  have step (i j : ℕ) : 2*(1-cos t)*u i j =
      (u (i+1) (j+1)-u i (j+1))-(u (i+1) j-u i j) := by
    unfold u
    push_cast
    rw [show ((i:ℝ)+1-(j+1))*t = (i-j)*t by ring,
      show ((i:ℝ)-(j+1))*t = (i-j)*t-t by ring,
      show ((i:ℝ)+1-j)*t = (i-j)*t+t by ring,cos_add,cos_sub]
    ring
  have row (i : ℕ) : 2*(1-cos t)*(∑ j ∈ range n, u i j) =
      (u (i+1) n-u (i+1) 0)-(u i n-u i 0) := by
    rw [Finset.mul_sum]
    simp_rw [step]
    rw [sum_range_sub (fun j => u (i+1) j-u i j)]
    ring
  have total : 2*(1-cos t)*(∑ i ∈ range n, ∑ j ∈ range n, u i j) =
      2-2*cos (n*t) := by
    rw [Finset.mul_sum]
    simp_rw [row]
    rw [sum_range_sub (fun i => u i n-u i 0)]
    simp [u]
    ring
  change (n:ℝ)^2*((1-cos t)/2)*(1/(n:ℝ)^2*(∑ i ∈ range n, ∑ j ∈ range n, u i j)) ≤ 1
  rw [← mul_assoc,show (n:ℝ)^2*((1-cos t)/2)*(1/(n:ℝ)^2) = (1-cos t)/2 by field_simp]
  linarith only [total,neg_one_le_cos (n*t)]

theorem positive_mass (hw : Moments d (node m) w) :
    ∑ i, max (w i) 0 = (mass w + 1)/2 := by
  have h (i) : max (w i) 0 = (|w i| + w i)/2 := by
    rcases le_total 0 (w i) with h|h
    · rw [max_eq_left h,abs_of_nonneg h]; ring
    rw [max_eq_right h,abs_of_nonpos h]; ring
  simp only [h,← Finset.sum_div,sum_add_distrib,hw.total,mass]

theorem fejer_positive (hw : Moments d (node m) w) :
    1 ≤ ∑ i, max (w i) 0 * fejer (d+1) (angle m i) := by
  have hd : Harmonics d (fejer (d+1)) := fejer_degree (d+1)
  obtain ⟨a,h⟩ := hd.to_coeff
  have h0 := (h 0).trans (fejer_zero (Nat.succ_pos d))
  rw [cos_zero] at h0
  rw [← h0,← hw.reproduce a]
  refine sum_le_sum fun i _ => ?_
  rw [node,h]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (fejer_nonneg _ _)

/-- The positive weight of samples with squared frequency below t
is at least one minus an explicit inverse-degree-squared error. -/
theorem low_mass (hw : Moments d (node m) w) {t : ℝ} (ht : 0 < t) :
    1 - (mass w+1)/2 / ((d+1:ℝ)^2*t) ≤
      ∑ i, if gap (m := m) i < t then max (w i) 0 else 0 := by
  let n := d+1
  have hn : 0 < n := Nat.succ_pos d
  have step (i) : max (w i) 0 * fejer n (angle m i) ≤
      (if gap (m := m) i < t then max (w i) 0 else 0) + max (w i) 0 / ((n:ℝ)^2*t) := by
    have hp : 0 ≤ max (w i) 0 := le_max_right _ _
    split
    · exact (mul_le_of_le_one_right hp (fejer_le hn _)).trans
        (le_add_of_nonneg_right (by positivity))
    next h =>
      rw [zero_add,le_div_iff₀ (by positivity)]
      have h' : (n:ℝ)^2*t*fejer n (angle m i) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_not_gt h)
          (sq_nonneg _)) (fejer_nonneg _ _)).trans (fejer_decay hn _)
      linarith only [mul_le_mul_of_nonneg_left h' hp]
  have h := (fejer_positive hw).trans (sum_le_sum fun i _ => step i)
  rw [sum_add_distrib,← Finset.sum_div,positive_mass hw] at h
  simpa only [n,Nat.cast_add,Nat.cast_one] using sub_le_iff_le_add.mpr h

/-- A fourth power of the number of reproduced moments is forced in
the inverse-frequency penalty. -/
theorem inverse_cost (hw : Moments d (node m) w) :
    ((d:ℝ)+1)^4 ≤ (mass w+1)/2 * ∑ i, max (w i) 0 / (gap (m := m) i)^2 := by
  let n := d+1
  have hn : 0 < n := Nat.succ_pos d
  have step (i) : (n:ℝ)^2*(max (w i) 0 * fejer n (angle m i)) ≤
      max (w i) 0 / gap (m := m) i := by
    rw [le_div_iff₀ (gap_pos _)]
    have h : (n:ℝ)^2*gap (m := m) i*fejer n (angle m i) ≤ 1 := fejer_decay hn _
    linarith only [mul_le_mul_of_nonneg_left h (le_max_right (w i) 0)]
  have a : (n:ℝ)^2 ≤ ∑ i, max (w i) 0 / gap (m := m) i := by
    have e := mul_le_mul_of_nonneg_left (fejer_positive hw) (sq_nonneg (n:ℝ))
    rw [mul_one,Finset.mul_sum] at e
    exact e.trans (sum_le_sum fun i _ => step i)
  have u := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun i => max (w i) 0 / gap (m := m) i)
    (f := fun i => max (w i) 0) (g := fun i => max (w i) 0 / (gap (m := m) i)^2)
    (fun i _ => le_max_right _ _) (fun i _ => div_nonneg (le_max_right _ _) (sq_nonneg _))
    (fun i _ => le_of_eq (by rw [div_pow,sq (max (w i) 0),mul_div_assoc]))
  rw [positive_mass hw] at u
  have q := (pow_le_pow_left₀ (sq_nonneg _) a 2).trans u
  rw [← pow_mul] at q
  simpa only [n,Nat.cast_add,Nat.cast_one] using q

private theorem gap_lower (i : Fin (m/2)) :
    (2*(i.val+1:ℝ)/m)^2 ≤ gap (m := m) i := by
  have hp := (angle_mem i).1
  have hs := mul_le_sin (half_pos hp).le (div_le_div_of_nonneg_right
    (angle_mem i).2 (by norm_num : (0:ℝ) ≤ 2))
  have e : 2/π*(angle m i/2) = 2*(i.val+1:ℝ)/m := by
    unfold angle
    have hm : 0 < m := by have := i.isLt; omega
    field_simp
  have h : gap (m := m) i = sin (angle m i/2)^2 := by
    have a := cos_two_mul' (angle m i/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at a
    unfold gap node
    linarith only [a,sin_sq_add_cos_sq (angle m i/2)]
  rw [e] at hs
  rw [h]
  exact pow_le_pow_left₀ (by positivity) hs 2

/-- At a physical degree, a rule of mass at most seven has more than
half a unit of positive mass on the first three frequencies alone. -/
theorem first_three (hm : 0 < m) (hd : 5*m ≤ 14*(d+1))
    (hw : Moments d (node m) w) (hu : mass w ≤ 7) :
    51/100 ≤ ∑ i, if i.val < 3 then max (w i) 0 else 0 := by
  have hd' : 5*(m:ℝ) ≤ 14*(d+1:ℝ) := by exact_mod_cast hd
  have h : 400/49 ≤ (d+1:ℝ)^2*(64/(m:ℝ)^2) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by positivity) hd' 2]
  refine le_trans ?_ ((low_mass hw (by positivity : (0:ℝ) < 64/(m:ℝ)^2)).trans ?_)
  · rw [le_sub_comm,div_le_iff₀ (by positivity)]
    linarith only [h,hu]
  refine sum_le_sum fun i _ => ?_
  split
  · next hi =>
      have a : i.val < 3 := by
        by_contra! h'
        have b : (4:ℝ) ≤ i.val+1 := by exact_mod_cast (show 4 ≤ i.val+1 by omega)
        have c := (gap_lower i).trans_lt hi
        rw [div_pow,div_lt_div_iff_of_pos_right (by positivity)] at c
        linarith only [c,pow_le_pow_left₀ (by norm_num) b 2]
      rw [if_pos a]
  split
  · exact le_max_right _ _
  exact le_rfl

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
