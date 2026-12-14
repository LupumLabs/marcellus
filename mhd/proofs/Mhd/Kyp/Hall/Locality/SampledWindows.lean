import Mhd.Kyp.Hall.Locality.SampledHarmonics

/-!
# Two real interpolation windows

A centered average of n consecutive exponentials has real part of
degree floor(n/2). It kills all the unwanted copies of the zero sample
under dilation. The squared modulus of the uncentered average gives
nonnegative weights summing to one on each fiber under the reverse map.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Finset

variable {n k : ℕ}

def dirichlet (n : ℕ) (t : ℝ) :=
  (1/(n:ℝ)) * ∑ i ∈ range n, cos (((i:ℝ)-↑(n/2:ℕ))*t)

theorem dirichlet_degree (n : ℕ) : Harmonics (n/2) (dirichlet n) := by
  refine (Harmonics.sum (d := n/2) (range n) (fun i t => cos (((i:ℝ)-↑(n/2:ℕ))*t)) ?_).scale (1/n)
  intro i hi
  have h := mem_range.mp hi
  rcases le_total (n/2) i with h'|h'
  · simpa [Nat.cast_sub h'] using Harmonics.wave (i-n/2) (show i-n/2 ≤ n/2 by omega)
  exact Harmonics.diff i (n/2) h' le_rfl

theorem dirichlet_zero (hn : 0 < n) : dirichlet n 0 = 1 := by
  simp [dirichlet,hn.ne']

theorem dirichlet_le (hn : 0 < n) (t : ℝ) : |dirichlet n t| ≤ 1 := by
  rw [dirichlet,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 1/n)]
  refine le_trans (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun i _ => abs_cos_le_one _))) (by positivity : (0:ℝ) ≤ 1/n)) ?_
  simp [hn.ne']

theorem dirichlet_kill (hn : 0 < n) (hk : 0 < k) (hu : k < n) :
    dirichlet n (k*(2*π)/n) = 0 := by
  have h := fold_wave hn k (-(↑(n/2:ℕ)*(2*π)))
  rw [if_neg (Nat.not_dvd_of_pos_of_lt hk hu),fold] at h
  have e (i : ℕ) : ((i:ℝ)-↑(n/2:ℕ))*(k*(2*π)/n) =
      k*((-(↑(n/2:ℕ)*(2*π))+i*(2*π))/n) := by ring
  simp only [dirichlet,e,h,mul_zero]

def fejer (n : ℕ) (t : ℝ) :=
  (1/(n:ℝ)^2) * ∑ i ∈ range n, ∑ j ∈ range n, cos (((i:ℝ)-j)*t)

theorem fejer_degree (n : ℕ) : Harmonics (n-1) (fejer n) := by
  apply Harmonics.scale
  refine Harmonics.sum (range n) (fun i t => ∑ j ∈ range n, cos (((i:ℝ)-j)*t)) ?_
  intro i hi
  refine Harmonics.sum (range n) (fun j t => cos (((i:ℝ)-j)*t)) ?_
  intro j hj
  have := mem_range.mp hi
  have := mem_range.mp hj
  exact Harmonics.diff i j (by omega) (by omega)

theorem fejer_zero (hn : 0 < n) : fejer n 0 = 1 := by
  simp only [fejer,mul_zero,cos_zero,sum_const,card_range,nsmul_eq_mul]
  field_simp

theorem fejer_nonneg (n : ℕ) (t : ℝ) : 0 ≤ fejer n t := by
  have h : (∑ i ∈ range n, ∑ j ∈ range n, cos (((i:ℝ)-j)*t)) =
      (∑ i ∈ range n, cos (i*t))^2 + (∑ i ∈ range n, sin (i*t))^2 := by
    simp only [sub_mul,cos_sub,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,sq]
  rw [fejer,h]
  positivity

private theorem fold_diff (hn : 0 < n) (t : ℝ) (i j : ℕ) (hi : i < n) (hj : j < n) :
    fold n (fun x => cos (((i:ℝ)-j)*x)) t = if i = j then (n:ℝ) else 0 := by
  rcases lt_trichotomy i j with h|h|h
  · have e (x : ℝ) : cos (((i:ℝ)-j)*x) = cos (↑(j-i:ℕ)*x) := by
      rw [Nat.cast_sub h.le,← cos_neg]
      congr 1
      ring
    simp only [show (fun x => cos (((i:ℝ)-j)*x)) = (fun x => cos (↑(j-i:ℕ)*x)) from
      funext e,fold_wave hn,if_neg h.ne,if_neg (Nat.not_dvd_of_pos_of_lt
      (show 0 < j-i by omega) (by omega : j-i < n))]
  · subst j
    simp [fold]
  have e : (i:ℝ)-j = ↑(i-j:ℕ) := (Nat.cast_sub h.le).symm
  rw [e,fold_wave hn,if_neg h.ne',if_neg (Nat.not_dvd_of_pos_of_lt
    (show 0 < i-j by omega) (by omega : i-j < n))]

/-- Sampling above the last frequency preserves the Fejér average. -/
theorem fold_fejer_of_le {m : ℕ} (hn : 0 < n) (hm : n ≤ m) (t : ℝ) :
    fold m (fejer n) t = (m:ℝ)/n := by
  have hp := hn.trans_le hm
  unfold fold fejer
  rw [← Finset.mul_sum,Finset.sum_comm]
  have e (i : ℕ) (hi : i ∈ range n) :
      (∑ j ∈ range n, fold m (fun x => cos (((i:ℝ)-j)*x)) t) = (m:ℝ) := by
    have h (a : ℕ) (ha : a ∈ range n) : a < m := (mem_range.mp ha).trans_le hm
    refine Eq.trans (sum_congr rfl (fun j hj => fold_diff hp t i j (h _ hi) (h _ hj))) ?_
    simp [hi]
  have u : (∑ i ∈ range n, ∑ j ∈ range n, fold m
      (fun x => cos (((i:ℝ)-j)*x)) t) = n*(m:ℝ) := by
    rw [sum_congr rfl e,sum_const,card_range,nsmul_eq_mul]
  refine Eq.trans (b := 1/(n:ℝ)^2*(n*m:ℝ)) (congrArg ((1/(n:ℝ)^2)* ·) ?_) ?_
  · exact (sum_congr rfl (fun i _ => sum_comm)).trans u
  field_simp

theorem fold_fejer (hn : 0 < n) (t : ℝ) : fold n (fejer n) t = 1 := by
  rw [fold_fejer_of_le hn le_rfl,div_self (by positivity)]

theorem fejer_kill (hn : 0 < n) (hk : 0 < k) (hu : k < n) :
    fejer n (k*(2*π)/n) = 0 := by
  have h := fold_fejer hn 0
  simp only [fold,zero_add] at h
  have hz : 0 ∈ range n := mem_range.mpr hn
  rw [← add_sum_erase _ _ hz,Nat.cast_zero,zero_mul,zero_div,fejer_zero hn,
    add_eq_left] at h
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => fejer_nonneg _ _)).mp h k
    (mem_erase.mpr ⟨hk.ne',mem_range.mpr hu⟩)

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
