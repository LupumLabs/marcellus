import Mhd.Kyp.Hall.Locality.SampledDilation

/-!
# Comparing absolute sample means on unrelated grids

A difference of two unnormalized Fejér kernels has constant multiplier
on the input frequencies. Each kernel is nonnegative and its sum on any
translate of the output grid is exact. The estimate needs no common
divisor or oversampling relation between the two grids.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Finset Real

variable {r N m n : ℕ} {g : ℝ → ℝ}

namespace Resample

private def kernel (l : ℕ) (t : ℝ) :=
  ∑ i ∈ range l, ∑ j ∈ range l, cos (((i:ℝ)-j)*t)

private theorem kernel_nonneg (l : ℕ) (t : ℝ) : 0 ≤ kernel l t := by
  rcases Nat.eq_zero_or_pos l with h|h
  · simp [h,kernel]
  have hf : fejer l t = (1/(l:ℝ)^2)*kernel l t := rfl
  exact nonneg_of_mul_nonneg_right (hf ▸ fejer_nonneg l t) (by positivity : 0 < 1/(l:ℝ)^2)

private theorem orth {k : ℕ} (hk : 0 < k) (hu : k < m) (t : ℝ) :
    ∑ a ∈ range m, cos (t+k*point m a) = 0 := by
  have hm := hk.trans hu
  have h := fold_wave hm k (t*m/k)
  rw [if_neg (Nat.not_dvd_of_pos_of_lt hk hu),fold] at h
  refine Eq.trans (sum_congr rfl fun a _ => ?_) h
  unfold point
  congr 1
  field_simp

private theorem orth_diff {i j : ℕ} (hi : i < m) (hj : j < m) (t : ℝ) :
    ∑ a ∈ range m, cos (t+((i:ℝ)-j)*point m a) =
      if i = j then (m:ℝ)*cos t else 0 := by
  rcases lt_trichotomy i j with h|h|h
  · rw [if_neg h.ne,← orth (by omega : 0 < j-i) (by omega : j-i < m) (-t)]
    refine sum_congr rfl fun a _ => ?_
    rw [Nat.cast_sub h.le,← cos_neg]
    congr 1
    ring
  · subst j
    simp
  rw [if_neg h.ne',← orth (by omega : 0 < i-j) (by omega : i-j < m) t,Nat.cast_sub h.le]

private theorem kernel_mul (l k : ℕ) (t x : ℝ) :
    kernel l (t+x) * cos (k*x) =
      ∑ i ∈ range l, ∑ j ∈ range l, cos (((i:ℝ)-j)*(t+x)+k*x) := by
  have hz : ∑ i ∈ range l, ∑ j ∈ range l, sin (((i:ℝ)-j)*(t+x)) = 0 := by
    suffices (∑ i ∈ range l, ∑ j ∈ range l, sin (((i:ℝ)-j)*(t+x))) =
        -(∑ i ∈ range l, ∑ j ∈ range l, sin (((i:ℝ)-j)*(t+x))) by
      linarith only [this]
    conv_rhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← sin_neg,← neg_mul,neg_sub]
  simp only [cos_add,sum_sub_distrib,← Finset.sum_mul,hz,zero_mul,sub_zero,kernel]

private theorem kernel_wave {l k : ℕ} (hk : k ≤ l) (hm : l+k ≤ m) (t : ℝ) :
    ∑ a ∈ range m, kernel l (t+point m a)*cos (k*point m a) =
      ((l:ℝ)-k)*m*cos (k*t) := by
  have he (i : ℕ) (hi : i ∈ range l) (j : ℕ) (hj : j ∈ range l) :
      ∑ a ∈ range m, cos (((i:ℝ)-j)*(t+point m a)+k*point m a) =
        if i+k = j then (m:ℝ)*cos (k*t) else 0 := by
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have e (x : ℝ) : ((i:ℝ)-j)*(t+x)+k*x = ((i:ℝ)-j)*t+(↑(i+k:ℕ)-j)*x := by
      push_cast
      ring
    simp only [e]
    rw [orth_diff (by omega : i+k < m) (by omega : j < m)]
    split
    · next h =>
        subst j
        rw [Nat.cast_add,show (i:ℝ)-(i+k) = -k by ring,neg_mul,cos_neg]
    rfl
  simp only [kernel_mul]
  rw [sum_comm]
  refine Eq.trans (b := ∑ i ∈ range l, if i+k < l then (m:ℝ)*cos (k*t) else 0)
    (sum_congr rfl ?_) ?_
  · intro i hi
    rw [sum_comm,sum_congr rfl (he i hi)]
    simp
  have hs : (range l).filter (fun i => i+k < l) = range (l-k) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,hs,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hk,mul_assoc]

private def window (N r : ℕ) (t : ℝ) :=
  kernel (N-r) t - kernel r t

private theorem reproduce (hg : Harmonics r g) (h : 2*r < N) (hm : N ≤ m) (t : ℝ) :
    ∑ a ∈ range m, window N r (t+point m a)*g (point m a) =
      ((N:ℝ)-2*r)*m*g t := by
  induction hg with
  | wave k hk =>
    simp only [window,sub_mul,sum_sub_distrib]
    rw [kernel_wave (by omega : k ≤ N-r) (by omega : N-r+k ≤ m),
      kernel_wave hk (by omega : r+k ≤ m),Nat.cast_sub (by omega : r ≤ N)]
    ring
  | add _ _ u v => simp only [mul_add,sum_add_distrib,u,v]
  | scale a _ u => simp only [mul_left_comm _ a,← Finset.mul_sum,u]

private theorem kernel_sum {l : ℕ} (hl : l ≤ n) (t : ℝ) :
    ∑ j ∈ range n, kernel l (t+point n j) = (l:ℝ)*n := by
  simpa only [Nat.cast_zero,zero_mul,cos_zero,mul_one,sub_zero] using
    kernel_wave (Nat.zero_le l) (by omega : l+0 ≤ n) t

private theorem window_bound (h : 2*r < N) (hn : N ≤ n) (t : ℝ) :
    ∑ j ∈ range n, |window N r (point n j+t)| ≤ (N:ℝ)*n := by
  calc
    _ ≤ ∑ j ∈ range n, (kernel (N-r) (t+point n j) + kernel r (t+point n j)) := by
      refine sum_le_sum fun j _ => ?_
      rw [window,add_comm (point n j)]
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (kernel_nonneg _ _),
        abs_of_nonneg (kernel_nonneg _ _)])
    _ = _ := by
      rw [sum_add_distrib,kernel_sum (by omega : N-r ≤ n),kernel_sum (by omega : r ≤ n),
        Nat.cast_sub (by omega : r ≤ N)]
      ring

end Resample

open Resample

/-- The absolute sample means of a band-limited cosine polynomial on
two grids agree up to a factor N/(N-2r), with N any common lower bound
for their sizes strictly exceeding twice the degree. -/
theorem resample_abs (hg : Harmonics r g) (h : 2*r < N) (hm : N ≤ m) (hn : N ≤ n) :
    ((N:ℝ)-2*r) * ((∑ j ∈ range n, |g (point n j)|)/(n:ℝ)) ≤
      (N:ℝ) * ((∑ j ∈ range m, |g (point m j)|)/(m:ℝ)) := by
  have hm' : 0 < m := by omega
  have hn' : 0 < n := by omega
  have hp : 0 < (N:ℝ)-2*r := sub_pos.mpr (by exact_mod_cast h)
  have hu : ((N:ℝ)-2*r)*m*(∑ j ∈ range n, |g (point n j)|) ≤
      (N:ℝ)*n*(∑ a ∈ range m, |g (point m a)|) := by
    calc
      _ ≤ ∑ j ∈ range n, ∑ a ∈ range m, |window N r (point n j+point m a)| *
          |g (point m a)| := by
        rw [Finset.mul_sum]
        refine sum_le_sum fun j _ => ?_
        have e := congrArg abs (reproduce hg h hm (point n j))
        rw [abs_mul,abs_of_pos (by positivity : 0 < ((N:ℝ)-2*r)*m)] at e
        rw [← e]
        simpa only [abs_mul] using abs_sum_le_sum_abs
          (fun a => window N r (point n j+point m a) * g (point m a)) (range m)
      _ ≤ _ := by
        rw [sum_comm,Finset.mul_sum]
        refine sum_le_sum fun a _ => ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (window_bound h hn (point m a)) (abs_nonneg _)
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hu]

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
