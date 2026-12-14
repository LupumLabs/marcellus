import Mhd.Kyp.Hall.Locality.SampledDilation

/-!
# A bounded odd kernel on the sampled grid

Take the imaginary part of the product of two geometric sums, with
frequency intervals [d,d+N) and [0,3N) and the second sum conjugated.
The top 2N+1 frequencies through d occur exactly N times each.
A sum of squares bounds the absolute mass without a logarithmic loss.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled.Quadrature
noncomputable section

open Real Finset

variable {m d N : ℕ}

private theorem orth (k : ℕ) (hk : 0 < k) (hu : k < m) :
    ∑ i ∈ range m, cos (k*point m i) = 0 := by
  have e := fold_wave (by omega : 0 < m) k 0
  rw [if_neg (Nat.not_dvd_of_pos_of_lt hk hu)] at e
  simpa only [fold,point,zero_add] using e

private theorem cos_diff (a b : ℕ) (ha : a < m) (hb : b < m) :
    ∑ i ∈ range m, cos ((a:ℝ)*point m i-b*point m i) =
      if a = b then (m:ℝ) else 0 := by
  rcases lt_trichotomy a b with h|h|h
  · rw [if_neg h.ne,← orth (b-a) (by omega) (by omega : b-a < m)]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_sub h.le,← cos_neg]
    congr 1
    ring
  · subst b
    simp
  rw [if_neg h.ne',← orth (a-b) (by omega) (by omega : a-b < m)]
  simp only [Nat.cast_sub h.le,sub_mul]

private theorem sin_orth (a j : ℕ) (ha : 0 < a) (hu : a+j < m) :
    ∑ i ∈ range m, sin (a*point m i)*(2*sin (j*point m i)) =
      if a = j then (m:ℝ) else 0 := by
  have eq (t : ℝ) : sin (a*t)*(2*sin (j*t)) =
      cos (a*t-j*t) - cos (↑(a+j:ℕ)*t) := by
    rw [Nat.cast_add,add_mul,cos_sub,cos_add]
    ring
  simp only [eq,sum_sub_distrib,cos_diff a j (by omega : a < m) (by omega : j < m),
    orth (a+j) (by omega) hu,sub_zero]

def kernel (d N : ℕ) (t : ℝ) :=
  ∑ a ∈ range N, ∑ b ∈ range (3*N), sin (↑(d+a-b:ℕ)*t)

def multiplier (m d N j : ℕ) :=
  (1/((m:ℝ)*N)) * ∑ i ∈ range m, kernel d N (point m i)*(2*sin (j*point m i))

/-- Frequencies at the top of the input band undergo a full phase shift. -/
theorem full_of_room {j : ℕ} (hn : 0 < N) (hl : 3*N ≤ d) (hu : 2*d+N ≤ m) (hj : j ≤ d) (ht : d ≤ j + 2*N) :
    multiplier m d N j = 1 := by
  have h (a) (ha : a ∈ range N) :
      (∑ b ∈ range (3*N), ∑ i ∈ range m,
        sin (↑(d+a-b:ℕ)*point m i)*(2*sin (j*point m i))) = (m:ℝ) := by
    have ha' := mem_range.mp ha
    refine Eq.trans (b := ∑ b ∈ range (3*N),
      if d+a-j = b then (m:ℝ) else 0) (sum_congr rfl ?_) ?_
    · intro b hb
      have hb' := mem_range.mp hb
      rw [sin_orth _ _ (by omega) (by omega : d+a-b+j < m)]
      split_ifs <;> first | rfl | omega
    simp [show d+a-j < 3*N by omega]
  have v : (∑ i ∈ range m, kernel d N (point m i)*(2*sin (j*point m i))) =
      (N:ℝ)*m := by
    simp only [kernel,Finset.sum_mul]
    rw [sum_comm]
    refine Eq.trans (b := ∑ _a ∈ range N, (m:ℝ)) (sum_congr rfl ?_) ?_
    · intro a ha
      rw [sum_comm,h a ha]
    rw [sum_const,card_range,nsmul_eq_mul]
  have hp : 0 < m := by omega
  rw [multiplier,v]
  field_simp

private def series (d n : ℕ) (f : ℝ → ℝ) (t : ℝ) :=
  ∑ i ∈ range n, f (↑(d+i:ℕ)*t)

private def energy (d n : ℕ) (t : ℝ) :=
  series d n cos t ^ 2 + series d n sin t ^ 2

private theorem parseval {n : ℕ} (h : d+n ≤ m) :
    ∑ i ∈ range m, energy d n (point m i) = (n:ℝ)*m := by
  have repr (t : ℝ) : energy d n t =
      ∑ a ∈ range n, ∑ b ∈ range n, cos (↑(d+a:ℕ)*t-↑(d+b:ℕ)*t) := by
    simp only [energy,series,cos_sub,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,sq]
  simp_rw [repr]
  rw [sum_comm]
  refine Eq.trans (b := ∑ _a ∈ range n, (m:ℝ)) (sum_congr rfl ?_) ?_
  · intro a ha
    rw [sum_comm]
    have ha' := mem_range.mp ha
    refine Eq.trans (b := ∑ b ∈ range n, if d+a = d+b then (m:ℝ) else 0)
      (sum_congr rfl ?_) ?_
    · intro b hb
      have hb' := mem_range.mp hb
      exact cos_diff _ _ (by omega) (by omega)
    simp [ha']
  rw [sum_const,card_range,nsmul_eq_mul]

private theorem kernel_bound (h : 3*N ≤ d) (t : ℝ) :
    2*|kernel d N t| ≤ energy d N t + energy 0 (3*N) t := by
  have e : kernel d N t = series d N sin t * series 0 (3*N) cos t -
      series d N cos t * series 0 (3*N) sin t := by
    unfold kernel series
    rw [Finset.sum_mul,Finset.sum_mul]
    simp only [Nat.zero_add,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => ?_
    have := mem_range.mp hb
    rw [Nat.cast_sub (by omega : b ≤ d+a),sub_mul,sin_sub]
  rw [e,energy,energy]
  rcases le_total 0 (series d N sin t * series 0 (3*N) cos t -
      series d N cos t * series 0 (3*N) sin t) with hp|hp
  · rw [abs_of_nonneg hp]
    linarith only [sq_nonneg (series d N sin t - series 0 (3*N) cos t),
      sq_nonneg (series d N cos t + series 0 (3*N) sin t)]
  rw [abs_of_nonpos hp]
  linarith only [sq_nonneg (series d N sin t + series 0 (3*N) cos t),
    sq_nonneg (series d N cos t - series 0 (3*N) sin t)]

theorem norm_bound_of_room (hl : 3*N ≤ d) (hu : 2*d+N ≤ m) :
    ∑ i ∈ range m, 2*|kernel d N (point m i)| ≤ 4*(m:ℝ)*N := by
  have h := sum_le_sum (s := range m) fun i _ =>
    kernel_bound (by omega : 3*N ≤ d) (point m i)
  rw [sum_add_distrib,parseval (by omega : d+N ≤ m),
    parseval (by omega : 0+3*N ≤ m)] at h
  push_cast at h
  linarith only [h]

theorem full {j : ℕ} (hn : 0 < N) (hm : 128*N ≤ m) (hl : m ≤ 4*d)
    (hu : 32*d ≤ 15*m) (hj : j ≤ d) (ht : d ≤ j + 2*N) :
    multiplier m d N j = 1 :=
  full_of_room hn (by omega) (by omega) hj ht

theorem norm_bound (hm : 128*N ≤ m) (hl : m ≤ 4*d) (hu : 32*d ≤ 15*m) :
    ∑ i ∈ range m, 2*|kernel d N (point m i)| ≤ 4*(m:ℝ)*N :=
  norm_bound_of_room (by omega) (by omega)

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled.Quadrature
