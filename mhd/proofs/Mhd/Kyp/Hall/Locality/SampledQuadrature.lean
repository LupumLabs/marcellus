import Mhd.Kyp.Hall.Locality.SampledQuadratureKernel

/-!
# Bounded quadrature for the highest cosine frequencies

An antisymmetric sampled convolution gives a single sine sum that works
for every downward shift up to N. For each of the top frequencies it
replaces cosine by sine with unit amplitude. The remaining frequencies
may have different amplitudes but stay below the required ceiling.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Finset Quadrature

variable {m d N : ℕ} {f : ℝ → ℝ}

namespace Quadrature

def transform (m d N : ℕ) (f : ℝ → ℝ) (t : ℝ) :=
  (1/((m:ℝ)*N)) * ∑ i ∈ range m,
    kernel d N (point m i) * (f (t-point m i) - f (t+point m i))

private theorem symmetries (hf : Harmonics d f) (t : ℝ) :
    f (-t) = f t ∧ f (t+2*π) = f t := by
  induction hf with
  | wave k _ => simp [mul_add,cos_add_nat_mul_two_pi]
  | add _ _ u v => simp [u,v]
  | scale _ _ u => simp [u]

private theorem shift_bounds (hf : Harmonics d f)
    (hb : ∀ i, i < m → |f (point m i)| ≤ 1) {i j : ℕ} (hi : i < m) (hj : j < m) :
    |f (point m i - point m j) - f (point m i + point m j)| ≤ 2 := by
  have sub (a b : ℕ) (ha : a < m) (h : b ≤ a) :
      |f (point m a - point m b)| ≤ 1 := by
    rw [show point m a - point m b = point m (a-b) by
      unfold point; rw [Nat.cast_sub h]; ring]
    exact hb _ (by omega)
  have hs : |f (point m i - point m j)| ≤ 1 := by
    rcases le_total j i with h|h
    · exact sub i j hi h
    rw [← (symmetries hf _).1,neg_sub]
    exact sub j i hj h
  have ha : |f (point m i + point m j)| ≤ 1 := by
    by_cases h : i+j < m
    · rw [show point m i + point m j = point m (i+j) by unfold point; push_cast; ring]
      exact hb _ h
    have hm : 0 < m := by omega
    rw [show point m i + point m j = point m (i+j-m) + 2*π by
      unfold point; rw [Nat.cast_sub (by omega : m ≤ i+j)]; push_cast; field_simp; ring,
      (symmetries hf _).2]
    exact hb _ (by omega)
  exact (abs_sub _ _).trans (by linarith only [hs,ha])

theorem bounded_of_room (hn : 0 < N) (hl : 3*N ≤ d) (hu : 2*d+N ≤ m)
    (hf : Harmonics d f) (hb : ∀ i, i < m → |f (point m i)| ≤ 1)
    (i : ℕ) (hi : i < m) : |transform m d N f (point m i)| ≤ 4 := by
  have hp : 0 < m := by omega
  rw [transform,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 1/(m*N))]
  have hc := norm_bound_of_room hl hu
  refine le_trans (mul_le_mul_of_nonneg_left
    ((abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_) hc))
    (by positivity : (0:ℝ) ≤ 1/(m*N))) ?_
  · intro j hj
    rw [abs_mul,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (shift_bounds hf hb hi (mem_range.mp hj)) (abs_nonneg _)
  exact le_of_eq (by field_simp)

private theorem act (m d N j : ℕ) (t : ℝ) :
    transform m d N (fun x => cos (j*x)) t = multiplier m d N j * sin (j*t) := by
  unfold transform multiplier
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [mul_sub (j:ℝ),mul_add (j:ℝ),cos_sub,cos_add]
  ring

private theorem shifted_wave {k j : ℕ} (hk : k ≤ N) (hn : 0 < N) (hl : 3*N ≤ d) (hu : 2*d+N ≤ m) (hj : j ≤ d) :
    Harmonics (d-k) (fun t => cos (j*t)*cos (k*t) +
      transform m d N (fun x => cos (j*x)) t * sin (k*t)) := by
  simp_rw [act]
  by_cases h : d ≤ j + 2*N
  · rw [full_of_room hn hl hu hj h]
    convert Harmonics.wave (j-k) (show j-k ≤ d-k by omega) using 1
    funext t
    rw [Nat.cast_sub (by omega : k ≤ j),sub_mul,cos_sub,one_mul]
  let a := multiplier m d N j
  have hp := Harmonics.wave (j+k) (show j+k ≤ d-k by omega)
  have hq := Harmonics.diff j k (by omega : j ≤ d-k) (by omega)
  convert (hp.scale ((1-a)/2)).add (hq.scale ((1+a)/2)) using 1
  funext t
  rw [Nat.cast_add,add_mul,sub_mul,cos_add,cos_sub]
  unfold a
  ring

private theorem transform_add (m d N : ℕ) (f g : ℝ → ℝ) (t : ℝ) :
    transform m d N (fun x => f x + g x) t =
      transform m d N f t + transform m d N g t := by
  unfold transform
  rw [← mul_add,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring

private theorem transform_scale (m d N : ℕ) (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    transform m d N (fun x => a*f x) t = a*transform m d N f t := by
  unfold transform
  rw [mul_left_comm a]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem shifted_of_room (hn : 0 < N) (hl : 3*N ≤ d) (hu : 2*d+N ≤ m)
    (hf : Harmonics d f) (k : ℕ) (hk : k ≤ N) :
    Harmonics (d-k) (fun t => f t*cos (k*t) + transform m d N f t*sin (k*t)) := by
  induction hf with
  | wave j hj => exact shifted_wave hk hn hl hu hj
  | add _ _ u v =>
    convert u.add v using 1
    funext t
    rw [transform_add]
    ring
  | scale a _ u =>
    convert u.scale a using 1
    funext t
    rw [transform_scale]
    ring

theorem bounded (hn : 0 < N) (hm : 128*N ≤ m) (hl : m ≤ 4*d) (hu : 32*d ≤ 15*m)
    (hf : Harmonics d f) (hb : ∀ i, i < m → |f (point m i)| ≤ 1)
    (i : ℕ) (hi : i < m) : |transform m d N f (point m i)| ≤ 4 :=
  bounded_of_room hn (by omega) (by omega) hf hb i hi

theorem shifted (hn : 0 < N) (hm : 128*N ≤ m) (hl : m ≤ 4*d) (hu : 32*d ≤ 15*m)
    (hf : Harmonics d f) (k : ℕ) (hk : k ≤ N) :
    Harmonics (d-k) (fun t => f t*cos (k*t) + transform m d N f t*sin (k*t)) :=
  shifted_of_room hn (by omega) (by omega) hf k hk

end Quadrature

/-- One bounded companion works for the entire interval of shifts. -/
theorem quadrature_of_room (hn : 0 < N) (hl : 3*N ≤ d) (hu : 2*d+N ≤ m)
    (hf : Harmonics d f) (hb : ∀ i : ℕ, i < m → |f (point m i)| ≤ 1) :
    ∃ g : ℝ → ℝ, (∀ i : ℕ, i < m → |g (point m i)| ≤ 4) ∧
      ∀ k : ℕ, k ≤ N → Harmonics (d-k) (fun t => f t * cos (k*t) + g t * sin (k*t)) :=
  ⟨transform m d N f,bounded_of_room hn hl hu hf hb,
    shifted_of_room hn hl hu hf⟩

theorem quadrature (hn : 0 < N) (hm : 128*N ≤ m) (hl : m ≤ 4*d) (hu : 32*d ≤ 15*m)
    (hf : Harmonics d f) (hb : ∀ i : ℕ, i < m → |f (point m i)| ≤ 1) :
    ∃ g : ℝ → ℝ, (∀ i : ℕ, i < m → |g (point m i)| ≤ 4) ∧
      ∀ k : ℕ, k ≤ N → Harmonics (d-k) (fun t => f t * cos (k*t) + g t * sin (k*t)) :=
  quadrature_of_room hn (by omega) (by omega) hf hb

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
