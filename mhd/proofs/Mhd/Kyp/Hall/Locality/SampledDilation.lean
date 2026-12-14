import Mhd.Kyp.Hall.Locality.SampledScalar
import Mhd.Kyp.Hall.Locality.SampledWindows

/-!
# Comparing scalar degrees on grids of different sizes

Dilation repeats the samples and introduces unwanted copies of the
constant mode. A real Dirichlet factor removes those copies. In the
other direction, averaging with Fejér weights preserves the zero
sample and keeps every other sample strictly inside the tolerance.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Finset Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments

variable {m n d : ℕ} {f : ℝ → ℝ} {η : ℝ}

def point (m i : ℕ) : ℝ := i*(2*π)/m

def Good (η : ℝ) (m : ℕ) (f : ℝ → ℝ) : Prop :=
  f 0 = 1 ∧ ∀ i, 0 < i → i < m → |f (point m i)| < η

theorem coeff_good {a : Coeff d} (ha : value a 1 = 1)
    (h : ∀ i, |value a (node m i)| < η) :
    Good η m (fun t => value a (cos t)) := by
  refine ⟨by simpa,?_⟩
  intro i hi hu
  dsimp only
  have step (k : ℕ) (hk : 0 < k) (hc : k ≤ m/2) :
      |value a (cos (point m k))| < η := by
    have e : point m k = angle m ⟨k-1,by omega⟩ := by
      simp only [point,angle,← Nat.cast_succ,show (k-1).succ = k by omega]
      ring
    rw [e]
    exact h _
  by_cases h' : i ≤ m/2
  · exact step i hi h'
  have he : point m (m-i) = 2*π - point m i := by
    have hm : 0 < m := by omega
    unfold point
    rw [Nat.cast_sub hu.le]
    field_simp
  simpa only [he,cos_two_pi_sub] using step (m-i) (by omega) (by omega)

theorem passes_of_good (hf : Harmonics d f) (hg : Good η m f) : PassesAt m d η := by
  obtain ⟨a,h⟩ := hf.to_coeff
  refine ⟨a,by simpa using (h 0).trans hg.1,?_⟩
  intro i
  have e : angle m i = point m (i.val+1) := by
    unfold angle point
    push_cast
    ring
  rw [node,e,h]
  exact hg.2 _ (by omega) (by omega)

private theorem repeat_good {a : Coeff d} (hm : 0 < m) (hn : 0 < n)
    (hη : 0 < η) (hg : Good η m (fun t => value a (cos t))) :
    Good η (m*n) (fun t => value a (cos (n*t))*dirichlet n t) := by
  refine ⟨by simp only [mul_zero,dirichlet_zero hn,mul_one]; exact hg.1,?_⟩
  intro i hi hu
  dsimp only
  by_cases h : m ∣ i
  · obtain ⟨k,rfl⟩ := h
    have he : point (m*n) (m*k) = k*(2*π)/n := by
      unfold point
      push_cast
      field_simp
    have hk : 0 < k := Nat.pos_of_mul_pos_left hi
    rw [he,dirichlet_kill hn hk (Nat.lt_of_mul_lt_mul_left hu),mul_zero,abs_zero]
    exact hη
  have hr : 0 < i%m := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero h)
  have he : n * point (m*n) i = point m (i%m) + ↑(i/m:ℕ)*(2*π) := by
    have hk : (i%m:ℕ) + (m:ℝ)*↑(i/m:ℕ) = i := by exact_mod_cast Nat.mod_add_div i m
    unfold point
    rw [Nat.cast_mul]
    field_simp
    linarith only [hk]
  rw [he,cos_add_nat_mul_two_pi,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (dirichlet_le hn _)).trans_lt
    (hg.2 _ hr (Nat.mod_lt _ hm))

private theorem fold_good (hm : 0 < m) (hn : 0 < n) (hg : Good η (m*n) f) :
    Good η m (fold n (fun t => f t*fejer n t)) := by
  constructor
  · unfold fold
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)]
    · simp [hg.1,fejer_zero hn]
    intro i hi h
    simp only [zero_add,fejer_kill hn (Nat.pos_of_ne_zero h) (mem_range.mp hi),mul_zero]
  intro i hi hu
  let x (j : ℕ) := (point m i + j*(2*π))/n
  have step (j) (hj : j ∈ range n) : |f (x j)| < η := by
    have e : x j = point (m*n) (i+m*j) := by
      unfold x point
      push_cast
      field_simp
    rw [e]
    have hc := Nat.mul_le_mul_left m (show j+1 ≤ n from mem_range.mp hj)
    rw [Nat.mul_add,mul_one] at hc
    exact hg.2 _ (by omega) (by omega)
  obtain ⟨k,hk,hmax⟩ := exists_max_image (range n) (fun j => |f (x j)|)
    ⟨0,mem_range.mpr hn⟩
  have eq : (∑ j ∈ range n, fejer n (x j)) = 1 := fold_fejer hn (point m i)
  calc
    _ ≤ ∑ j ∈ range n, |f (x j)*fejer n (x j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range n, |f (x k)| * fejer n (x j) := by
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul,abs_of_nonneg (fejer_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (hmax j hj) (fejer_nonneg _ _)
    _ < η := by rw [← Finset.mul_sum,eq,mul_one]; exact step k hk

/-- Dilation costs at most half of one original degree, in scaled units. -/
theorem dilate_at (hm : 0 < m) (hn : 0 < n) (he : 0 < η) (h : PassesAt m d η) :
    PassesAt (m*n) (d*n + n/2) η := by
  obtain ⟨a,ha,hs⟩ := h
  exact passes_of_good (((Harmonics.of_coeff a).dilate n).mul (dirichlet_degree n))
    (repeat_good hm hn he (coeff_good ha hs))

/-- Weighted averaging costs less than one degree after dividing by n. -/
theorem fold_at (hm : 0 < m) (hn : 0 < n) (h : PassesAt (m*n) d η) :
    PassesAt m ((d+(n-1))/n) η := by
  obtain ⟨a,ha,hs⟩ := h
  exact passes_of_good (((Harmonics.of_coeff a).mul (fejer_degree n)).folded hn)
    (fold_good hm hn (coeff_good ha hs))

theorem dilate_passes (hm : 0 < m) (hn : 0 < n) (h : Passes m d) :
    Passes (m*n) (d*n + n/2) := dilate_at hm hn (by norm_num : (0:ℝ) < 1/6) h

theorem fold_passes (hm : 0 < m) (hn : 0 < n) (h : Passes (m*n) d) :
    Passes m ((d+(n-1))/n) := fold_at hm hn (η := 1/6) h

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
