import Mhd.Kyp.Hall.Locality.SampledCertificate

/-!
# A bandwidth for every tolerance

A complementary Fejér window bounds the degree from below on even grids.
Truncating the full Fourier sum gives an upper bound on every grid.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Finset Filter Topology
open Mhd.Certificates.Polynomial.SignedMoments

variable {m n d : ℕ} {η ξ : ℝ}

theorem bandwidth_limit (hη : 0 < η) :
    Tendsto (fun m : ℕ => 2*(degreeAt m η:ℝ)/m) atTop (𝓝 (bandwidth η)) := by
  have lo : Tendsto (fun m : ℕ => bandwidth η-1/m) atTop (𝓝 (bandwidth η)) := by
    simpa using (tendsto_const_nhds (x := bandwidth η)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  have hi : Tendsto (fun m : ℕ => bandwidth η+2/m) atTop (𝓝 (bandwidth η)) := by
    simpa using (tendsto_const_nhds (x := bandwidth η)).add
      (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
  refine lo.squeeze' hi ?_ ?_ <;> filter_upwards [eventually_gt_atTop 0] with m hm
  · rw [sub_le_iff_le_add,← add_div]
    exact (bandwidth_bounds hη hm).2
  rw [← sub_le_iff_le_add,← sub_div]
  exact (bandwidth_bounds hη hm).1

/-- The complementary frequency interval supports a positive kernel.
Its mass off zero is (n+d)/(n-d), including the unpaired last sample. -/
theorem PassesAt.fejer_bound (hp : PassesAt (2*n) d η) (hd : d < n) :
    (n:ℝ)-d ≤ η*(n+d) := by
  obtain ⟨a,ha,hb⟩ := hp
  let f (t : ℝ) := value a (cos t)
  let g := fejer (n-d)
  let x := point (2*n)
  have hf : Good η (2*n) f := coeff_good ha hb
  have hn : 0 < n-d := by omega
  have hg : g 0 = 1 := fejer_zero hn
  have hs : ∑ j ∈ Ico 1 (2*n), g (x j) = (↑(2*n:ℕ):ℝ)/(n-d)-1 := by
    have h := fold_fejer_of_le hn (show n-d ≤ 2*n by omega) 0
    simp only [fold,zero_add,Nat.cast_sub hd.le] at h
    rw [sum_Ico_eq_sub _ (by omega),sum_range_one,show x 0 = 0 by simp [x,point],hg]
    exact congrArg (· - 1) h
  have hrec := (Harmonics.of_coeff a).alternating_identity
    (d := d+1) (n := n) (g := g) (by
      rw [show n-(d+1) = n-d-1 by omega]; exact fejer_degree _) hg (by omega) hd
  have h : 1 ≤ η*((↑(2*n:ℕ):ℝ)/(n-d)-1) := by
    calc
      (1:ℝ) = |f 0| := by rw [hf.1,abs_one]
      _ ≤ ∑ j ∈ Ico 1 (2*n), |(-1:ℝ)^(j+1)*(f (x j)*g (x j))| := by
        exact (congrArg abs hrec).trans_le (abs_sum_le_sum_abs _ _)
      _ ≤ ∑ j ∈ Ico 1 (2*n), η*g (x j) := by
        refine sum_le_sum fun j hj => ?_
        have hg' : 0 ≤ g (x j) := fejer_nonneg _ _
        rw [abs_mul,abs_neg_one_pow,one_mul,abs_mul,abs_of_nonneg hg']
        exact mul_le_mul_of_nonneg_right (hf.2 j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2).le hg'
      _ = _ := by rw [← Finset.mul_sum,hs]
  have hpos : 0 < (n:ℝ)-d := sub_pos.mpr (by exact_mod_cast hd)
  push_cast at h
  field_simp at h
  linarith only [h]

/-- The retained sum is the negative of the discarded tail on every live sample. -/
theorem passes_truncated (hd : 2*d+1 ≤ m) (he : (m:ℝ) < (1+η)*(2*d+1)) :
    PassesAt m d η := by
  let n := 2*d+1
  have hn : 0 < n := by unfold n; omega
  have hm := hn.trans_le hd
  have hn' : (n:ℝ) = 2*d+1 := by simp [n]
  have hd' : n/2 = d := by unfold n; omega
  have h := dirichlet_degree n
  rw [hd'] at h
  refine passes_of_good h ⟨dirichlet_zero hn,?_⟩
  intro j hj hu
  let f (i : ℕ) := cos (((i:ℝ)-(n/2:ℕ))*point m j)
  have hz : ∑ i ∈ range m, f i = 0 := by
    have hf := fold_wave hm j (-(↑(n/2:ℕ)*(2*π)))
    rw [if_neg (Nat.not_dvd_of_pos_of_lt hj hu),fold] at hf
    refine Eq.trans (sum_congr rfl fun i _ => ?_) hf
    unfold f point
    congr 1
    ring
  rw [← sum_range_add_sum_Ico _ hd] at hz
  have htail : |∑ i ∈ range n, f i| ≤ (m:ℝ)-n := by
    rw [eq_neg_of_add_eq_zero_left hz,abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => abs_cos_le_one _)).trans ?_)
    simp [Nat.cast_sub hd,hn']
  rw [dirichlet,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 1/n),one_div,← div_eq_inv_mul,
    div_lt_iff₀ (by positivity)]
  exact htail.trans_lt (by rw [hn']; linarith only [he])

theorem bandwidth_lower (hη : 0 < η) : (1-η)/(1+η) ≤ bandwidth η := by
  have ht := (bandwidth_limit hη).comp
    (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n by omega) tendsto_id)
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  by_cases hd : degreeAt (2*n) η < n
  · linarith only [(passes_degreeAt (2*n) hη).fejer_bound hd]
  have h : (n:ℝ) ≤ degreeAt (2*n) η := by exact_mod_cast le_of_not_gt hd
  linarith only [h,mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) n),
    mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) (degreeAt (2*n) η))]

theorem bandwidth_upper (hη : 0 < η) : bandwidth η ≤ 1/(1+η) := by
  have ht := (bandwidth_limit hη).sub (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  rw [sub_zero] at ht
  apply le_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [← sub_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hd := (passes_full_at m hη).degree_le
  generalize h : degreeAt m η = d at *
  cases d with
  | zero => push_cast; linarith only [hη,Nat.cast_nonneg (α := ℝ) m]
  | succ d =>
    by_contra! he
    have hp : PassesAt m d η := passes_truncated (by omega) (by push_cast at he; linarith only [he])
    have := hp.degree_le
    omega

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
