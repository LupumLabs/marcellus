import Mhd.Kyp.Hall.Locality.SampledResonanceEndpoint

/-!
# The sparse error law down to degree one

Chebyshev composition multiplies the degree by k and increases the
excess evaluation norm by at least k². Choose k tending to infinity
while the enlarged degree still occupies a vanishing fraction of the
grid. The growing-degree law now bounds the deficit even at bounded
degrees. A shifted Chebyshev polynomial gives the reverse bound.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Filter Topology Real Polynomial Polynomial.Chebyshev
open Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments
open Mhd.Certificates.Polynomial.SignedMoments.Exchange

variable {m d k : ℕ}

/-- Multiplication of degree on the same grid by Chebyshev composition. -/
theorem minimumMass_chebyshev (hk : 0 < k) (hd : k*d < m/2) :
    (T ℝ k).eval (minimumMass m d) ≤ minimumMass m (k*d) := by
  have hd' : d < m/2 := lt_of_le_of_lt (Nat.le_mul_of_pos_left d hk) hd
  obtain ⟨_,_,hm,a,ha,hb⟩ := minimumMass_spec hd'
  obtain ⟨p,hp,he⟩ := (Harmonics.of_coeff a).as_polynomial
  have hp₁ : p.eval 1 = 1 := by simpa using (he 0).trans (by simpa using ha)
  let q := (T ℝ k).comp (C (minimumMass m d)*p)
  have hq : q.natDegree < k*d+1 := by
    apply Nat.lt_succ_of_le
    refine natDegree_comp_le.trans ?_
    rw [natDegree_T,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans hp)
  have hq₁ : q.eval 1 = (T ℝ k).eval (minimumMass m d) := by
    simp only [q,eval_comp,eval_mul,eval_C,hp₁,mul_one]
  have hq' (i) : |q.eval (node m i)| ≤ 1 := by
    have hmi : 0 < minimumMass m d := zero_lt_one.trans_le hm
    have hb' : |minimumMass m d * p.eval (node m i)| ≤ 1 := by
      rw [abs_mul,abs_of_pos hmi,node,he]
      exact (mul_le_mul_of_nonneg_left (hb i) hmi.le).trans_eq
        (by rw [bestError,if_pos hd',mul_inv_cancel₀ hmi.ne'])
    obtain ⟨hl,hu⟩ := abs_le.mp hb'
    unfold q
    rw [eval_comp,eval_mul,eval_C,← cos_arccos hl hu,T_real_cos]
    exact abs_cos_le_one _
  obtain ⟨⟨w,hw,hw'⟩,_⟩ := minimumMass_spec hd
  rw [← hq₁,← reproduce_polynomial hw hq,← hw',mass]
  refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hq' i)

private theorem error_mass (hd : d < m/2) :
    bestError m d * minimumMass m d = 1 := by
  rw [bestError,if_pos hd,inv_mul_cancel₀ (zero_lt_one.trans_le
    (minimumMass_spec hd).2.2.1).ne']

/-- The normalized deficit at the lower degree is controlled by that
at the larger degree. The factor on the left tends to one on sparse grids. -/
theorem bestError_amplify (hk : 0 < k) (hd : k*d < m/2) :
    bestError m (k*d) * ((k:ℝ)^2 * (1-bestError m d)) ≤ 1-bestError m (k*d) := by
  have hd' : d < m/2 := lt_of_le_of_lt (Nat.le_mul_of_pos_left d hk) hd
  have hm := (minimumMass_spec hd').2.2.1
  have h : 1-bestError m d ≤ minimumMass m d-1 := by
    linarith only [error_mass hd',mul_nonneg (sub_nonneg.mpr hm)
      (sub_nonneg.mpr (bestError_mem m d).2)]
  have hg := chebyshev_growth (sub_nonneg.mpr hm) k
  rw [add_sub_cancel] at hg
  have hu := (mul_le_mul_of_nonneg_left h (sq_nonneg (k:ℝ))).trans
    (le_sub_iff_add_le'.mpr (hg.trans (minimumMass_chebyshev hk hd)))
  refine (mul_le_mul_of_nonneg_left hu (bestError_mem m (k*d)).1).trans_eq ?_
  rw [mul_sub,error_mass hd,mul_one]

/-- A finite, asymptotically sharp lower bound for the error deficit. -/
theorem bestError_deficit (hm : 3 ≤ m) (d : ℕ) :
    π^2/2 * (2*(d:ℝ)/m)^2 * bestError m d ≤ 1-bestError m d := by
  have hm' : 0 < m := by omega
  have ht : π/m ≤ tan (π/m) := le_tan (by positivity)
    (div_lt_div_of_pos_left pi_pos (by norm_num) (by exact_mod_cast (show 2 < m by omega)))
  let b := (T ℝ d).eval (1+2*tan (π/m)^2)
  have hg : 1 + π^2/2 * (2*(d:ℝ)/m)^2 ≤ b := by
    apply le_trans _ (chebyshev_growth (by positivity) d)
    rw [show π^2/2 * (2*(d:ℝ)/m)^2 = (d:ℝ)^2*(2*(π/m)^2) by ring]
    gcongr
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hg
  have he : bestError m d * b ≤ 1 := by
    by_contra! h
    have hp : PassesAt m 0 (bestError m d*b) :=
      passes_of_good (Harmonics.const 0 1) ⟨rfl,fun _ _ _ => by simpa only [abs_one]⟩
    have hu : PassesAt m (0+d) (bestError m d*b/b) := boost_chebyshev hm hp d
    rw [zero_add,mul_div_cancel_right₀ _ hb.ne',passes_iff_error_or_empty] at hu
    exact hu.elim (by omega) (lt_irrefl _)
  linarith only [he,mul_le_mul_of_nonneg_left hg (bestError_mem m d).1]

variable {M D : ℕ → ℕ}

private theorem amplify_sparse (hm : Tendsto M atTop atTop)
    (hd : ∀ᶠ i in atTop, 0 < D i)
    (ht : Tendsto (fun i => 2*(D i:ℝ)/M i) atTop (𝓝 0)) :
    ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧
      Tendsto (fun i => 2*(↑(K i*D i:ℕ):ℝ)/M i) atTop (𝓝 0) := by
  let x (i : ℕ) := 2*(D i:ℝ)/M i
  have hp : ∀ᶠ i in atTop, 0 < x i := by
    filter_upwards [hm.eventually (eventually_gt_atTop 0),hd] with i hi hj
    unfold x
    positivity
  have h : Tendsto (fun i => √(x i)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [sqrt_zero] using ht.sqrt,?_⟩
    exact hp.mono fun _ hi => sqrt_pos.mpr hi
  let K (i : ℕ) := ⌊(√(x i))⁻¹⌋₊
  refine ⟨K,tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp h),?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nhdsWithin_iff.mp h).1 (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hp] with i hi
  rw [Nat.cast_mul,show 2*((K i:ℝ)*D i)/M i = K i*x i by unfold x; ring]
  have hu : (K i:ℝ) ≤ (√(x i))⁻¹ := Nat.floor_le (by positivity)
  exact (mul_le_mul_of_nonneg_right hu hi.le).trans
    ((inv_mul_le_iff₀ (sqrt_pos.mpr hi)).mpr (mul_self_sqrt hi.le).ge)

private theorem sparse_room (hm : Tendsto M atTop atTop)
    (ht : Tendsto (fun i => 2*(D i:ℝ)/M i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, D i < M i/2 := by
  filter_upwards [hm.eventually (eventually_gt_atTop 3),
    ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with i hi h
  have hp : 0 < M i := by omega
  rw [div_lt_div_iff₀ (by positivity) (by norm_num),one_mul] at h
  have : 2*D i*2 < M i := by exact_mod_cast h
  omega

private theorem error_tendsto_one (hm : Tendsto M atTop atTop)
    (ht : Tendsto (fun i => 2*(D i:ℝ)/M i) atTop (𝓝 0)) :
    Tendsto (fun i => bestError (M i) (D i)) atTop (𝓝 1) :=
  bestError_limit (Set.right_mem_Icc.mpr zero_le_one) hm
    ((sparse_room hm ht).mono fun _ hi => hi.le) (by rw [bandwidth_one]; exact ht)

/-- Every positive degree has the same leading coefficient in the sparse
regime. The degrees may be fixed or oscillate between bounded and
unbounded subsequences, independently of grid parity. -/
theorem bestError_sparse_limit_of_pos (hm : Tendsto M atTop atTop)
    (hd : ∀ᶠ i in atTop, 0 < D i)
    (ht : Tendsto (fun i => 2*(D i:ℝ)/M i) atTop (𝓝 0)) :
    Tendsto (fun i => (1-bestError (M i) (D i))/(2*(D i:ℝ)/M i)^2)
      atTop (𝓝 (π^2/2)) := by
  obtain ⟨K,hk,hu⟩ := amplify_sparse hm hd ht
  have hkd : Tendsto (fun i => K i*D i) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hk
    exact hd.mono fun _ hi => Nat.le_mul_of_pos_right _ hi
  have hl := (error_tendsto_one hm ht).const_mul (π^2/2)
  have hh := (bestError_sparse_limit hm hkd hu).div (error_tendsto_one hm hu) one_ne_zero
  rw [mul_one] at hl
  rw [div_one] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
  · filter_upwards [hm.eventually (eventually_gt_atTop 3),hd] with i hi hj
    rw [le_div_iff₀ (by positivity),mul_right_comm]
    exact bestError_deficit hi.le _
  filter_upwards [hm.eventually (eventually_gt_atTop 0),hd,hk.eventually (eventually_gt_atTop 0),
    sparse_room hm hu] with i hi hj hki hr
  have he : 0 < bestError (M i) (K i*D i) := by
    have h := zero_lt_one.trans_le (minimumMass_spec hr).2.2.1
    rw [bestError,if_pos hr]
    positivity
  rw [Pi.div_apply,le_div_iff₀ he,Nat.cast_mul]
  field_simp
  linarith only [bestError_amplify hki hr]

/-- In particular, the coefficient for each fixed degree is independent
of the parity and arithmetic of the grid. -/
theorem bestError_fixed_degree_limit (d : ℕ) :
    Tendsto (fun m : ℕ => (m:ℝ)^2 * (1-bestError m d)) atTop (𝓝 (2*π^2*d^2)) := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · rw [Nat.cast_zero,zero_pow (by decide : 2 ≠ (0:ℕ)),mul_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    obtain ⟨a,ha,hb⟩ := bestError_attained m 0
    have hv := hb ⟨0,by omega⟩
    simp [value] at ha hv
    have h : bestError m 0 = 1 :=
      le_antisymm (bestError_mem _ _).2 (by simpa [ha] using hv)
    rw [h,sub_self,mul_zero]
  have h := (bestError_sparse_limit_of_pos (M := id) (D := fun _ => d)
    tendsto_id (Eventually.of_forall fun _ => hd)
    (tendsto_const_div_atTop_nhds_zero_nat (2*(d:ℝ)))).const_mul ((2*(d:ℝ))^2)
  rw [show 2*π^2*(d:ℝ)^2 = (2*(d:ℝ))^2*(π^2/2) by ring]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [id_eq]
  field_simp

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
