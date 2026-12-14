import Mhd.Kyp.Hall.Locality.SampledContinuity

/-!
# The finite minimax problem in limiting coordinates

With live nodes the strict test fails at the optimal error and passes
at every larger tolerance. Using consecutive degrees leaves only one
site of uncertainty. An empty grid admits every tolerance.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Filter Topology Set
open Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments
open Mhd.Certificates.Polynomial.SignedMoments.Exchange

variable {m d : ℕ} {η : ℝ}

/-- Defined for degrees below the number of distinct live nodes. -/
def minimumMass (m d : ℕ) : ℝ := sInf {x : ℝ | ∃ w, Moments d (node m) w ∧ mass w = x}

/-- The nodal polynomial gives zero error from degree ⌊m/2⌋ onward. -/
def bestError (m d : ℕ) : ℝ := if d < m/2 then (minimumMass m d)⁻¹ else 0

theorem minimumMass_spec (hd : d < m/2) :
    (∃ w, Moments d (node m) w ∧ mass w = minimumMass m d) ∧
    (∀ w, Moments d (node m) w → minimumMass m d ≤ mass w) ∧
    1 ≤ minimumMass m d ∧ ∃ a : Coeff d, Primal (node m) a (bestError m d) := by
  obtain ⟨s,_,hw,_,hp,hmin,_⟩ := synthesize (node_injective m)
    (fun i => (node_lt_one i).ne) (d := d) (by simpa using hd)
  have h : minimumMass m d = mass (rule (node m) s) := by
    refine IsLeast.csInf_eq ⟨⟨_,hw,rfl⟩,?_⟩
    rintro _ ⟨w,hw',rfl⟩
    exact hmin w hw'
  rw [bestError,if_pos hd,h]
  refine ⟨⟨_,hw,rfl⟩,hmin,?_,_,hp⟩
  simpa only [hw.total,abs_one,mass] using Finset.abs_sum_le_sum_abs (rule (node m) s) Finset.univ

theorem bestError_attained (m d : ℕ) : ∃ a : Coeff d, Primal (node m) a (bestError m d) := by
  by_cases hd : d < m/2
  · exact (minimumMass_spec hd).2.2.2
  rw [bestError,if_neg hd]
  exact vanishing_primal (fun i => (node_lt_one i).ne) (by rw [Fintype.card_fin]; omega)

theorem bestError_mem (m d : ℕ) : bestError m d ∈ Icc (0:ℝ) 1 := by
  rw [bestError]
  split
  · next hd =>
      have h := (minimumMass_spec hd).2.2.1
      exact ⟨by positivity,inv_le_one_of_one_le₀ h⟩
  exact left_mem_Icc.mpr zero_le_one

theorem passes_iff_error (hη : 0 < η) : PassesAt m d η ↔ bestError m d < η := by
  by_cases hd : d < m/2
  · obtain ⟨⟨w,hw,he⟩,_,hm,a,ha,hb⟩ := minimumMass_spec hd
    constructor
    · rintro ⟨b,hb₁,hb'⟩
      rw [bestError,if_pos hd,inv_lt_iff_one_lt_mul₀ (zero_lt_one.trans_le hm),← he,mul_comm]
      exact hw.strict_bound hb₁ hb'
    exact fun h => ⟨a,ha,fun i => (hb i).trans_lt h⟩
  rw [bestError,if_neg hd,iff_true_intro hη,iff_true]
  exact (strict_iff (node_injective m) (fun i => (node_lt_one i).ne) hη).mpr fun s hs => by
    have := Finset.card_le_univ s
    rw [Fintype.card_fin] at this
    omega

theorem passes_iff_error_or_empty : PassesAt m d η ↔ m < 2 ∨ bestError m d < η := by
  by_cases hm : m < 2
  · obtain ⟨a,ha,_⟩ := bestError_attained m d
    exact iff_of_true ⟨a,ha,fun i : Fin (m/2) => by have := i.isLt; omega⟩ (Or.inl hm)
  rw [or_iff_right hm]
  by_cases h : 0 < η
  · exact passes_iff_error h
  constructor
  · rintro ⟨a,_,ha⟩
    exact (h ((abs_nonneg _).trans_lt (ha ⟨0,by omega⟩))).elim
  exact fun hx => (h ((bestError_mem m d).1.trans_lt hx)).elim

private theorem passes_of_degree_le (hη : 0 < η) (hd : degreeAt m η ≤ d) :
    PassesAt m d η := by
  obtain ⟨a,ha,hb⟩ := passes_degreeAt m hη
  exact passes_of_good ((Harmonics.of_coeff a).mono hd) (coeff_good ha hb)

/-- The inverse bracket has width 1/m, uniformly in the degree. -/
theorem bestError_bracket (hm : 0 < m) (hd : d ≤ m/2) :
    2*(d:ℝ)/m ≤ bandwidth (bestError m d) ∧
      bandwidth (bestError m d) ≤ (2*(d:ℝ)+1)/m := by
  have hm' : 0 < (m:ℝ) := by positivity
  have he := bestError_mem m d
  constructor
  · rcases he.1.eq_or_lt with hz|hp
    · rw [← hz,bandwidth_zero,div_le_iff₀ hm',one_mul]
      exact_mod_cast (show 2*d ≤ m by omega)
    have h : d < degreeAt m (bestError m d) := by
      by_contra! h
      exact lt_irrefl _ ((passes_iff_error hp).mp (passes_of_degree_le hp h))
    have h' : (d:ℝ)+1 ≤ degreeAt m (bestError m d) := by exact_mod_cast h
    exact le_trans (div_le_div_of_nonneg_right (by linarith only [h']) hm'.le)
      (bandwidth_bounds hp hm).1
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := exists_between h
  obtain ⟨ξ,hξ,rfl⟩ := bandwidth_bijective.surjOn
    (show x ∈ Icc (0:ℝ) 1 from ⟨(by positivity : (0:ℝ) ≤ (2*(d:ℝ)+1)/m).trans hx.le,
      hx'.le.trans (bandwidth_bijective.mapsTo he).2⟩)
  have ht := (bandwidth_strict.lt_iff_gt hξ he).mp hx'
  have hp := he.1.trans_lt ht
  have hle : (degreeAt m ξ:ℝ) ≤ d :=
    Nat.cast_le.mpr ((passes_iff_error hp).mpr ht).degree_le
  exact hx.not_ge ((bandwidth_bounds hp hm).2.trans
    (div_le_div_of_nonneg_right (by linarith only [hle]) hm'.le))

/-- Any two grids with separated bandwidth intervals have strictly ordered errors. -/
theorem bestError_cross {n e : ℕ} (hm : 0 < m) (hn : 0 < n) (hd : d ≤ m/2) (he : e ≤ n/2)
    (h : (2*(d:ℝ)+1)/m < 2*(e:ℝ)/n) : bestError n e < bestError m d :=
  (bandwidth_strict.lt_iff_gt (bestError_mem m d) (bestError_mem n e)).mp
    ((bestError_bracket hm hd).2.trans_lt (h.trans_le (bestError_bracket hn he).1))

variable {M D : ℕ → ℕ}

/-- Critical error depends only on limiting bandwidth, including both endpoints. -/
theorem bestError_limit (hη : η ∈ Icc (0:ℝ) 1)
    (hm : Tendsto M atTop atTop) (hd : ∀ᶠ i in atTop, D i ≤ M i/2)
    (ht : Tendsto (fun i => 2*(D i:ℝ)/M i) atTop (𝓝 (bandwidth η))) :
    Tendsto (fun i => bestError (M i) (D i)) atTop (𝓝 η) := by
  have hu : Tendsto (fun i => (2*(D i:ℝ)+1)/M i) atTop (𝓝 (bandwidth η)) := by
    simpa only [add_div,add_zero,Function.comp_def] using
      ht.add ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp hm)
  have h := hm.eventually (eventually_gt_atTop 0)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases h₀ : 0 ≤ a
    · have ha' : a ∈ Icc (0:ℝ) 1 := ⟨h₀,ha.le.trans hη.2⟩
      filter_upwards [h,hd,hu.eventually_lt_const (bandwidth_strict ha' hη ha)] with i hi hdi hx
      exact (bandwidth_strict.lt_iff_gt (bestError_mem _ _) ha').mp
        ((bestError_bracket hi hdi).2.trans_lt hx)
    exact Eventually.of_forall fun i => (lt_of_not_ge h₀).trans_le (bestError_mem _ _).1
  intro a ha
  by_cases h₁ : a ≤ 1
  · have ha' : a ∈ Icc (0:ℝ) 1 := ⟨hη.1.trans ha.le,h₁⟩
    filter_upwards [h,hd,ht.eventually_const_lt (bandwidth_strict hη ha' ha)] with i hi hdi hx
    exact (bandwidth_strict.lt_iff_gt ha' (bestError_mem _ _)).mp
      (hx.trans_le (bestError_bracket hi hdi).1)
  exact Eventually.of_forall fun i => (bestError_mem _ _).2.trans_lt (lt_of_not_ge h₁)

theorem minimumMass_limit (hη : η ∈ Ioc (0:ℝ) 1)
    (hm : Tendsto M atTop atTop)
    (ht : Tendsto (fun i => 2*(D i:ℝ)/M i) atTop (𝓝 (bandwidth η))) :
    Tendsto (fun i => minimumMass (M i) (D i)) atTop (𝓝 η⁻¹) := by
  have hb : bandwidth η < 1 := (bandwidth_upper hη.1).trans_lt
    (by rw [div_lt_iff₀ (by linarith [hη.1] : 0 < 1+η)]; linarith [hη.1])
  have hd : ∀ᶠ i in atTop, D i < M i/2 := by
    have hu := (ht.add ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp hm))
    rw [add_zero] at hu
    filter_upwards [hm.eventually (eventually_gt_atTop 0),hu.eventually_lt_const hb] with i hi h
    simp only [Function.comp_apply,← add_div] at h
    rw [div_lt_iff₀ (by positivity),one_mul] at h
    have a : 2*D i+1 < M i := by exact_mod_cast h
    omega
  refine ((bestError_limit (Ioc_subset_Icc_self hη) hm (hd.mono fun _ h => h.le) ht).inv₀
    hη.1.ne').congr' ?_
  filter_upwards [hd] with i hi
  rw [bestError,if_pos hi,inv_inv]

theorem critical_mass_limit (hm : Tendsto M atTop atTop)
    (ht : Tendsto (fun i => 2*(D i:ℝ)/M i) atTop (𝓝 fraction)) :
    Tendsto (fun i => minimumMass (M i) (D i)) atTop (𝓝 6) := by
  rw [← bandwidth_sixth] at ht
  simpa using minimumMass_limit (by norm_num : (1/6:ℝ) ∈ Ioc 0 1) hm ht

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
