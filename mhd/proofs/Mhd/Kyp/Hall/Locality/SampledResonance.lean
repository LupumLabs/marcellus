import Mhd.Kyp.Hall.Locality.SampledResonanceAlternation
import Mhd.Kyp.Hall.Locality.SampledResonanceKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Exact errors at reciprocal bandwidths

On a circle of 2qn points the degree-n problem has contacts at
1, q, 2q, ..., nq. The first contact fixes the coefficient of the
kernel. Its finite correction tends to a tangent law as n grows.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Filter Topology Resonance Mhd.Kyp.Hall.Locality.CosineExchange

variable {q n : ℕ}

private theorem room (hq : 2 ≤ q) (hn : 0 < n) : n < 2*(q*n)/2 := by
  have h := Nat.mul_le_mul_right n hq
  omega

private theorem contacts (hq : 2 ≤ q) (hn : 0 < n) :
    ∃ s : Fin (n+1) → Fin (2*(q*n)/2), StrictMono s ∧
      ∀ i, (s i).val+1 = max 1 (q*i.val) := by
  have h := room hq hn
  let s : Fin (n+1) → Fin (2*(q*n)/2) := fun i =>
    ⟨q*i.val-1, by
      have := Nat.mul_le_mul_left q (show i.val ≤ n by omega)
      omega⟩
  refine ⟨s,?_,fun i => by dsimp [s]; omega⟩
  intro i j hij
  have h' := Nat.mul_le_mul_left q (show i.val+1 ≤ j.val from hij)
  rw [Nat.mul_add,mul_one] at h'
  change q*i.val-1 < q*j.val-1
  omega

private theorem step (hq : 2 ≤ q) (hn : 0 < n) (i : Fin (2*(q*n)/2)) :
    angle (2*(q*n)) i = ↑(i.val+1:ℕ)*(π/q/n) := by
  have : 0 < q := by omega
  unfold angle
  push_cast
  field_simp

/-- Exact evaluation norm on every even grid with q steps per half wave. -/
theorem minimumMass_resonance (hq : 2 ≤ q) (hn : 0 < n) :
    minimumMass (2*(q*n)) n =
      1 + 2*n*tan (π/q/2)*tan (π/q/n/2) := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have hq₀ : 0 < (q:ℝ) := zero_lt_one.trans hq'
  have ha : 0 < π/q := by positivity
  have hp : π/q < π := div_lt_self pi_pos hq'
  have he : (q:ℝ)*(π/q) = π := mul_div_cancel₀ _ hq₀.ne'
  obtain ⟨s,hs,hc⟩ := contacts hq hn
  rw [← trial_zero]
  refine minimumMass_of_alternation (room hq hn) (trial_degree _ _) ?_ s hs ?_
  · intro i
    refine trial_bound ha hp he hn ?_ (angle_mem i).2 (i.val+1) ?_
    · rw [step hq hn]
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.succ_pos i.val)
    rw [step hq hn]
    field_simp
  intro i
  rcases Nat.eq_zero_or_pos i.val with h|h
  · rw [step hq hn,hc,h,mul_zero,max_eq_left (by omega),Nat.cast_one,one_mul,
      trial_first ha hp hn,pow_zero]
  apply trial_multiple (angle_mem _).1 (angle_mem _).2
  have hm : 1 ≤ q*i.val := Nat.mul_pos (by omega) h
  rw [step hq hn,hc,max_eq_right hm,Nat.cast_mul]
  field_simp

theorem bestError_resonance (hq : 2 ≤ q) (hn : 0 < n) :
    bestError (2*(q*n)) n = (1 + 2*n*tan (π/q/2)*tan (π/q/n/2))⁻¹ := by
  rw [bestError,if_pos (room hq hn),minimumMass_resonance hq hn]

private theorem mass_tendsto (hq : 2 ≤ q) :
    Tendsto (fun n : ℕ => minimumMass (2*(q*n)) n) atTop
      (𝓝 (1 + π/q*tan (π/q/2))) := by
  have hq₀ : 0 < q := by omega
  let a := π/q/2
  have ht := tendsto_const_div_atTop_nhds_zero_nat a
  have hc := (continuous_cos.tendsto 0).comp ht
  have hs := (continuous_sinc.tendsto 0).comp ht
  have h := (hs.div hc (by simp)).const_mul (π/q*tan (π/q/2))
  simp only [sinc_zero,cos_zero,div_one,mul_one] at h
  refine (h.const_add 1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [minimumMass_resonance hq hn]
  simp only [Pi.div_apply,Function.comp_apply,a]
  rw [sinc_of_ne_zero (by positivity),show π/q/n/2 = π/q/2/n by ring,
    tan_eq_sin_div_cos (π/q/2/n)]
  field_simp

/-- A closed form for the inverse bandwidth at every reciprocal integer
strictly between zero and one. -/
theorem bandwidth_resonance (hq : 2 ≤ q) :
    bandwidth (1 + π/q*tan (π/q/2))⁻¹ = 1/(q:ℝ) := by
  have hq₀ : 0 < q := by omega
  obtain ⟨η,hη,he⟩ := bandwidth_bijective.surjOn
    (show 1/(q:ℝ) ∈ Set.Icc 0 1 from
      ⟨by positivity,one_div_le_one_div_of_le zero_lt_one (by exact_mod_cast (show 1 ≤ q by omega))
        |>.trans (by simp)⟩)
  have hp : 0 < η := hη.1.lt_of_ne (by
    rintro rfl
    rw [bandwidth_zero,eq_div_iff (by positivity),one_mul] at he
    have : (q:ℝ) = 1 := he
    have : q = 1 := by exact_mod_cast this
    omega)
  have hm : Tendsto (fun n : ℕ => 2*(q*n)) atTop atTop :=
    tendsto_atTop_mono (fun n => by
      change n ≤ 2*(q*n)
      have := Nat.mul_le_mul_right n hq
      omega) tendsto_id
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)/↑(2*(q*n):ℕ)) atTop (𝓝 (bandwidth η)) := by
    rw [he]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    push_cast
    field_simp
  have hu := minimumMass_limit (D := id) ⟨hp,hη.2⟩ hm ht
  have h := tendsto_nhds_unique hu (mass_tendsto hq)
  rw [← h,inv_inv,he]

/-- The finite error lies strictly below its limit on every multiple,
so the strict degree test at the limiting tolerance still succeeds. -/
theorem bestError_resonance_lt (hq : 2 ≤ q) (hn : 0 < n) :
    bestError (2*(q*n)) n < (1 + π/q*tan (π/q/2))⁻¹ := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have hq₀ : 0 < (q:ℝ) := zero_lt_one.trans hq'
  have ha := div_lt_self pi_pos hq'
  have hb := div_le_self (show 0 ≤ π/q by positivity)
    (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  have ht := tan_pos_of_pos_of_lt_pi_div_two (show 0 < π/q/2 by positivity) (by linarith)
  have hu := Real.lt_tan (show 0 < π/q/n/2 by positivity) (by linarith)
  have hv : 0 < tan (π/q/n/2) := lt_trans (by positivity) hu
  rw [bestError_resonance hq hn,inv_lt_inv₀ (by positivity) (by positivity)]
  apply add_lt_add_right
  calc
    π/q*tan (π/q/2) = 2*n*tan (π/q/2)*(π/q/n/2) := by field_simp
    _ < _ := mul_lt_mul_of_pos_left hu (by positivity)

/-- The limiting bandwidth hits the exact finite degree on these grids. -/
theorem degreeAt_resonance (hq : 2 ≤ q) (hn : 0 < n) :
    degreeAt (2*(q*n)) (1 + π/q*tan (π/q/2))⁻¹ = n := by
  have hq₀ : 0 < q := by omega
  have h := bestError_resonance_lt hq hn
  have hp := (bestError_mem _ _).1.trans_lt h
  apply le_antisymm ((passes_iff_error hp).mpr h).degree_le
  have he := (bandwidth_bounds hp (show 0 < 2*(q*n) by positivity)).2
  rw [bandwidth_resonance hq] at he
  generalize degreeAt _ _ = d at *
  push_cast at he
  field_simp at he
  have h' : 2*n ≤ 2*d + 1 := by exact_mod_cast he
  omega

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
