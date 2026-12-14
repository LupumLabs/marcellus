import Mhd.Kyp.Hall.Locality.Construction
import Mhd.Kyp.Hall.Locality.ModeRate

/-!
# Sharp asymptotic rate on periodic Hall cycles

Under live symmetry, choosing the contrast independently at every size
and dropping storage bounds cannot improve the leading rate achieved by
the strict homogeneous trial. Infima avoid any assumption of attainment.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Real Filter Topology Mhd.HallCycle

/-- Positive rates with arbitrary real contrast, live symmetry and weak
performance. No storage window or preservation condition is imposed. -/
def weakRates (m : ℕ) : Set ℝ :=
  {l | 0 < l ∧ ∃ (_ : NeZero (2*m)) (c : ℝ) (B : Storage m), LiveSymm B ∧ Weak c l B}

/-- Positive rates at zero contrast with strict performance, preservation,
live symmetry and the open storage window on nonzero live inputs. -/
def strictRates (m : ℕ) : Set ℝ :=
  {l | 0 < l ∧ ∃ (_ : NeZero (2*m)) (B : Storage m), Admissible B ∧ Strict 0 l B}

theorem strict_subset_weak (m : ℕ) : strictRates m ⊆ weakRates m := by
  rintro l ⟨hl,inst,B,hb,h⟩
  exact ⟨hl,inst,0,B,hb.symmetric,h.weak⟩

theorem trial_mem {m : ℕ} (hm : 3 ≤ m) : trialRate m ∈ strictRates m := by
  haveI : NeZero (2*m) := ⟨by omega⟩
  exact ⟨trialRate_pos m hm,inferInstance,homogeneous_trial hm⟩

theorem rate_floor {m : ℕ} (hm : 3 ≤ m) {l : ℝ} (hl : l ∈ weakRates m) :
    Real.sqrt (147/32) * (m:ℝ)^2 / π^2 < l := by
  obtain ⟨hp,inst,c,B,hs,hw⟩ := hl
  have h := hw.quadratic_rate hs hm
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  linarith only [h]

/-- Applies to every intermediate admissibility convention, including
fixed zero contrast with weak performance and the open storage window. -/
theorem sharp_rate_limit (rates : ℕ → Set ℝ)
    (h : ∀ m, 3 ≤ m → strictRates m ⊆ rates m ∧ rates m ⊆ weakRates m) :
    Tendsto (fun m : ℕ => sInf (rates m) / (m:ℝ)^2) atTop (𝓝 (Real.sqrt (147/32) / π^2)) := by
  refine optimal_rate_limit _ ?_ ?_
  · intro m hm
    obtain ⟨lo,hi⟩ := h m hm
    exact le_csInf ⟨_,lo (trial_mem hm)⟩ fun _ hl => (rate_floor hm (hi hl)).le
  · intro m hm
    obtain ⟨lo,hi⟩ := h m hm
    exact csInf_le ⟨0,fun _ hl => (hi hl).1.le⟩ (lo (trial_mem hm))

theorem endpoint_limits :
    Tendsto (fun m : ℕ => sInf (strictRates m) / (m:ℝ)^2) atTop (𝓝 (Real.sqrt (147/32) / π^2)) ∧
    Tendsto (fun m : ℕ => sInf (weakRates m) / (m:ℝ)^2) atTop (𝓝 (Real.sqrt (147/32) / π^2)) :=
  ⟨sharp_rate_limit _ fun m _ => ⟨Set.Subset.rfl,strict_subset_weak m⟩,
   sharp_rate_limit _ fun m _ => ⟨strict_subset_weak m,Set.Subset.rfl⟩⟩

end
end Mhd.Kyp.Hall.Model.Cycle
