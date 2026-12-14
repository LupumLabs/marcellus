import Mhd.Kyp.Hall.Locality.RadiusBounds
import Mhd.Kyp.Hall.Locality.StencilRate
import Mhd.Kyp.Hall.Locality.SharpRate

/-!
# A strict price for locality at a feasible radius

Both local rate sets are nonempty. Even after dropping the storage
window and relaxing performance, the radius budget creates a gap
of order m² from the strict dense optimum at zero contrast.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Real Mhd.HallCycle

def stencilRadius (m : ℕ) := 2*((79*m+199)/200)

def localWeakRates (m R : ℕ) : Set ℝ :=
  {l | 0 < l ∧ ∃ (_ : NeZero (2*m)) (B : Storage m), Radius R B ∧ LiveSymm B ∧ Weak 0 l B}

def localStrictRates (m R : ℕ) : Set ℝ :=
  {l | 0 < l ∧ ∃ (_ : NeZero (2*m)) (B : Storage m), Radius R B ∧ Admissible B ∧ Strict 0 l B}

theorem local_subset (m R : ℕ) : localStrictRates m R ⊆ localWeakRates m R := by
  rintro l ⟨hl,inst,B,hr,hb,h⟩
  exact ⟨hl,inst,B,hr,hb.symmetric,h.weak⟩

theorem stencil_mem {m : ℕ} (hm : 3 ≤ m) :
    64/sin (π/m)^2 ∈ localStrictRates m (stencilRadius m) := by
  haveI : NeZero (2*m) := ⟨by omega⟩
  have mp : (1:ℝ) < m := by exact_mod_cast show 1 < m by omega
  have hr := sin_pos_of_pos_of_lt_pi (by positivity : 0 < π/m) (div_lt_self pi_pos mp)
  exact ⟨by positivity,inferInstance,stencil_rounded hm⟩

/-- All rates are positive and the radius constrains the ambient matrix.
No assumption of translation invariance enters either local infimum. -/
theorem locality_cost {m : ℕ} (hm : 2000 ≤ m) :
    let R := stencilRadius m
    sInf (strictRates m) + (m:ℝ)^2/100 < 23/100*(m:ℝ)^2 ∧
    23/100*(m:ℝ)^2 ≤ sInf (localWeakRates m R) ∧
    sInf (localWeakRates m R) ≤ sInf (localStrictRates m R) ∧
    sInf (localStrictRates m R) ≤ 64/sin (π/m)^2 := by
  have h := stencil_mem (by omega : 3 ≤ m)
  have hw := local_subset _ _ h
  have b : BddBelow (localWeakRates m (stencilRadius m)) := ⟨0,fun _ hl => hl.1.le⟩
  refine ⟨?_,le_csInf ⟨_,hw⟩ ?_,csInf_le_csInf b ⟨_,h⟩ (local_subset _ _),
    csInf_le ⟨0,fun _ hl => hl.1.le⟩ h⟩
  · have e := csInf_le (show BddBelow (strictRates m) from ⟨0,fun _ hl => hl.1.le⟩)
      (trial_mem (by omega : 3 ≤ m))
    linarith only [e,RadiusBound.dense_trial_upper hm]
  · rintro l ⟨hl,inst,B,hr,hs,hb⟩
    simpa only [abs_of_pos hl] using (RadiusBound.rounded_premium hm hs hb hr).le

end
end Mhd.Kyp.Hall.Model.Cycle
