import Mhd.Kyp.Hall.Locality.AngleBound
import Mhd.Kyp.Hall.Locality.JetCertificate
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Seventh-order expansion of the physical Hall threshold

The bound applies to every positive rate convention between the two
extreme classes. The half-length m starts at seven, so π/m ≤ 1/2.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope
noncomputable section

open Real

variable {m : ℕ} {rates : Set ℝ}

theorem intermediate_infimum (hm : 3 ≤ m) (lo : strictRates m ⊆ rates)
    (hi : rates ⊆ weakRates m) : sInf rates = sInf (weakRates m) := by
  have h : BddBelow (weakRates m) := ⟨0,fun _ hl => hl.1.le⟩
  have hn : (strictRates m).Nonempty := ⟨_,trial_mem hm⟩
  exact le_antisymm ((csInf_le_csInf (h.mono hi) hn lo).trans_eq (same_infimum hm))
    (csInf_le_csInf h (hn.mono lo) hi)

private theorem normalize {s l : ℝ} (hs : 0 < s) (hl : 0 < l) :
    √(scale s l) / s^2 = l / √(147/32) := by
  rw [scale,sqrt_mul (by norm_num),sqrt_sq (by positivity),
    show (32:ℝ)/147 = (147/32)⁻¹ by norm_num,sqrt_inv]
  field_simp

theorem physical_expansion (hm : 7 ≤ m) (lo : strictRates m ⊆ rates)
    (hi : rates ⊆ weakRates m) :
    let x := π/(m:ℝ)
    |sInf rates / √(147/32) - angle x| ≤ x^8/10 := by
  have hm' : 3 ≤ m := by omega
  have hp : (7:ℝ) ≤ m := by exact_mod_cast hm
  have hu : π/(m:ℝ) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith [pi_lt_d2])
  obtain ⟨_,hc⟩ := at_floor hm'
  rw [intermediate_infimum hm' lo hi]
  have h := angle_bound (by positivity) hu hc.pos.le
    (hc.jet_bound (gap_pos hm') (sin_le_one _))
  rwa [normalize (gap_pos hm') (inf_pos hm')] at h

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope
