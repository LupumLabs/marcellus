import Mhd.Frontiers.HallLiveBounds
import Mhd.Frontiers.HallRateBounds

/-! Enlarging the storage class cannot raise the required rate at fixed
contrast, yet the asymptotic coefficient at its own endpoint increases. -/

namespace Mhd.HallContrast

open HallSixLayer

theorem critical_lt_splitCritical : critical < splitCritical :=
  critical_bracket.2.trans (lt_trans (by norm_num [hi]) splitCritical_bounds.1)

theorem live_rate_le_common {c : ℝ} (hc : 0 ≤ c) (hu : c < critical) :
    Locality.minimumRate c ≤ minimumRate c := by
  obtain ⟨_,hm,_⟩ := minimumRate_spec hc hu
  obtain ⟨p,hp⟩ := necessary hm
  apply ((Locality.minimumRate_spec hc (hu.trans critical_lt_splitCritical)).2.1 _).mp
  exact Locality.nearest_iff.mpr ⟨hm.1,.common p,hp⟩

/-- The pointwise rate comparison does not extend to leading constants
when each rate is scaled by distance to its own critical contrast. -/
theorem common_coefficient_lt_live (A : Contact) (B : SplitContact) :
    Real.sqrt A.coefficientSq < Real.sqrt B.coefficientSq :=
  A.coefficient_bounds.2.trans (lt_trans (by norm_num) B.coefficient_bounds.1)

end Mhd.HallContrast
