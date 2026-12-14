import Mhd.Kyp.Hall.Locality.SampledConcentration
import Mhd.Kyp.Hall.Locality.SampledRadius

/-!
# Concentration and rate at the sampled threshold

Reproducing the normalized Fejér kernel forces positive weight near
the first few samples. A weighted Cauchy inequality then removes all
individual frequencies from the finite-rate obstruction. In particular
bounded quadratic rate requires a uniform gap above mass six.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Mhd.HallCycle Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments

variable {m R : ℕ} {w : Fin (m/2) → ℝ} [NeZero (2*m)] {l : ℝ} {B : Storage m}

theorem rate_mass (hm : 3 ≤ m) (hs : LiveSymm B) (hw : Weak 0 l B) (hb : Radius R B)
    (hr : Moments (R/2+1) (node m) w) :
    75*((R/2:ℕ)+2:ℝ)^4 ≤ 16*l^2*(mass w+1)*(mass w-6) := by
  have h := inverse_cost hr
  have h' := dual_rate hm hs hw hb hr
  have hu : 0 ≤ mass w+1 := by linarith only [mass_gt_six hm hs hw hb hr]
  push_cast at h
  linarith only [h,mul_le_mul_of_nonneg_left h' hu]

/-- Bounded rate after division by m² forces a uniform gap above six.
The right side must stay positive even as the sample count grows. -/
theorem mass_gap (hm : 3 ≤ m) (hs : LiveSymm B) (hw : Weak 0 l B) (hb : Radius R B)
    (hr : Moments (R/2+1) (node m) w) {c : ℝ} (hc : |l| ≤ c*(m:ℝ)^2) :
    75*(5/14)^4 ≤ 16*c^2*(mass w+1)*(mass w-6) := by
  have a := RadiusBound.weak_radius hs hw hb
  have h : 5/14*(m:ℝ) ≤ ((R/2:ℕ)+2:ℝ) := by
    have h' : 5*(m:ℝ) ≤ 14*((R/2:ℕ)+2:ℝ) := by
      exact_mod_cast (show 5*m ≤ 14*(R/2+2) by omega)
    linarith only [h']
  have h' := mass_gt_six hm hs hw hb hr
  have hu : l^2 ≤ (c*(m:ℝ)^2)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hc 2
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)^4 by positivity)
  linarith only [pow_le_pow_left₀ (by positivity) h 4,rate_mass hm hs hw hb hr,
    mul_le_mul_of_nonneg_right hu (mul_nonneg (by linarith only [h'] : 0 ≤ mass w+1)
      (sub_nonneg.mpr h'.le))]

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
