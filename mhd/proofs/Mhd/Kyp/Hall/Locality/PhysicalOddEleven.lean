import Mhd.Kyp.Hall.Locality.PhysicalOdd
import Mhd.Kyp.Hall.Locality.PhysicalAffine
import Mhd.Kyp.Hall.Locality.SampledOddMass
import Mhd.Kyp.Hall.Locality.SampledRadius
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The upper end of the radius bracket is sharp

For eleven parity sites the full rule has mass strictly above six.
Discounting its first squared-frequency moment puts it below six.
This excludes radius seven even though degree four passes.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
noncomputable section

open Real Finset Sampled Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments
open Mhd.Certificates.Polynomial.SignedMoments.Exchange

variable {m d : ℕ}

/-- An ordinary primal and a discounted rule of the same degree locate
both physical minima at the upper endpoint. -/
theorem radii_of_odd_mass (hm : 3 ≤ m) (hp : Passes m d)
    {a : Fin (m/2) → ℝ} (ha : Moments d (node m) a)
    (h : mass a ≤ 6 + 2/55 * ∑ i, |a i| * gap (m := m) i) :
    scalarDegree m = d ∧ weakRadius m = 2*d ∧ strictRadius m = 2*d := by
  obtain ⟨hw,_,_,hle,hu⟩ := radius_bracket hm
  obtain ⟨D,hD⟩ := (weak_iff hm).mp hw
  have hlow : 2*d ≤ weakRadius m := le_of_not_gt fun hr => h.not_gt (D.odd_mass hr hD ha)
  have hd : scalarDegree m ≤ d := Nat.sInf_le (s := {e | Passes m e}) hp
  omega

private theorem eleven_mass :
    6 < mass (topWeight 11) ∧
    mass (topWeight 11) ≤ 6 + 2/55 * ∑ i, |topWeight 11 i| * gap (m := 11) i := by
  let x := π/22
  have hx : 0 < x := by unfold x; positivity
  have hu : x < 1/7 := by unfold x; linarith only [pi_lt_d4]
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx (by unfold x; linarith only [pi_pos])
  have h₁ : 7 < 1/sin x := by
    rw [lt_div_iff₀ hs]
    linarith only [sin_le hx.le,hu]
  have h₂ : 1/sin x < 141/20 := by
    rw [div_lt_iff₀ hs]
    have hl : 3.14/22 < x := by unfold x; linarith only [pi_gt_d2]
    linarith only [hl,sin_gt_sub_cube hx (by linarith only [hu]),pow_le_pow_left₀ hx.le hu.le 3]
  have h₃ : 0 < 1/sin (3*x) :=
    one_div_pos.mpr (sin_pos_of_pos_of_lt_pi (by positivity) (by unfold x; linarith only [pi_pos]))
  have h := topWeight_odd_masses 5
  norm_num [-one_div] at h
  change mass (topWeight 11) = 1/sin x-1 ∧
    4*(∑ i, |topWeight 11 i| * gap (m := 11) i) = 1/sin x+1/sin (3*x) at h
  constructor <;> linarith only [h.1,h.2,h₁,h₂,h₃]

/-- On 22 physical sites both minima are exactly twice the scalar degree. -/
theorem radii_eleven :
    scalarDegree 11 = 4 ∧ weakRadius 11 = 8 ∧ strictRadius 11 = 8 := by
  have ht : Moments 4 (node 11) (topWeight 11) := topWeight_moments rfl
  refine radii_of_odd_mass (by decide) ?_ ht eleven_mass.2
  apply (passes_iff _ _).mpr
  intro w hw
  rw [moments_ext (node_injective 11) hw ht (s := univ) (by simp) (by simp)]
  exact eleven_mass.1

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
