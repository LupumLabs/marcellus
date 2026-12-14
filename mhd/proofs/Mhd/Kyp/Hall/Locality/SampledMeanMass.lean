import Mhd.Kyp.Hall.Locality.SampledComplement
import Mhd.Kyp.Hall.Locality.SampledInverse

/-!
# Mean absolute mass on the full even grid

The complementary signed rule counts each reflected pair twice and
the Nyquist sample once. Restoring the normalized value at zero adds
exactly one to its variation before division by the full grid size.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Finset Mhd.Certificates.Polynomial.SignedMoments

variable {n r : ℕ}

/-- The minimum full-grid mean of a normalized cosine polynomial is
attained by the multiplier of a minimum-variation signed rule. -/
theorem meanMass_min (hr : 0 < r) (hn : r ≤ n) :
    IsLeast {z : ℝ | ∃ g, Harmonics (r-1) g ∧ g 0 = 1 ∧
      (∑ j ∈ range (2*n), |g (point (2*n) j)|) / (2*(n:ℝ)) = z}
      ((1+minimumMass (2*n) (n-r))/(2*(n:ℝ))) := by
  have hn' := hr.trans_le hn
  have hd : n-r+(r-1)+1 = 2*n/2 := by omega
  have hsum (g : ℝ → ℝ) (hg : Harmonics (r-1) g) (hg0 : g 0 = 1) :
      (∑ j ∈ range (2*n), |g (point (2*n) j)|) = 1 + complementMass (2*n) g := by
    rw [← sum_range_add_sum_Ico _ (by omega : 1 ≤ 2*n),sum_range_one,
      show point (2*n) 0 = 0 by simp [point],hg0,abs_one,hg.reflected_mass hn',
      complementMass_even hn']
  obtain ⟨⟨w,hw,hm⟩,hmin,_⟩ := minimumMass_spec (show n-r < 2*n/2 by omega)
  obtain ⟨g,⟨hg,hg0,he⟩,_⟩ := (moments_iff_topWeight hd).mp hw
  have heq : complementMass (2*n) g = minimumMass (2*n) (n-r) :=
    (congrArg mass (funext he)).symm.trans hm
  refine ⟨⟨g,hg,hg0,by rw [hsum g hg hg0,heq]⟩,?_⟩
  rintro z ⟨u,hu,hu0,rfl⟩
  rw [hsum u hu hu0]
  exact div_le_div_of_nonneg_right (add_le_add_right (hmin _ (hu.moments hu0 hd)) _)
    (by positivity)

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
