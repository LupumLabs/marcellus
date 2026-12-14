import Mhd.Kyp.Hall.Locality.SampledAverage
import Mhd.Kyp.Hall.Locality.SampledQuadrature
import Mhd.Kyp.Hall.Locality.SampledShift

/-!
# Trimming a fixed fraction of the sampled degree

Average inward frequency shifts across dyadic scales. The loss in
sampled error depends on the number of scales alone.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Finset Mhd.Certificates.Polynomial.SignedMoments

variable {m d h r : ℕ} {η : ℝ}

theorem trim_of_room (hr : 0 < r) (hh : 0 < h)
    (hl : 3*(2^r*h) ≤ d) (hu : 2*d+2^r*h ≤ m) (hp : PassesAt m d η) (he : η ≤ 1) :
    PassesAt m (d-h) (η+36/r) := by
  obtain ⟨a,ha,hb⟩ := hp
  have hf := coeff_good ha hb
  have bound : ∀ i : ℕ, i < m → |value a (cos (point m i))| ≤ 1 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with hi'|hi'
    · simp [hi',point,ha]
    exact (hf.2 i hi' hi).le.trans he
  obtain ⟨g,hg,hd⟩ := quadrature_of_room (by positivity) hl hu (Harmonics.of_coeff a) bound
  obtain ⟨w,hw,hs,ht⟩ := shifts hr hh
  rw [show (36:ℝ)/r = 4*(9/r) by ring]
  apply average hf hg _ hw hs ht
  intro k hk
  obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
  exact (hd k hk₂).mono (by omega)

theorem trim (hr : 0 < r) (hh : 0 < h) (hm : 128*(2^r*h) ≤ m)
    (hl : m ≤ 4*d) (hu : 32*d ≤ 15*m) (hp : PassesAt m d η) (he : η ≤ 1) :
    PassesAt m (d-h) (η+36/r) :=
  trim_of_room hr hh (by omega) (by omega) hp he

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
