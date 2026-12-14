import Navier.FreeSurfaceResponseCurl.WetChartHandoff.SignedSweep
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Interval
import Navier.WetChartSource.Meaning

/-! Exact normalized time moments and the native correction for an affine sweep. -/

namespace Navier.FreeSurfaceResponseCurl.WetChartHandoff

open NavierWetChartSource Aeneas.Std
open ReciprocalGraph (Bounds)
open Real
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def radau (f : ℝ → ℝ) : ℝ := (3 / 4) * f (1 / 3) + (1 / 4) * f 1

def timePolynomial (degrees : Finset ℕ) (coeff : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ degrees, coeff k * t ^ k

theorem timePolynomial_integral (degrees : Finset ℕ) (coeff : ℕ → ℝ) :
    (∫ t in (0 : ℝ)..1, timePolynomial degrees coeff t) =
      ∑ k ∈ degrees, coeff k * (1 / (k + 1 : ℝ)) := by
  unfold timePolynomial
  rw [intervalIntegral.integral_finsetSum]
  · simp [intervalIntegral.integral_const_mul, integral_pow]
  · intro k _
    exact (show Continuous (fun t : ℝ => coeff k * t ^ k) by fun_prop).intervalIntegrable 0 1

/-- The general error formula, including degrees outside the extracted word interface. -/
theorem radau_timePolynomial_excess (degrees : Finset ℕ) (coeff : ℕ → ℝ) :
    radau (timePolynomial degrees coeff) - (∫ t in (0 : ℝ)..1, timePolynomial degrees coeff t) =
      ∑ k ∈ degrees, coeff k * excessMoment k := by
  rw [timePolynomial_integral]
  simp only [radau, timePolynomial, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [excessMoment, one_pow, mul_one]
  ring

variable (degrees : Finset ℕ)

def momentWord (words : U32 × U32) : ℝ := (words.1.val : ℝ) / (words.2.val : ℝ)

/-- The accumulated coefficient intervals can be signed independently at
every node. The native descriptor already cancels the low moments. -/
def excessBounds (word : ℕ → U32 × U32) (coeff : ℕ → Bounds) : Bounds :=
  Bounds.sum degrees (fun k => Bounds.scale (momentWord (word k)) (coeff k))

theorem excessBounds_contains (coeff : ℕ → ℝ) (enclosure : ℕ → Bounds)
    (input : ℕ → U32) (result : ℕ → U32 × U32)
    (index : ∀ k ∈ degrees, (input k).val = k)
    (admitted : ∀ k ∈ degrees, k ≤ 10)
    (called : ∀ k ∈ degrees, radau_excess (input k) = .ok (some (result k)))
    (contained : ∀ k ∈ degrees, (enclosure k).Contains (coeff k)) :
    (excessBounds degrees result enclosure).Contains
      (radau (timePolynomial degrees coeff) - (∫ t in (0 : ℝ)..1, timePolynomial degrees coeff t)) := by
  rw [radau_timePolynomial_excess]
  apply Bounds.sum_contains
  intro k hk
  obtain ⟨n, d, computed, _, value⟩ :=
    radau_excess_sound (input k) (by rw [index k hk]; exact admitted k hk)
  have same : result k = (n, d) := Option.some.inj (Result.ok.inj (computed.symm.trans (called k hk))).symm
  rw [index k hk] at value
  have decoded : momentWord (result k) = excessMoment k := by simpa only [same, momentWord] using value
  rw [← decoded]
  exact Bounds.scale_contains (contained k hk) _

end
end Navier.FreeSurfaceResponseCurl.WetChartHandoff
