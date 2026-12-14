import Navier.FreeSurfaceResponseCurl.Continuation.Kick

/-! The exact curl measurement of the two finite split fields. -/

namespace Navier.FreeSurfaceResponseCurl.Continuation

open Navier.FreeSurfaceResponse Projection Stretching Transport
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def nativeCurlPair (h k₀ : ℚ) (order : Order) (a b c d : Rate) : Quadratic :=
  ⟨activeCurlMoment h k₀ order a c + activeCurlMoment h k₀ order b d / 2,
    activeCurlMoment h k₀ order a d + activeCurlMoment h k₀ order b c⟩

def nativeEnstrophy (h k₀ : ℚ) (order : Order) (a b : Rate) : Quadratic :=
  ⟨activeCurlMoment h k₀ order a a / 2 + activeCurlMoment h k₀ order b b / 4,
    activeCurlMoment h k₀ order a b⟩

private theorem columnMean_add (p : Parameters) {f g : SlabScalar}
    (hf : Continuous (packed f)) (hg : Continuous (packed g)) :
    columnMean p (fun z x => f z x + g z x) = columnMean p f + columnMean p g := by
  have negative : Continuous (packed fun z x => (-1 : ℝ) * g z x) := hg.const_mul (-1)
  have result := columnMean_sub p hf negative
  rw [columnMean_const_mul] at result
  simpa only [neg_one_mul, sub_neg_eq_add] using result

private theorem curlPairing_comm (p : Parameters) (a b : SlabVelocity) : curlPairing p a b = curlPairing p b a := by
  simp only [curlPairing, mul_comm]

private theorem curlPairing_add_scaled_right (p : Parameters) {a b c : SlabVelocity}
    (sa : SmoothVelocity a) (sb : SmoothVelocity b) (sc : SmoothVelocity c) (t : ℝ) :
    curlPairing p a (fun z x i => b z x i + t * c z x i) =
      curlPairing p a b + t * curlPairing p a c := by
  let density (v : SlabVelocity) : SlabScalar :=
    fun z x => ∑ i, cartesianCurl a z x i * cartesianCurl v z x i
  have continuous (v : SlabVelocity) (sv : SmoothVelocity v) : Continuous (packed (density v)) :=
    continuous_finsetSum _ fun i _ => ((curl_smooth sa i).mul (curl_smooth sv i)).continuous
  have expand : density (fun z x i => b z x i + t * c z x i) =
      fun z x => density b z x + t * density c z x := by
    funext z x
    simp only [density, curl_add_scaled sb sc, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  change columnMean p (density _) = columnMean p (density b) + t * columnMean p (density c)
  have scaled : Continuous (packed fun z x => t * density c z x) := (continuous c sc).const_mul t
  rw [expand, columnMean_add p (continuous b sb) scaled, columnMean_const_mul]

private theorem curlPairing_add_scaled_left (p : Parameters) {a b c : SlabVelocity}
    (sa : SmoothVelocity a) (sb : SmoothVelocity b) (sc : SmoothVelocity c) (t : ℝ) :
    curlPairing p (fun z x i => a z x i + t * b z x i) c =
      curlPairing p a c + t * curlPairing p b c := by
  rw [curlPairing_comm p _ c, curlPairing_add_scaled_right p sc sa sb,
    curlPairing_comm p c a, curlPairing_comm p c b]

/-- The four exact rational curl moments give the physical pairing of
two velocities that each carry an inverse-square-root-of-two part. -/
theorem nativeCurlPair_eq (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (a b c d : Rate) :
    (nativeCurlPair h k₀ order a b c d).denote =
      curlPairing p (phaseVelocity p order a b) (phaseVelocity p order c d) := by
  have sm := rationalVelocity_smooth p order
  unfold nativeCurlPair Quadratic.denote
  push_cast
  simp only [activeCurlMoment_eq_pairing p h k₀ hh hk, phaseVelocity_eq]
  rw [curlPairing_add_scaled_left p (sm a) (sm b) (add_scaled_smooth (sm c) (sm d) inverseRootTwo),
    curlPairing_add_scaled_right p (sm a) (sm c) (sm d),
    curlPairing_add_scaled_right p (sm b) (sm c) (sm d)]
  linear_combination -curlPairing p (rationalVelocity p order b) (rationalVelocity p order d) * inverseRootTwo_sq

/-- The reported coefficients give the slab mean of one half of the actual
curl magnitude squared. The radical coefficient is the cross pairing. -/
theorem nativeEnstrophy_eq (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (a b : Rate) :
    (nativeEnstrophy h k₀ order a b).denote = meanEnstrophy p (phaseVelocity p order a b) := by
  rw [meanEnstrophy_eq_half_curlPairing, ← nativeCurlPair_eq p h k₀ hh hk]
  unfold nativeEnstrophy nativeCurlPair Quadratic.denote
  push_cast
  simp only [activeCurlMoment_eq_pairing p h k₀ hh hk]
  rw [curlPairing_comm p (rationalVelocity p order b) (rationalVelocity p order a)]
  ring

def carriedEnstrophy (h k₀ : ℚ) (order : Order) (dt : ℚ) (a b : Rate) (g : KickRates) : Quadratic :=
  nativeEnstrophy h k₀ order (a + durationRate dt g.rational) (b + durationRate dt g.radical)

def resetEnstrophy (h k₀ : ℚ) (order : Order) (dt : ℚ) (a rate : Rate) : Quadratic :=
  nativeEnstrophy h k₀ order a (durationRate dt rate)

theorem carriedEnstrophy_eq (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (dt : ℚ) (a b : Rate) (g : KickRates) :
    (carriedEnstrophy h k₀ order dt a b g).denote = meanEnstrophy p (secondKickVelocity p order dt a b g) :=
  nativeEnstrophy_eq p h k₀ hh hk order _ _

theorem resetEnstrophy_eq (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (dt : ℚ) (a rate : Rate) :
    (resetEnstrophy h k₀ order dt a rate).denote = meanEnstrophy p (resetKickVelocity p order dt a rate) :=
  nativeEnstrophy_eq p h k₀ hh hk order _ _

end
end Navier.FreeSurfaceResponseCurl.Continuation
