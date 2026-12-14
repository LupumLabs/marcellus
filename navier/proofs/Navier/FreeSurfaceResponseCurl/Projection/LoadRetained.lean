import Navier.FreeSurfaceResponseCurl.Projection.Load

/-! The retained-force convolution and the weak form use the same signed triad. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

open Navier.FreeSurfaceResponse Navier.Semantics Stretching
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- In output-mode order, the two input modes used by the native convolution. -/
def otherModes : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![0, 2], ![0, 1]]

/-- The rational retained coefficients before the negative convective sign.
Modes 0 and 1 use the difference frequency, mode 2 the sum frequency. -/
def retainedProduct {R : Type*} [CommRing R] (m : Fin 3) (a b : Fin 2 → R) : Fin 2 → R :=
  if m = 2 then ![a 0 * b 0 - a 1 * b 1, a 1 * b 0 + a 0 * b 1]
  else ![a 0 * b 0 + a 1 * b 1, a 0 * b 1 - a 1 * b 0]

theorem triadFold_retainedProduct {R : Type*} [CommRing R] (a b c : Fin 3 → Fin 2 → R) :
    triadFold a b c = ∑ m, ∑ ph,
      (retainedProduct m (a (otherModes m 0)) (b (otherModes m 1)) ph +
        retainedProduct m (b (otherModes m 0)) (a (otherModes m 1)) ph) * c m ph := by
  simp [triadFold, triadPhaseProduct, Fin.sum_univ_three, Fin.sum_univ_two, otherModes, retainedProduct]
  ring

/-- This is the two ordered products per retained force coefficient used by
`negative_convection`, with the phase normalizer kept outside the rationals. -/
def retainedForce (velocity : Modal) (gradient : ModalGradient) : Modal := fun m i ph =>
  -∑ j,
    (retainedProduct m (velocity (otherModes m 0) j) (gradient (otherModes m 1) i j) ph +
      retainedProduct m (gradient (otherModes m 0) i j) (velocity (otherModes m 1) j) ph)

private theorem exchange_directions {R : Type*} [CommRing R]
    (f : Fin 3 → Fin 2 → Fin 3 → R) (test : Fin 3 → Fin 2 → R) :
    (∑ m, ∑ ph, (-∑ j, f m ph j) * test m ph) =
      -∑ j, ∑ m, ∑ ph, f m ph j * test m ph := by
  calc
    _ = -∑ m, ∑ ph, ∑ j, f m ph j * test m ph := by
      simp only [Finset.sum_mul, neg_mul, ← Finset.sum_neg_distrib]
    _ = -∑ m, ∑ j, ∑ ph, f m ph j * test m ph := by
      congr 1
      exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = _ := congrArg Neg.neg Finset.sum_comm

theorem retainedForce_moment_eq_load (velocity : Modal) (gradient : ModalGradient) (test : Modal) :
    modalPairMoment (retainedForce velocity gradient) test = loadMoment velocity gradient test := by
  unfold modalPairMoment loadMoment
  apply congrArg moment
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [retainedForce, triadFold_retainedProduct]
  exact exchange_directions (fun m ph j =>
    retainedProduct m (velocity (otherModes m 0) j) (gradient (otherModes m 1) i j) ph +
      retainedProduct m (gradient (otherModes m 0) i j) (velocity (otherModes m 1) j) ph)
    (fun m ph => test m i ph)

theorem basisLoad_retainedForce (h k₀ : ℚ) (w b : RatModes) (s : FreeSurfaceResponseDetail.Sector)
    (m : Fin 3) (ph : Fin 2) (i : Fin 8) :
    basisLoad h k₀ w b s m ph i = modalPairMoment
      (retainedForce (velocityPolynomials h k₀ w b) (gradientPolynomials h k₀ w b))
      (velocityPolynomials h k₀ (basisProfile s .poloidal m ph i) (basisProfile s .transverse m ph i)) :=
  (retainedForce_moment_eq_load _ _ _).symm

end
end Navier.FreeSurfaceResponseCurl.Projection
