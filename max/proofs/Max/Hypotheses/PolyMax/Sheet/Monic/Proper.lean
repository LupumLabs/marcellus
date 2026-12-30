import Max.Hypotheses.PolyMax.Sheet.Monic.Boundary
import Max.Hypotheses.PolyMax.Sheet.Proper.Perturb

/-! # Compact containment for the monic reference pencil -/

namespace Max.Hypotheses.PolyMax.Sheet.Monic

set_option autoImplicit false

variable {n : ℕ}

/-- For any positive softening, every pair of perturbations within
the specified row degrees keeps real roots in a common compact set
for all sufficiently small parameter values. -/
theorem bounded (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (E : Finset (Fin n)) {t : ℝ} (ht : 0 < t) :
    Bidegree.Signature.NoEscape (degrees j E) (system p q j E t) :=
  Proper.perturb (degrees j E) (system p q j E t) (homogeneous p q j E t)
    (continuous_homogeneous p q j E t) (homogeneous_chart p q j E t) (boundary ht)

end Max.Hypotheses.PolyMax.Sheet.Monic
