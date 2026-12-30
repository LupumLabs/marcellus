import Max.Hypotheses.PolyMax.Packing.Coulomb.Reduction
import Max.Hypotheses.PolyMax.Packing.Incidence
import Max.Hypotheses.PolyMax.Packing.Shells

/-! # From a scalar line count to packing

The local argument carries one factor of the site count, from the shell
width. The global passage to the intrinsic length costs one more factor.
-/

namespace Max.Hypotheses.PolyMax.Packing

open Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {v : Space}

/-- No sign condition on the charges is needed locally. -/
theorem local_of_component_lines (lines : Incidence.Lines p (fun y => ⟪field p q y, v⟫) L) :
    LocalBound p q (203843174400 * n * L) :=
  Incidence.localBound lines (fun _ off =>
    (analyticAt_field off q).continuousAt.inner continuousAt_const) (Incidence.many lines)

theorem Selection.of_component_lines {Z : Finset Space} {r : Space → ℝ}
    (sel : Selection p q Z r) (pos : ∀ i, 0 < q i)
    (lines : Incidence.Lines p (fun y => ⟪field p q y, v⟫) L) :
    ∑ x ∈ Z, r x ^ 2 / lengthSq p q x ≤
      800 * (203843174400 * n * L) * ((n : ℝ) - 1) := by
  refine (sel.weighted_le pos (local_of_component_lines lines)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact sub_le_sub (by exact_mod_cast sites_card p) (le_refl _)

end
end Max.Hypotheses.PolyMax.Packing
