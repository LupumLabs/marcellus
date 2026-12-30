import Max.Hypotheses.PolyMax.Annulus.Degree.Rows
import Max.Hypotheses.PolyMax.Annulus.Family
import Max.Hypotheses.PolyMax.Bidegree.Complex

/-! # Counting the full complex signed-distance lift -/

namespace Max.Hypotheses.PolyMax.Annulus.Lift

open ComplexRoots

set_option autoImplicit false

variable {n : ℕ} {p : Fin n → Space} {a : Fin n → ℂ} {J : Type} [Fintype J] {z : J → Point n}

/-- Every finite family of distinct simple lifts fits the exact two-block
budget. The strengths may be complex and the sites may coincide. -/
theorem count_exact (inj : Function.Injective z) (roots : ∀ j, Simple (system p a) (z j)) :
    Fintype.card J ≤ 2^n * (1 + 9*n + 27*n.choose 2 + 27*n.choose 3) := by
  rw [← budget_eq]
  simpa only [Fintype.card_fin] using
    Bidegree.complex_bound degrees (polynomial p a) (real_degree p a) (imag_degree p a) inj roots

/-- Coarser uniform bound exhibiting the single exponential and the cubic prefactor. -/
theorem count (hn : 0 < n) (inj : Function.Injective z)
    (roots : ∀ j, Simple (system p a) (z j)) :
    Fintype.card J ≤ 2^n * (64 * n^3) :=
  (count_exact inj roots).trans (budget_le hn)

end Max.Hypotheses.PolyMax.Annulus.Lift
