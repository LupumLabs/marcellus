import Max.Hypotheses.PolyMax.Discrete.Rounding
import Max.Hypotheses.PolyMax.Reduction

/-! # Exact transfer to integer inputs

No bound on the size of a witnessing integer or the required mesh
resolution follows from this qualitative reduction.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Filter

set_option autoImplicit false

theorem regular_iff_integer (B : ℕ → ℕ) : RegularBound B ↔ IntegerBound B := by
  constructor
  · intro count I J _ _ _ p q z hp hq hz reg
    exact count (latticeSite ∘ p) (fun i => (q i : ℝ)) z (latticeSite_injective.comp hp)
      (fun i => Int.cast_ne_zero.mpr (hq i)) hz reg
  intro count I J _ _ _ p q z hp hq hz reg
  obtain ⟨m,inj,sign,y,hy,roots⟩ := (eventually_rounded hp hq hz reg).exists
  apply count (roundedSite m ∘ p) (roundedCharge m ∘ q) y inj _ hy roots
  intro i e
  exact (sign i).ne' (by rw [show roundedCharge m (q i) = 0 from e, Int.cast_zero, zero_mul])

/-- The same proposed bound can be tested on integer configurations,
using only regular roots, without changing the site count. -/
theorem isolated_iff_integer (B : ℕ → ℕ) : IsolatedBound B ↔ IntegerBound B :=
  (isolated_iff_regular B).trans (regular_iff_integer B)

theorem polynomial_iff_integer :
    PolynomialMaxwell ↔ ∃ C d : ℕ, IntegerBound (fun n => C * n ^ d) :=
  exists_congr fun _ => exists_congr fun _ => isolated_iff_integer _

end Max.Hypotheses.PolyMax
