import Max.Hypotheses.PolyMax.Challenge.Quartic.Real
import Max.Hypotheses.PolyMax.Challenge.Lattice

/-! # The integer reciprocal-distance quartic

R3.H2.R1 on open-math-agents, formulated by lukmon15, asks for a bound
on the positive regular roots of this system. The projection preserves
the entire regular count for each input. The existing integer reduction
then transfers any proposed budget without changing the number of sites.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Quartic

set_option autoImplicit false

/-- R3.H2.R1.H2 with an arbitrary site-count budget. Only the parameters
are integral. The roots and the kernel test are over the reals. -/
def LatticeBound (B : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
    Function.Injective b → (∀ j, p j ≠ 0) →
    (roots (fun j => (p j : ℝ)) (latticeSite ∘ b)).encard ≤ B n

def H2 : Prop := ∃ C d : ℕ, LatticeBound (fun n => C * n ^ d)

theorem lattice_iff (B : ℕ → ℕ) : Challenge.LatticeBound B ↔ LatticeBound B := by
  simp only [Challenge.LatticeBound, LatticeBound, encard_eq]

theorem bound_iff (B : ℕ → ℕ) : Bound B ↔ LatticeBound B :=
  (bound_iff_lattice B).trans (lattice_iff B)

theorem polynomial_iff : PolynomialBound ↔ H2 :=
  exists_congr fun _ => exists_congr fun _ => bound_iff _

end Max.Hypotheses.PolyMax.Challenge.Quartic
