import Max.Hypotheses.PolyMax.Squarefree.Cone
import Max.Hypotheses.PolyMax.Splitting.Coulomb

/-! # Squarefree leading potentials at Coulomb equilibria

For any nonempty finite sample, even of nonisolated or singular equilibria,
one real plane works simultaneously. In complex coordinates the two planar
derivatives of each principal potential have only the trivial common zero.
On the real side the corresponding field components admit a power lower
bound in a conical neighborhood of the plane at each sample point.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics

set_option autoImplicit false

/-- A common transverse slice direction for a finite family of Coulomb
equilibria. Neither the cone aperture nor the neighborhood is required to
be uniform over configurations. -/
theorem coulomb_transverse {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → Space}
    (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0) (hx : ∀ i, Equilibrium p q (x i)) :
    ∃ v w : Space, LinearIndependent ℝ ![v, w] ∧
      ∀ i, ∃ H k P, k < n ∧ Principal (field p q) (x i) H k ∧ PrincipalPotential H k P ∧
        HarmonicForm.Transverse P v w ∧ ∃ c > 0, SliceBound (field p q) (x i) v w k c := by
  choose H k bound principal using fun i => exists_coulomb_principal hp hq (hx i)
  choose P potential using fun i => (principal i).exists_potential
  obtain ⟨v, w, ind, plane⟩ := PrincipalPotential.common_plane principal potential
  exact ⟨v, w, ind, fun i => ⟨H i, k i, P i, bound i, principal i, potential i, plane i,
    (potential i).slice_bound (principal i) (plane i)⟩⟩

end Max.Hypotheses.PolyMax
