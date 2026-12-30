import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Rim
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Cross
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Cusp
import Max.Hypotheses.PolyMax.Offplane.Three.Mixed

/-! # Three nonzero charges of any signs: at most four equilibria when every one is nondegenerate

* `Triangle.wide`: for three sites of space not on one line, the map taking a parameter to
  its charges 0 and 1 divided by its charge 2 (`Triangle.beyond`) is injective on the lobe of
  the copy of the sites (`Triangle.Wide`).
* `Offplane.three_nondegenerate`: three nonzero charges at distinct sites of space, with every
  equilibrium nondegenerate, have at most four equilibria.

Proofs. `Triangle.wide`: for an empty lobe there is nothing to prove. Otherwise the lobe, the
map, the margin, the loop and the kernel satisfy `Rim` (`Lobe.rim`), and the three hypotheses
of `Rim.injOn` are `Lobe.turns`, `Lobe.cusps` and `Lobe.sharp`. `three_nondegenerate` is
`Offplane.three_maxwell_wide` with `Triangle.wide`.
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Challenge

set_option autoImplicit false

variable {p : Fin 3 → Space} {q : Fin 3 → ℝ}

/-- For three sites of space not on one line, the map taking a parameter to its charges 0 and 1
divided by its charge 2 is injective on the lobe of the copy of the sites. -/
theorem Triangle.wide {s : Fin 3 → Space} (line : ¬Collinear ℝ (Set.range s)) :
    Triangle.Wide s := by
  rcases (Disc.lobe (Disc.copy s)).eq_empty_or_nonempty with e | ne
  · intro x hx
    rw [e] at hx
    exact hx.elim
  · exact (Lobe.rim line ne).injOn (fun _ hn => Lobe.turns line ne hn) (Lobe.cusps line ne)
      fun _ h n b c _ par => Lobe.sharp line ne h n b c par

/-- Three nonzero charges at distinct sites of space, with every equilibrium nondegenerate, have
at most four equilibria. -/
theorem three_nondegenerate (inj : Function.Injective p) (nz : ∀ i, q i ≠ 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) :
    (equilibria q p).encard ≤ 4 :=
  three_maxwell_wide (fun _ line => Triangle.wide line) inj nz reg

end Max.Hypotheses.PolyMax.Offplane
