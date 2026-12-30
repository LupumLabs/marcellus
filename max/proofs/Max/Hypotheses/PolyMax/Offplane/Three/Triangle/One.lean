import Max.Hypotheses.PolyMax.Offplane.Three.Bound
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Cross
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Cusp
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Sheet

/-!
# Three charges of one sign: at most four equilibria

* `Triangle.sheet`: for three sites of space not on one line the region is one sheet
  (`Triangle.Sheet`). The three hypotheses of `Triangle.sheet_of_rim` are `Triangle.turns`,
  `Triangle.cusps` and `Triangle.sharp`.
* `Offplane.three_positive`: three positive charges at distinct sites of space, with every
  equilibrium nondegenerate, have at most four equilibria.
* `Offplane.three_same`: three charges at distinct sites of space, all positive or all
  negative, with every equilibrium nondegenerate, have at most four equilibria.

Proofs. `three_positive`: for sites not on one line this is `Offplane.three_sheet` with
`Triangle.sheet`. For distinct sites on one line every nondegenerate equilibrium is isolated,
and nonzero charges at three distinct sites on one line have at most two isolated equilibria
(`Cauchy.collinear_isolated_encard`). `three_same`: the opposite charges have the same
equilibria and the opposite potential.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

set_option autoImplicit false

variable {s : Fin 3 → Space}

/-- For three sites of space not on one line the region is one sheet. -/
theorem sheet (line : ¬Collinear ℝ (Set.range s)) : Sheet s :=
  sheet_of_rim line (fun _ hn => turns line hn) (cusps line)
    fun _ h n b c _ par => sharp line h n b c par

end Max.Hypotheses.PolyMax.Offplane.Triangle

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Electrostatics.Kelvin Challenge Lone Index

set_option autoImplicit false
noncomputable section

variable {p : Fin 3 → Space} {q : Fin 3 → ℝ}

/-- Three positive charges at distinct sites, with every equilibrium nondegenerate, have at
most four equilibria. -/
theorem three_positive (inj : Function.Injective p) (pos : ∀ i, 0 < q i)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) :
    (equilibria q p).encard ≤ 4 := by
  by_cases line : Collinear ℝ (Set.range p)
  · have sub : equilibria q p ⊆ isolatedLocus p q := by
      intro x hx
      have eq := mem_iff.mp hx
      have nd : Nondegenerate p q x := ⟨eq,(hessian_iff eq.1).mp (reg x hx)⟩
      refine ⟨eq,?_⟩
      filter_upwards [nd.isolated] with y hy e
      exact hy e.2
    refine (Set.encard_le_encard sub).trans
      ((Cauchy.collinear_isolated_encard (by norm_num) inj (fun i => (pos i).ne') line).trans ?_)
    norm_num
  · exact three_sheet line pos reg (Triangle.sheet line)

/-- Three charges at distinct sites, all positive or all negative, with every equilibrium
nondegenerate, have at most four equilibria. -/
theorem three_same (inj : Function.Injective p) (same : (∀ i, 0 < q i) ∨ ∀ i, q i < 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) :
    (equilibria q p).encard ≤ 4 := by
  rcases same with pos | neg
  · exact three_positive inj pos reg
  · have reg' : ∀ x ∈ equilibria (-q) p, HasNondegenerateHessianAt (potential (-q) p) x := by
      intro x hx w hw
      rw [equilibria_neg] at hx
      obtain ⟨w',h⟩ := reg x hx w hw
      refine ⟨w',?_⟩
      rw [Lone.potential_neg,iteratedFDeriv_neg_apply,ContinuousMultilinearMap.neg_apply,
        neg_ne_zero]
      exact h
    rw [← equilibria_neg]
    exact three_positive inj (fun i => neg_pos.mpr (neg i)) reg'

end

end Max.Hypotheses.PolyMax.Offplane
