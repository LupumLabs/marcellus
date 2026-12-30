import Max.Hypotheses.PolyMax.Lone.Dual.Fin
import Max.Hypotheses.PolyMax.Lone.Count

/-! # One light equilibrium per level through inversion at site 0

If the new sites `Dual.image a` are not coplanar and every new charge
`Dual.charge a q C` but one is positive, `Lone.light_subsingleton` bounds the
equilibria of the new charges at the level −q 0 whose weights have negative
sum. By `Dual.level_encard_light` at most one equilibrium of `q` at `a` at the
level C has weights of negative sum (`Dual.level_subsingleton`).
-/

namespace Max.Hypotheses.PolyMax.Lone.Dual

open Electrostatics EuclideanGeometry Challenge

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a : Fin (n + 1) → Space} {q : Fin (n + 1) → ℝ} {C : ℝ} {k : Fin (n + 1)}

/-- If the new sites are not coplanar and every new charge but that of site k is positive,
at most one equilibrium at the level C has weights of negative sum. -/
theorem level_subsingleton (ha : Function.Injective a)
    (space : ¬Coplanar ℝ (Set.range (image a))) (pos : ∀ j, j ≠ k → 0 < charge a q C j) :
    {x ∈ equilibria q a |
      Challenge.potential q a x = C ∧ ∑ i, weight a q x i < 0}.Subsingleton := by
  rw [← Set.encard_le_one_iff_subsingleton,← level_encard_light ha,
    Set.encard_le_one_iff_subsingleton]
  exact (light_subsingleton space pos).anti fun _ hy => ⟨hy.1,hy.2.2.le⟩

end
end Max.Hypotheses.PolyMax.Lone.Dual
