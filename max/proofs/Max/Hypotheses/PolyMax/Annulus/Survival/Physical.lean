import Max.Hypotheses.PolyMax.Annulus.Survival.Weight
import Max.Hypotheses.PolyMax.Annulus.Physical

/-! # Positive physical distances survive the sign test -/

namespace Max.Hypotheses.PolyMax.Annulus.Survival.Blocks

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Lift Electrostatics

variable {n m k B : ℕ} {X : ℝ} {o : Fin n} {p : Fin n → Space} {g : Blocks n m k}
  {q : Fin n → ℝ} {x : Space}

private theorem pool_witness (g : Blocks n m k) (hk : 2 ≤ k)
    (pair : ∀ i j, i ≠ j → dist x (p o)^2 ≤ X^B * max (dist x (p i)^2) (dist x (p j)^2)) :
    ∃ i ∈ g.pool, dist x (p o)^2 ≤ X^B * dist x (p i)^2 := by
  let a : Fin m := ⟨0,g.count⟩
  let i := g.index (a,⟨0,g.width⟩)
  let j := g.index (a,⟨1,hk⟩)
  have ne : i ≠ j := by
    intro h
    have he := congrArg (fun u => u.2.val) (g.index.injective h)
    exact Nat.zero_ne_one he
  have le := pair i j ne
  rcases le_total (dist x (p i)^2) (dist x (p j)^2) with eq|eq
  · rw [max_eq_right eq] at le
    exact ⟨j,g.mem _,le⟩
  rw [max_eq_left eq] at le
  exact ⟨i,g.mem _,le⟩

/-- Two labels suffice to find a pool member away from the root.
All groups pass on the physical sheet. -/
theorem Adapted.one_le (ok : g.Adapted p B X o) (hx : 2 ≤ X) (hk : 2 ≤ k)
    (pair : ∀ i j, i ≠ j → dist x (p o)^2 ≤ X^B * max (dist x (p i)^2) (dist x (p j)^2))
    (root : Equilibrium p q x) :
    1 ≤ g.test B X o (physical p x) := by
  have hz := system_physical root
  refine (ok _ _ hz).physical ?_ ?_
  · obtain ⟨i,hi,le⟩ := pool_witness g hk pair
    refine le_trans ?_ (Finset.le_sup' _ hi)
    have h := (level_le_iff hx (nonzero hz) o i B).mpr (by
      simpa only [radii_physical root,Complex.norm_real,Real.norm_eq_abs,abs_norm,
        dist_eq_norm] using le)
    unfold relative
    linarith
  intro i j
  have pos (l : Fin n) : 0 < ‖x - p l‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (root.1 _))
  rw [radii_physical root]
  simp only [← Complex.ofReal_div,Complex.ofReal_re]
  exact div_pos (pos _) (pos _)

end
end Max.Hypotheses.PolyMax.Annulus.Survival.Blocks
