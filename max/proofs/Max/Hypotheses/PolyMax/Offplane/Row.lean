import Max.Hypotheses.PolyMax.Cauchy
import Max.Hypotheses.PolyMax.Offplane.Three

/-! # Positive charges at sites on one line

Positive charges at n ≥ 1 distinct sites on one line have at most n − 1 equilibria
(`Offplane.like_row`). No hypothesis on the equilibria is needed.

Write the sites as o + a i • u with u ≠ 0. At an equilibrium the sum W of the weights is
positive, and W times the point is the sum of the weighted sites (`Offplane.centre`). So
every equilibrium is on the line. The equilibria on the line are finite in number
(`Axial.card_on_line`), so each equilibrium is isolated, and the count of isolated
equilibria at sites on one line (`Cauchy.collinear_isolated_encard`) applies.
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Finset Challenge Axial Filter Topology

set_option autoImplicit false
noncomputable section

/-- An equilibrium of positive charges, at least one in number, at the sites o + a i • u is
o + t • u for some t. -/
private theorem like_axis {n : ℕ} {p : Fin n → Space} {q a : Fin n → ℝ} {o u x : Space}
    (hn : 0 < n) (pos : ∀ i, 0 < q i) (site : ∀ i, p i = point o u (a i))
    (hx : x ∈ equilibria q p) : ∃ t, x = point o u t := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have W : ∑ j, weight p q x j ≠ 0 := fun h => not_exceptional_of_pos pos x ⟨mem_iff.mp hx, h⟩
  have h := centre hx
  simp only [site, point, smul_add, sum_add_distrib, smul_smul, ← sum_smul] at h
  refine ⟨(∑ j, weight p q x j * a j) / ∑ j, weight p q x j, smul_right_injective Space W ?_⟩
  simp only [point, smul_add, smul_smul, mul_div_cancel₀ _ W, h]

/-- Positive charges at n ≥ 1 distinct sites on one line have at most n − 1 equilibria. -/
theorem like_row {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} (hn : 0 < n)
    (inj : Function.Injective p) (pos : ∀ i, 0 < q i) (line : Collinear ℝ (Set.range p)) :
    (equilibria q p).encard ≤ ((n - 1 : ℕ) : ℕ∞) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have nz (i : Fin n) : q i ≠ 0 := (pos i).ne'
  obtain ⟨o, u, hu, a, site⟩ := parametrize line
  have T : {t | Equilibrium p q (point o u t)}.Finite :=
    finite_of_card_bound fun s hs => card_on_line site hu inj nz s fun _ ht => hs ht
  have fin : (equilibria q p).Finite := (T.image (point o u)).subset fun x hx => by
    obtain ⟨t, rfl⟩ := like_axis hn pos site hx
    exact ⟨t, mem_iff.mp hx, rfl⟩
  have sub : equilibria q p ⊆ isolatedLocus p q := fun x hx => by
    have near : (equilibria q p \ {x})ᶜ ∈ 𝓝 x :=
      fin.sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    refine ⟨mem_iff.mp hx, ?_⟩
    filter_upwards [near] with y hy e
    by_contra ne
    exact hy ⟨mem_iff.mpr e, ne⟩
  exact (Set.encard_le_encard sub).trans (Cauchy.collinear_isolated_encard hn inj nz line)

end

end Max.Hypotheses.PolyMax.Offplane
