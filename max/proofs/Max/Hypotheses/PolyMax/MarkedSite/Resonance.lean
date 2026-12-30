import Max.Hypotheses.PolyMax.MarkedSite.Resonance.Locus

/-! # Charge resonance and finiteness for unrestricted collinearities

At zero potential, `zero_resonance` gives a necessary charge relation
on a maximal line or circle through any prescribed site. A section of
four sites requires a real cube-root cancellation. At nonzero level
`Resonance.graph_cover` gives the analogous fractional exact cover
after adjoining infinity. A line of three sites then fixes the square
of the level by `Resonance.Triple.cubic` and `Resonance.Triple.unique`.

Across all levels, `finite_distance` shows that the distance to a site
on no compatible circle takes finitely many values. Two such sites
confine the infinite part to finitely many whole circles by
`Resonance.cover_circles`. Three noncollinear such sites force finiteness.
In particular, for a noncollinear array with no four concyclic sites,
all equilibria are finite in number. Arbitrarily many sites may lie
on a line and all nonzero signed charges are allowed.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Electrostatics EuclideanGeometry Set Resonance

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ}

/-- Only the indicated sites must avoid compatible circles. -/
theorem finite_of_outside (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {S : Set ι} (rank : ¬Collinear ℝ (p '' S))
    (out : ∀ i ∈ S, Outside p q i) : {x | Equilibrium p q x}.Finite :=
  finite_of_distances rank fun i hi => finite_distance hp hq (out i hi)

/-- A purely geometric marked-site test, with no assumptions on lines
away from the specified noncollinear subset. -/
theorem finite_of_marked (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {S : Set ι} (rank : ¬Collinear ℝ (p '' S))
    (miss : ∀ i ∈ S, ∀ A : Finset ι, i ∈ A → A.card = 4 → ¬Concyclic (p '' (A : Set ι))) :
    {x | Equilibrium p q x}.Finite :=
  finite_of_outside hp hq rank fun i hi => Outside.of_no_circle (miss i hi)

/-- No circle contains four sites. The sole restriction on lines is
that the entire configuration does not lie on one. -/
theorem finite_no_circle (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (rank : ¬Collinear ℝ (range p))
    (miss : ∀ A : Finset ι, A.card = 4 → ¬Concyclic (p '' (A : Set ι))) :
    {x | Equilibrium p q x}.Finite :=
  finite_of_marked hp hq (S := univ) (by simpa using rank) fun _ _ A _ => miss A

/-- A real charge test still suffices when some circles contain exactly
four sites. No assumption is made on the number of collinear sites. -/
theorem finite_no_resonance (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {S : Set ι} (rank : ¬Collinear ℝ (p '' S))
    (test : ∀ i ∈ S, ∀ A : Finset ι, i ∈ A → 4 ≤ A.card → Concyclic (p '' (A : Set ι)) →
      A.card = 4 ∧ ¬Quartet p q A) : {x | Equilibrium p q x}.Finite := by
  apply finite_of_outside hp hq rank
  intro i hi A hit circle
  obtain ⟨four,miss⟩ := test i hi A hit circle.four circle.circle
  exact miss (circle.quartet four)

/-- With no four collinear, an infinite nonzero level satisfies the
real cubic identity on at least one three-site line. -/
theorem nonzero_resonance (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (line : ∀ A : Finset ι, A.card = 4 → ¬Collinear ℝ (p '' (A : Set ι)))
    {L : ℝ} (ne : L ≠ 0)
    (inf : {x | Equilibrium p q x ∧ Kelvin.potential p q x = L}.Infinite) :
    ∃ A : Finset ι, A.card = 3 ∧ Collinear ℝ (p '' (A : Set ι)) ∧ Triple p q L A := by
  obtain ⟨A,low,shape,crit,_⟩ := line_and_circles hp hq ne inf
  have card : A.card = 3 := by
    by_contra bad
    obtain ⟨B,sub,size⟩ := Finset.le_card_iff_exists_subset_card.mp (show 4 ≤ A.card by omega)
    exact line _ size (shape.subset (image_mono sub))
  exact ⟨A,card,shape,crit card⟩

end
end Max.Hypotheses.PolyMax.MarkedSite
