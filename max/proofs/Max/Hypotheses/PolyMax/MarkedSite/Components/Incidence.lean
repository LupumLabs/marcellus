import Max.Hypotheses.PolyMax.MarkedSite.Components.Profile
import Max.Hypotheses.PolyMax.MarkedSite.Resonance.Locus

/-! # The companions after inversion

Invert at the one marked site. The companions are exactly those
transformed sites equidistant from every point of the inverted curve.
They lie on a single line. Two companions therefore determine the
entire group, or one if the line contains the marked point.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components

open Electrostatics Electrostatics.Kelvin EuclideanGeometry Set

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : Option ι → Space} {q : Option ι → ℝ}
  {S T : Set Space} {A B : Finset ι}

def inverted (p : Option ι → Space) (S : Set Space) :=
  inversion (p none) 1 '' S

theorem group_sites (p : Option ι → Space) (A : Finset ι) :
    range (sites (keep A p)) = sites p '' (A : Set ι) := by
  rw [image_eq_range]
  rfl

namespace ProfileGroup

variable (g : ProfileGroup p q S A) (hp : Function.Injective p)

include g in
theorem many : (inverted p S).Infinite :=
  Set.Infinite.image (inversion_injective (p none) (one_ne_zero : (1:ℝ) ≠ 0)).injOn g.infinite

theorem distance (x : Space) (away : x ≠ p none) (i : ι) (hp : Function.Injective p) :
    dist (inversion (p none) 1 x) (sites p i) ^ 2 =
      dist x (p (some i))^2 / (dist x (p none)^2 * dist (p (some i)) (p none)^2) := by
  rw [sites,dist_inversion_inversion away (hp.ne (Option.some_ne_none i))]
  simp only [one_pow,mul_pow,one_div,inv_pow]
  ring

include g hp in
theorem constant (i : ι) : i ∈ A ↔ ∃ d : ℝ, ∀ y ∈ inverted p S, dist y (sites p i)^2 = d := by
  rw [g.companions]
  have ne := dist_ne_zero.mpr (hp.ne (Option.some_ne_none i))
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t / dist (p (some i)) (p none)^2,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [distance _ (g.away x hx none) i hp,ht x hx]
    field_simp [dist_ne_zero.mpr (g.away x hx none)]
  rintro ⟨d,hd⟩
  refine ⟨d * dist (p (some i)) (p none)^2,fun x hx => ?_⟩
  have eq := hd _ (mem_image_of_mem _ hx)
  rw [distance _ (g.away x hx none) i hp] at eq
  field_simp [dist_ne_zero.mpr (g.away x hx none)] at eq
  linear_combination eq

include g hp in
theorem collinear : Collinear ℝ (sites p '' (A : Set ι)) := by
  classical
  by_contra nl
  apply g.many
  apply Resonance.finite_of_distances (S := univ) (p := sites (keep A p))
    (by simpa only [image_univ,group_sites] using nl)
  intro i _
  obtain ⟨d,hd⟩ := (g.constant hp i).mp i.property
  refine (finite_singleton d).subset ?_
  rintro _ ⟨y,hy,rfl⟩
  exact hd y hy

include g hp in
theorem closed (i : ι) (h : sites p i ∈ affineSpan ℝ (sites p '' (A : Set ι))) : i ∈ A := by
  obtain ⟨x,hx⟩ := g.many.nonempty
  refine (g.constant hp i).mpr ⟨dist x (sites p i)^2,fun y hy => ?_⟩
  have le : affineSpan ℝ (sites p '' (A : Set ι)) ≤ AffineSubspace.perpBisector y x := by
    rw [affineSpan_le]
    rintro _ ⟨l,hl,rfl⟩
    apply AffineSubspace.mem_perpBisector_iff_dist_eq.mpr
    rw [dist_comm _ y,dist_comm _ x]
    obtain ⟨_,d⟩ := (g.constant hp l).mp hl
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((d _ hy).trans (d _ hx).symm)
  have eq := AffineSubspace.mem_perpBisector_iff_dist_eq.mp (le h)
  rw [dist_comm y,dist_comm x,eq]

include g hp in
private theorem same_span (h : ProfileGroup p q T B)
    (eq : affineSpan ℝ (sites p '' (A : Set ι)) = affineSpan ℝ (sites p '' (B : Set ι))) :
    A = B := by
  ext i
  constructor
  · intro hi
    exact h.closed hp i (eq ▸ subset_affineSpan ℝ _ (mem_image_of_mem (sites p) hi))
  intro hi
  exact g.closed hp i (eq.symm ▸ subset_affineSpan ℝ _ (mem_image_of_mem (sites p) hi))

include g hp in
theorem determined (h : ProfileGroup p q T B) {i j : ι} (ij : i ≠ j)
    (ia : i ∈ A) (ja : j ∈ A) (ib : i ∈ B) (jb : j ∈ B) : A = B := by
  have ne := (sites_injective hp).ne ij
  exact g.same_span hp h (((g.collinear hp).affineSpan_eq_of_ne
    (mem_image_of_mem _ ia) (mem_image_of_mem _ ja) ne).symm.trans
      ((h.collinear hp).affineSpan_eq_of_ne (mem_image_of_mem _ ib) (mem_image_of_mem _ jb) ne))

include g hp in
private theorem through (line : Collinear ℝ (range (keep A p))) {i : ι} (hi : i ∈ A) :
    affineSpan ℝ (sites p '' (A : Set ι)) = affineSpan ℝ ({p none,sites p i} : Set Space) := by
  let D := insert (p none) (sites p '' (A : Set ι))
  have sub : affineSpan ℝ D ≤ affineSpan ℝ (range (keep A p)) := by
    rw [affineSpan_le]
    have base : p none ∈ affineSpan ℝ (range (keep A p)) :=
      subset_affineSpan ℝ _ (mem_range_self (f := keep A p) none)
    rintro _ (rfl|⟨j,hj,rfl⟩)
    · exact base
    exact mapsTo_inversion_affineSubspace_of_mem base
      (subset_affineSpan ℝ _ (mem_range_self (f := keep A p) (some ⟨j,hj⟩)))
  have le := AffineSubspace.direction_le sub
  rw [direction_affineSpan,direction_affineSpan] at le
  have flat : Collinear ℝ D := collinear_iff_finrank_le_one.mpr
    ((Submodule.finrank_mono le).trans line.finrank_le_one)
  have ne : p none ≠ sites p i := by
    rw [sites,ne_comm]
    exact fun h => hp.ne (Option.some_ne_none i) ((inversion_eq_center one_ne_zero).mp h)
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp g.size
  have cut := (sites_injective hp).ne ab
  have s : sites p '' (A : Set ι) ⊆ D := subset_insert _ _
  have glue := ((g.collinear hp).affineSpan_eq_of_ne (mem_image_of_mem _ ha)
    (mem_image_of_mem _ hb) cut).symm.trans
      (flat.affineSpan_eq_of_ne (s (mem_image_of_mem _ ha)) (s (mem_image_of_mem _ hb)) cut)
  exact glue.trans (flat.affineSpan_eq_of_ne (mem_insert _ _) (s (mem_image_of_mem _ hi)) ne).symm

include g hp in
theorem straight_determined (h : ProfileGroup p q T B)
    (a : Collinear ℝ (range (keep A p))) (b : Collinear ℝ (range (keep B p)))
    {i : ι} (ia : i ∈ A) (ib : i ∈ B) : A = B :=
  g.same_span hp h ((g.through hp a ia).trans (h.through hp b ib).symm)

end ProfileGroup
end
end Max.Hypotheses.PolyMax.MarkedSite.Components
