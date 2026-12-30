import Max.Hypotheses.PolyMax.Lone.Dual

/-! # Inversion at a site is an involution on levels

Sites are distinct, indexed by `Option ι`, with the centre at index
`none`. Inverting the inverted sites gives the sites back
(`Dual.sites_sites`), and the inverted charges of the inverted charges,
with the original charge of the centre put back at the centre, are the
original charges (`Dual.charges_charges`).

So `Dual.dual` has a converse (`Dual.dual_back`): if y is an equilibrium
of the inverted charges with the charge −C at the centre, and the
potential at y is minus the original charge of the centre, then the
image of y is an equilibrium of the original charges with potential C.
The inversion maps the equilibria of the original charges at the level
C onto the equilibria of the inverted charges at the level minus the
original charge of the centre (`Dual.dual_image`), and the same holds
for the equilibria whose weights have negative sum
(`Dual.dual_image_light`). The two sets have the same number of points
(`Dual.dual_encard`, `Dual.dual_encard_light`).
-/

namespace Max.Hypotheses.PolyMax.Lone.Dual

open Electrostatics Electrostatics.Kelvin EuclideanGeometry

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {p : Option ι → V} {q : Option ι → ℝ} {C : ℝ}

/-- Inverting the inverted sites gives the sites back. -/
theorem sites_sites (p : Option ι → V) : correctedSites (correctedSites p) = p := by
  funext i
  change inversion (inversion (p none) 1 (p none)) 1 (inversion (p none) 1 (p i)) = p i
  rw [inversion_self,inversion_inversion _ one_ne_zero]

/-- The inverted charges of the inverted charges, with the original charge of the centre at
the centre, are the original charges. -/
theorem charges_charges (hp : Function.Injective p) (q : Option ι → ℝ) (C : ℝ) :
    correctedCharges (correctedSites p) (correctedCharges p q C) (-q none) = q := by
  funext i
  cases i with
  | none => exact neg_neg _
  | some i =>
    change q (some i) / dist (p (some i)) (p none) /
      dist (inversion (p none) 1 (p (some i))) (inversion (p none) 1 (p none)) = q (some i)
    rw [inversion_self,dist_inversion_center,one_pow,one_div,div_inv_eq_mul,
      div_mul_cancel₀ _ (dist_ne_zero.mpr (hp.ne (Option.some_ne_none i)))]

variable [Fintype ι]

/-- Let y be an equilibrium of the inverted charges with the charge −C at the centre, at
distance r from the centre, with potential minus the original charge of the centre. Then the
image of y is an equilibrium of the original charges, the potential there is C, and the
weights there have sum r⁵ times the sum of the weights at y. -/
theorem dual_back (hp : Function.Injective p) {y : V}
    (hy : Equilibrium (correctedSites p) (correctedCharges p q C) y)
    (hU : potential (correctedSites p) (correctedCharges p q C) y = -q none) :
    Equilibrium p q (inversion (p none) 1 y) ∧
      potential p q (inversion (p none) 1 y) = C ∧
      ∑ i, weight p q (inversion (p none) 1 y) i =
        dist y (p none) ^ 5 *
          ∑ i, weight (correctedSites p) (correctedCharges p q C) y i := by
  have h := dual (correctedSites_injective hp) hy hU
  have c : correctedSites p none = p none := inversion_self _ _
  rw [sites_sites,charges_charges hp,c] at h
  exact ⟨h.1,h.2.1.trans (neg_neg C),h.2.2⟩

/-- The inversion maps the equilibria of the original charges at the level C onto the
equilibria of the inverted charges, with the charge −C at the centre, at the level minus the
original charge of the centre. -/
theorem dual_image (hp : Function.Injective p) :
    inversion (p none) 1 '' {x | Equilibrium p q x ∧ potential p q x = C} =
      {y | Equilibrium (correctedSites p) (correctedCharges p q C) y ∧
        potential (correctedSites p) (correctedCharges p q C) y = -q none} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hU⟩, rfl⟩
    exact ⟨(dual hp hx hU).1,(dual hp hx hU).2.1⟩
  · rintro ⟨hy, hU⟩
    exact ⟨_,⟨(dual_back hp hy hU).1,(dual_back hp hy hU).2.1⟩,
      inversion_inversion _ one_ne_zero _⟩

/-- The same for the equilibria whose weights have negative sum. -/
theorem dual_image_light (hp : Function.Injective p) :
    inversion (p none) 1 ''
        {x | Equilibrium p q x ∧ potential p q x = C ∧ ∑ i, weight p q x i < 0} =
      {y | Equilibrium (correctedSites p) (correctedCharges p q C) y ∧
        potential (correctedSites p) (correctedCharges p q C) y = -q none ∧
        ∑ i, weight (correctedSites p) (correctedCharges p q C) y i < 0} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hU, hW⟩, rfl⟩
    have h := dual hp hx hU
    refine ⟨h.1,h.2.1,?_⟩
    rw [h.2.2]
    exact mul_neg_of_pos_of_neg (pow_pos (dist_pos.mpr (hx.1 none)) 5) hW
  · rintro ⟨hy, hU, hW⟩
    have h := dual_back hp hy hU
    have c : y ≠ p none := by
      have := hy.1 none
      rwa [show correctedSites p none = p none from inversion_self _ _] at this
    refine ⟨_,⟨h.1,h.2.1,?_⟩,inversion_inversion _ one_ne_zero _⟩
    rw [h.2.2]
    exact mul_neg_of_pos_of_neg (pow_pos (dist_pos.mpr c) 5) hW

/-- The original charges have as many equilibria at the level C as the inverted charges,
with the charge −C at the centre, have at the level minus the original charge of the
centre. -/
theorem dual_encard (hp : Function.Injective p) :
    {y | Equilibrium (correctedSites p) (correctedCharges p q C) y ∧
        potential (correctedSites p) (correctedCharges p q C) y = -q none}.encard =
      {x | Equilibrium p q x ∧ potential p q x = C}.encard := by
  rw [← dual_image hp]
  exact (inversion_injective _ one_ne_zero).encard_image _

/-- The same count for the equilibria whose weights have negative sum. -/
theorem dual_encard_light (hp : Function.Injective p) :
    {y | Equilibrium (correctedSites p) (correctedCharges p q C) y ∧
        potential (correctedSites p) (correctedCharges p q C) y = -q none ∧
        ∑ i, weight (correctedSites p) (correctedCharges p q C) y i < 0}.encard =
      {x | Equilibrium p q x ∧ potential p q x = C ∧ ∑ i, weight p q x i < 0}.encard := by
  rw [← dual_image_light hp]
  exact (inversion_injective _ one_ne_zero).encard_image _

end
end Max.Hypotheses.PolyMax.Lone.Dual
