import Max.Hypotheses.PolyMax.Lone.Dual.Level
import Max.Hypotheses.PolyMax.Lone.Dual.Hessian

/-! # Inversion at site 0 of sites indexed by `Fin (n + 1)`

Relabelling the sites and the charges by a bijection keeps the potential,
the equilibria and the sum of the weights (`Dual.potential_comp`,
`Dual.equilibrium_comp`, `Dual.mass_comp`). Through `finSuccEquiv`, which
sends 0 to `none`, the results on inversion at a site hold for sites `a`
indexed by `Fin (n + 1)`, with the centre at `a 0`.

`Dual.image a` keeps site 0 and inverts the other sites in the unit sphere
about it. `Dual.charge a q C` puts −C at site 0 and divides every other
charge by the distance of its site from site 0. The inversion maps the
equilibria at the level C onto the equilibria of the new charges at the new
sites at the level −q 0 (`Dual.level_image`), also for weights of negative
sum (`Dual.level_image_light`). So the two sets have the same number of
points (`Dual.level_encard`, `Dual.level_encard_light`). Nondegeneracy, and
negativity of the Hessian on a subspace that holds x − a 0, carry over
(`Dual.level_nondegenerate`, `Dual.level_negative`). The construction is an
involution (`Dual.image_image`, `Dual.charge_charge`).
-/

namespace Max.Hypotheses.PolyMax.Lone.Dual

open Electrostatics Electrostatics.Kelvin EuclideanGeometry Challenge

set_option autoImplicit false
noncomputable section

section Comp

variable {ι κ V : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup V]
variable (e : κ ≃ ι) (p : ι → V) (q : ι → ℝ) (x : V)

/-- Relabelling keeps the potential. -/
theorem potential_comp : Kelvin.potential (p ∘ e) (q ∘ e) = Kelvin.potential p q :=
  funext fun x => e.sum_comp fun i => q i / dist x (p i)

/-- Relabelling keeps the sum of the weights. -/
theorem mass_comp : ∑ i, weight (p ∘ e) (q ∘ e) x i = ∑ i, weight p q x i :=
  e.sum_comp (weight p q x)

variable [InnerProductSpace ℝ V]

/-- Relabelling keeps the field. -/
theorem field_comp : field (p ∘ e) (q ∘ e) x = field p q x :=
  e.sum_comp fun i => weight p q x i • (x - p i)

/-- Relabelling keeps the equilibria. -/
theorem equilibrium_comp : Equilibrium (p ∘ e) (q ∘ e) x ↔ Equilibrium p q x := by
  unfold Equilibrium
  rw [field_comp]
  exact and_congr_left' (e.surjective.forall (p := fun i => x ≠ p i)).symm

end Comp

variable {n : ℕ}

/-- Site 0 kept, the other sites inverted in the unit sphere about it. -/
def image (a : Fin (n + 1) → Space) : Fin (n + 1) → Space :=
  correctedSites (a ∘ (finSuccEquiv n).symm) ∘ finSuccEquiv n

/-- The charge −C at site 0, every other charge divided by the distance of its site from
site 0. -/
def charge (a : Fin (n + 1) → Space) (q : Fin (n + 1) → ℝ) (C : ℝ) : Fin (n + 1) → ℝ :=
  correctedCharges (a ∘ (finSuccEquiv n).symm) (q ∘ (finSuccEquiv n).symm) C ∘ finSuccEquiv n

section Values

variable (a : Fin (n + 1) → Space) (q : Fin (n + 1) → ℝ) (C : ℝ)

@[simp] theorem image_zero : image a 0 = a 0 := by
  simp [image, correctedSites]

@[simp] theorem image_succ (i : Fin n) : image a i.succ = inversion (a 0) 1 (a i.succ) := by
  simp [image, correctedSites]

@[simp] theorem charge_zero : charge a q C 0 = -C := by
  simp [charge, correctedCharges]

@[simp] theorem charge_succ (i : Fin n) :
    charge a q C i.succ = q i.succ / dist (a i.succ) (a 0) := by
  simp [charge, correctedCharges, charges]

end Values

section Option

variable (a : Fin (n + 1) → Space) (q : Fin (n + 1) → ℝ) (C : ℝ) (x : Space)

private theorem centre {α : Type*} (f : Fin (n + 1) → α) :
    (f ∘ (finSuccEquiv n).symm) none = f 0 := by
  simp

private theorem image_symm :
    image a ∘ (finSuccEquiv n).symm = correctedSites (a ∘ (finSuccEquiv n).symm) := by
  rw [image,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]

private theorem charge_symm :
    charge a q C ∘ (finSuccEquiv n).symm =
      correctedCharges (a ∘ (finSuccEquiv n).symm) (q ∘ (finSuccEquiv n).symm) C := by
  rw [charge,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]

private theorem potential_opt :
    Challenge.potential q a =
      Kelvin.potential (a ∘ (finSuccEquiv n).symm) (q ∘ (finSuccEquiv n).symm) :=
  (potential_comp _ _ _).symm

private theorem potential_dual :
    Challenge.potential (charge a q C) (image a) =
      Kelvin.potential (correctedSites (a ∘ (finSuccEquiv n).symm))
        (correctedCharges (a ∘ (finSuccEquiv n).symm) (q ∘ (finSuccEquiv n).symm) C) :=
  potential_comp _ _ _

private theorem mem_opt :
    x ∈ equilibria q a ↔
      Equilibrium (a ∘ (finSuccEquiv n).symm) (q ∘ (finSuccEquiv n).symm) x :=
  Challenge.mem_iff.trans (equilibrium_comp _ _ _ _).symm

private theorem mem_dual :
    x ∈ equilibria (charge a q C) (image a) ↔
      Equilibrium (correctedSites (a ∘ (finSuccEquiv n).symm))
        (correctedCharges (a ∘ (finSuccEquiv n).symm) (q ∘ (finSuccEquiv n).symm) C) x :=
  Challenge.mem_iff.trans (equilibrium_comp _ _ _ _)

private theorem mass_opt :
    ∑ i, weight a q x i =
      ∑ i, weight (a ∘ (finSuccEquiv n).symm) (q ∘ (finSuccEquiv n).symm) x i :=
  (mass_comp _ _ _ _).symm

private theorem mass_dual :
    ∑ i, weight (image a) (charge a q C) x i =
      ∑ i, weight (correctedSites (a ∘ (finSuccEquiv n).symm))
        (correctedCharges (a ∘ (finSuccEquiv n).symm) (q ∘ (finSuccEquiv n).symm) C) x i :=
  mass_comp _ _ _ _

end Option

variable {a : Fin (n + 1) → Space} {q : Fin (n + 1) → ℝ} {x : Space} {C : ℝ}

/-- The inversion about site 0 maps the equilibria at the level C onto the equilibria of the
new charges at the new sites at the level −q 0. -/
theorem level_image (ha : Function.Injective a) :
    inversion (a 0) 1 '' {x ∈ equilibria q a | Challenge.potential q a x = C} =
      {y ∈ equilibria (charge a q C) (image a) |
        Challenge.potential (charge a q C) (image a) y = -q 0} := by
  have h := dual_image (q := q ∘ (finSuccEquiv n).symm) (C := C)
    (ha.comp (finSuccEquiv n).symm.injective)
  rw [centre,centre] at h
  convert h using 2
  · ext x
    simp only [Set.mem_setOf_eq]
    rw [mem_opt,potential_opt]
  · ext y
    rw [mem_dual,potential_dual]

/-- The same for the equilibria whose weights have negative sum. -/
theorem level_image_light (ha : Function.Injective a) :
    inversion (a 0) 1 ''
        {x ∈ equilibria q a | Challenge.potential q a x = C ∧ ∑ i, weight a q x i < 0} =
      {y ∈ equilibria (charge a q C) (image a) |
        Challenge.potential (charge a q C) (image a) y = -q 0 ∧
          ∑ i, weight (image a) (charge a q C) y i < 0} := by
  have h := dual_image_light (q := q ∘ (finSuccEquiv n).symm) (C := C)
    (ha.comp (finSuccEquiv n).symm.injective)
  rw [centre,centre] at h
  convert h using 2
  · ext x
    simp only [Set.mem_setOf_eq]
    rw [mem_opt,potential_opt,mass_opt]
  · ext y
    rw [mem_dual,potential_dual,mass_dual]

/-- The two levels have the same number of equilibria. -/
theorem level_encard (ha : Function.Injective a) :
    {y ∈ equilibria (charge a q C) (image a) |
        Challenge.potential (charge a q C) (image a) y = -q 0}.encard =
      {x ∈ equilibria q a | Challenge.potential q a x = C}.encard := by
  rw [← level_image ha]
  exact (inversion_injective _ one_ne_zero).encard_image _

/-- The same count for the equilibria whose weights have negative sum. -/
theorem level_encard_light (ha : Function.Injective a) :
    {y ∈ equilibria (charge a q C) (image a) |
        Challenge.potential (charge a q C) (image a) y = -q 0 ∧
          ∑ i, weight (image a) (charge a q C) y i < 0}.encard =
      {x ∈ equilibria q a |
        Challenge.potential q a x = C ∧ ∑ i, weight a q x i < 0}.encard := by
  rw [← level_image_light ha]
  exact (inversion_injective _ one_ne_zero).encard_image _

/-- Let x be an equilibrium at the level C. The image of x has a nondegenerate Hessian for
the new charges at the new sites exactly when x has one. -/
theorem level_nondegenerate (ha : Function.Injective a) (hx : x ∈ equilibria q a)
    (hU : Challenge.potential q a x = C) :
    HasNondegenerateHessianAt (Challenge.potential (charge a q C) (image a))
        (inversion (a 0) 1 x) ↔
      HasNondegenerateHessianAt (Challenge.potential q a) x := by
  rw [mem_opt] at hx
  rw [potential_opt] at hU
  have h := dual_nondegenerate (ha.comp (finSuccEquiv n).symm.injective) hx hU
  rw [centre] at h
  rw [potential_dual,potential_opt]
  exact h

/-- Let x be an equilibrium at the level C and S a subspace that holds x − a 0. The second
derivative of the new potential at the image of x is negative on the nonzero directions of S
exactly when the one at x is. -/
theorem level_negative (ha : Function.Injective a) (hx : x ∈ equilibria q a)
    (hU : Challenge.potential q a x = C) {S : Submodule ℝ Space} (hS : x - a 0 ∈ S) :
    (∀ b ∈ S, b ≠ 0 → iteratedFDeriv ℝ 2 (Challenge.potential (charge a q C) (image a))
        (inversion (a 0) 1 x) ![b, b] < 0) ↔
      ∀ b ∈ S, b ≠ 0 → iteratedFDeriv ℝ 2 (Challenge.potential q a) x ![b, b] < 0 := by
  rw [mem_opt] at hx
  rw [potential_opt] at hU
  rw [← centre a] at hS
  have h := dual_negative (ha.comp (finSuccEquiv n).symm.injective) hx hU hS
  rw [centre] at h
  rw [potential_dual,potential_opt]
  exact h

/-- Inverting the new sites gives the sites back. -/
theorem image_image (a : Fin (n + 1) → Space) : image (image a) = a := by
  rw [image,image_symm,sites_sites,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]

/-- The new charges of the new charges, with −q 0 at site 0, are the charges. -/
theorem charge_charge (ha : Function.Injective a) (q : Fin (n + 1) → ℝ) (C : ℝ) :
    charge (image a) (charge a q C) (-q 0) = q := by
  have h := charges_charges (ha.comp (finSuccEquiv n).symm.injective) (q ∘ (finSuccEquiv n).symm) C
  rw [centre] at h
  rw [charge,image_symm,charge_symm,h,Function.comp_assoc,Equiv.symm_comp_self,
    Function.comp_id]

end
end Max.Hypotheses.PolyMax.Lone.Dual
