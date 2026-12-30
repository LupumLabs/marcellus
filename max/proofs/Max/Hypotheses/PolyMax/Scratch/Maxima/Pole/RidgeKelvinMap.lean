import Max.Hypotheses.PolyMax.Lone.Dual.Fin
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Ridge

/-! # Inverting genuine in-plane maxima at an arbitrary labelled pole

Use the library's equilibrium and Hessian transfer theorems after moving the
chosen pole to the option label none. The in-plane maximum test is preserved
on each level. The strength of the pole in the transformed potential is minus
the level, whereas the level of the image is minus the original pole strength.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeKelvinMap

open Challenge Electrostatics EuclideanGeometry Ridge Lone
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k : Fin n}
  {v X : Space} {b C : ℝ}

/-- Inversion fixes the centre and preserves the labels of all sites. -/
def sites (p : Fin n → Space) (k : Fin n) := inversion (p k) 1 ∘ p

/-- The level C determines the new charge at k. -/
def load (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (C : ℝ) (j : Fin n) :=
  if j = k then -C else q j / dist (p j) (p k)

theorem sites_pole (p : Fin n → Space) (k : Fin n) : sites p k k = p k :=
  inversion_self _ _

theorem load_pole (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (C : ℝ) :
    load p q k C k = -C := if_pos rfl

theorem sites_injective (hp : Function.Injective p) (k : Fin n) :
    Function.Injective (sites p k) :=
  (inversion_injective _ one_ne_zero).comp hp

theorem sites_sites (p : Fin n → Space) (k : Fin n) : sites (sites p k) k = p := by
  funext j
  change inversion (sites p k k) 1 (inversion (p k) 1 (p j)) = p j
  rw [sites_pole, inversion_inversion _ one_ne_zero]

theorem load_load (hp : Function.Injective p) (q : Fin n → ℝ) (k : Fin n) (C : ℝ) :
    load (sites p k) (load p q k C) k (-q k) = q := by
  funext j
  by_cases h : j = k
  · simp [h, load]
  have hn := dist_ne_zero.mpr (hp.ne h)
  simp only [load, if_neg h, sites_pole]
  rw [sites, Function.comp_apply, dist_inversion_center, one_pow, one_div, div_inv_eq_mul,
    div_mul_cancel₀ _ hn]

/-- The plane through the centre is fixed as a set. -/
theorem plane {o : Space} (ho : ⟪v, o⟫ = b) (hx : ⟪v, X⟫ = b) :
    ⟪v, inversion o 1 X⟫ = b := by
  have eq := inversion_vsub_center o 1 X
  rw [vsub_eq_sub, vsub_eq_sub] at eq
  rw [← ho, ← sub_eq_zero, ← inner_sub_right, eq, real_inner_smul_right,
    inner_sub_right, hx, ho, sub_self, mul_zero]

private theorem relabel (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (C : ℝ) :
    Kelvin.correctedCharges (p ∘ Equiv.optionSubtypeNe k) (q ∘ Equiv.optionSubtypeNe k) C =
      load p q k C ∘ Equiv.optionSubtypeNe k := by
  funext j
  cases j with
  | none => exact (load_pole _ _ _ _).symm
  | some j =>
    change q j / dist (p j) (p k) = load p q k C j
    exact (if_neg j.property).symm

/-- Forward transfer with the correct tangent plane and the actual Hessian. -/
theorem forward (hp : Function.Injective p) (hk : ⟪v, p k⟫ = b)
    (h : Maximum p q v b X) (eq : potential q p X = C) :
    Maximum (sites p k) (load p q k C) v b (inversion (p k) 1 X) ∧
      potential (load p q k C) (sites p k) (inversion (p k) 1 X) = -q k := by
  let E := Equiv.optionSubtypeNe k
  have he := (Dual.equilibrium_comp E p q X).mpr (mem_iff.mp h.1)
  have lev : Kelvin.potential (p ∘ E) (q ∘ E) X = C :=
    (congrFun (Dual.potential_comp E p q) X).trans eq
  have pass := Dual.dual (hp.comp E.injective) he lev
  let S := LinearMap.ker (innerₗ Space v)
  have tan : X - (p ∘ E) none ∈ S := by
    change ⟪v, X - p k⟫ = 0
    rw [inner_sub_right, h.2.1, hk, sub_self]
  have second := Dual.dual_negative (hp.comp E.injective) he lev tan
  have image : Kelvin.correctedSites (p ∘ E) = sites p k ∘ E := rfl
  have loads : Kelvin.correctedCharges (p ∘ E) (q ∘ E) C = load p q k C ∘ E :=
    relabel p q k C
  rw [image, loads, Dual.equilibrium_comp, Dual.potential_comp] at pass
  rw [image, loads, Dual.potential_comp, Dual.potential_comp] at second
  exact ⟨⟨mem_iff.mpr pass.1, plane hk h.2.1, second.mpr h.2.2⟩, pass.2.1⟩

/-- Inversion is an involution on planar maxima together with their levels. -/
theorem maximum_iff (hp : Function.Injective p) (hk : ⟪v, p k⟫ = b) :
    Maximum p q v b X ∧ potential q p X = C ↔
      Maximum (sites p k) (load p q k C) v b (inversion (p k) 1 X) ∧
        potential (load p q k C) (sites p k) (inversion (p k) 1 X) = -q k := by
  refine ⟨fun h => forward hp hk h.1 h.2, ?_⟩
  rintro ⟨h, eq⟩
  have level : ⟪v, sites p k k⟫ = b := by rw [sites_pole, hk]
  have back := forward (sites_injective hp k) level h eq
  rwa [sites_sites, load_load hp, sites_pole, inversion_inversion _ one_ne_zero,
    load_pole, neg_neg] at back

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeKelvinMap
