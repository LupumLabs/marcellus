import Max.Hypotheses.PolyMax.Splitting.Generic

/-! # Avoiding exceptional sets while moving a single site -/

namespace Max.Hypotheses.PolyMax.OneSite

open Electrostatics Filter Topology MeasureTheory Set

set_option autoImplicit false

/-- For almost every displacement, all equilibria simultaneously satisfy
any fixed property which holds almost everywhere in physical space. -/
theorem ae_all_roots {ι : Type*} [Fintype ι] (p : ι → Space) {q : ι → ℝ}
    {j : ι} (hq : q j ≠ 0) {P : Space → Prop} (good : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ h ∂volume, ∀ x, Equilibrium (move p j h) q x → P x := by
  let D := {x | ¬ P x ∧ ∃ h, Equilibrium (move p j h) q x}
  have null : volume D = 0 :=
    measure_mono_null (fun _ hx => hx.1) (ae_iff.mp good)
  have smooth : DifferentiableOn ℝ (displacement p q j) D := by
    rintro x ⟨_,h,hx⟩
    exact ((smooth_displacement hq hx).differentiableAt one_ne_zero).differentiableWithinAt
  have avoid := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume smooth null
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp avoid] with h hh
  exact fun x hx => by_contra fun ne => hh ⟨x,⟨ne,h,hx⟩,(equilibrium_iff hq hx.1).mp hx⟩

end Max.Hypotheses.PolyMax.OneSite
