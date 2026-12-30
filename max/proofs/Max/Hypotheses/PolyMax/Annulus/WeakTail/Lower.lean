import Max.Hypotheses.PolyMax.Annulus.WeakTail.Exceptions

/-! # At least one regular equilibrium per active nonexceptional site -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakTail

open Finset Metric Electrostatics WeakCore ComplexDegree
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {o : Fin n} {M : ℝ}
  {T : Finset (Fin n)}

/-- An active weak charge with a sufficiently large background creates
one regular equilibrium in its own ball. These balls are disjoint. -/
theorem witnesses (scale : Scale p o M) (gap : Gap q o T (base M)) :
    let G := active q T \ exceptional p q T o M
    ∃ x : G → Space, Function.Injective x ∧
      ∀ i, x i ∈ patch p M i.val ∧ Nondegenerate p q (x i) ∧
        ∀ y ∈ patch p M i.val, Equilibrium p q y → y = x i := by
  let G := active q T \ exceptional p q T o M
  have ok (i : G) := mem_sdiff.mp i.property
  have on (i : G) := mem_filter.mp (show i.val ∈ active q T from (ok i).1)
  have good (i : G) := background scale gap (mem_compl.mp (on i).1) (ok i).2
  choose x near root only using fun i : G => (good i).unique (on i).2
  refine ⟨x,?_,fun i => ⟨near i,(good i).regular (near i) (root i),only i⟩⟩
  intro i j e
  exact Subtype.ext (disjoint scale (near i) (e.symm ▸ near j))

theorem lower (scale : Scale p o M) (gap : Gap q o T (base M)) :
    ((active q T).card - degree (T.card+10) : ℕ) ≤ {x | Nondegenerate p q x}.encard := by
  obtain ⟨x,inj,roots⟩ := witnesses scale gap
  have bound : (active q T).card - degree (T.card+10) ≤
      (active q T \ exceptional p q T o M).card :=
    (Nat.sub_le_sub_left (exceptional_bound scale gap) _).trans (le_card_sdiff ..)
  have sub : Set.range x ⊆ {x | Nondegenerate p q x} := by
    rintro _ ⟨i,rfl⟩
    exact (roots i).2.1
  apply le_trans _ (Set.encard_mono sub)
  rw [← Set.image_univ,inj.encard_image,Set.encard_univ]
  rw [ENat.card_eq_coe_fintype_card,Fintype.card_coe]
  exact_mod_cast bound

end
end Max.Hypotheses.PolyMax.Annulus.WeakTail
