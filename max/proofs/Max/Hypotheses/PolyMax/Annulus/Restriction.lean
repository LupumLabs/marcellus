import Max.Hypotheses.PolyMax.Annulus.Distance.Margin

/-! # Restricting the lifted margin to selected sites -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

namespace Distance

variable {m n : ℕ} {p : Fin n → Space} {M : ℝ} {u : Fin m → Fin n}

private theorem restrict_columns (inj : Function.Injective u) {s : Finset (Option (Fin m))}
    (h : ∀ c : Option (Fin n) → ℂ, ∀ i ∈ s.image (Option.map u),
      ‖c i‖ ≤ M * ‖∑ j ∈ s.image (Option.map u), c j • column p j‖) :
    ∀ c : Option (Fin m) → ℂ, ∀ i ∈ s, ‖c i‖ ≤ M * ‖∑ j ∈ s, c j • column (p ∘ u) j‖ := by
  let g := Option.map u
  have hg : Function.Injective g := by
    rintro (_|i) (_|j) e <;> simp_all only [g,Option.map_none,Option.map_some,
      Option.some.injEq,inj.eq_iff,reduceCtorEq]
  have eq (i) : column p (g i) = column (p ∘ u) i := by cases i <;> rfl
  intro c i hi
  let d := Function.extend g c (fun _ => 0)
  have ed (j) : d (g j) = c j := hg.extend_apply c _ j
  have le := h d (g i) (Finset.mem_image_of_mem g hi)
  simpa only [g,Finset.sum_image hg.injOn,ed,eq] using le

theorem Margin.restrict (h : Margin p M) (inj : Function.Injective u) :
    Margin (p ∘ u) M :=
  fun _ hs => restrict_columns inj (h _ (Finset.card_image_le.trans hs))

theorem Marked.restrict {o : Fin m} (h : Marked p M (u o)) (inj : Function.Injective u) :
    Marked (p ∘ u) M o :=
  fun _ hs ho => restrict_columns inj (h _ (Finset.card_image_le.trans hs)
    (Finset.mem_image_of_mem (Option.map u) ho))

end Distance

end
end Max.Hypotheses.PolyMax.Annulus
