import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionAtom

/-! # A strip for the actual signed transfer increments

For all physical equilibria at once, test the changes against an
arbitrary unit normal. The strip width has the original field units.
It is a single number independent of the receiver, start and plane.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePlane

open Electrostatics RayPruneProjectionAtom Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : ℝ}

def Thick (p : Fin n → Space) (q : Fin n → ℝ) (c : ℝ) :=
  ∀ x, Equilibrium p q x → ∀ e : Space, ‖e‖ = 1 → ∀ j,
    ((univ.erase j).filter (fun i => |delta p q x e j i| ≤ c)).card ≤ 2

def Apart (p : Fin n → Space) (q : Fin n → ℝ) (c : ℝ) :=
  ∀ x, Equilibrium p q x → ∀ e : Space, ‖e‖ = 1 → ∀ j (i : Fin 3 ↪ Fin n),
    (∀ a, i a ≠ j) → ∃ a, c < |delta p q x e j (i a)|

theorem thick (h : Apart p q c) : Thick p q c := by
  intro x root e unit j
  by_contra! high
  let S := (univ.erase j).filter (fun i => |delta p q x e j i| ≤ c)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card S by
      rw [Fintype.card_coe,Fintype.card_fin]
      exact high)
  let i : Fin 3 ↪ Fin n := ⟨fun a => (f a).val,Subtype.val_injective.comp f.injective⟩
  have mem (a) : i a ∈ S := (f a).property
  obtain ⟨a,lt⟩ := h x root e unit j i fun a =>
    (mem_erase.mp (mem_filter.mp (mem a)).1).1
  exact lt.not_ge (mem_filter.mp (mem a)).2

theorem mono {b : ℝ} (h : Thick p q c) (bc : b ≤ c) : Thick p q b := by
  intro x root e unit j
  apply le_trans _ (h x root e unit j)
  exact card_le_card fun i hi => by
    obtain ⟨mem,le⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem,le.trans bc⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePlane
