import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneInjection

/-! # Deleting all zero columns of one transported array

A map to representatives sends the full strength of each label to
its image. Its range is fixed before selecting the surviving roots.
The shortened array and the augmented array with zero-strength
spectators have exactly equal fields as functions of position.
We only transfer regular roots away from every original label.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneArray

open Electrostatics RaySignedPlan Finset
open JointWeakDeleteClaim RayPruneInjection

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {ρ : Fin n → Fin n} {T : Finset Space} {x : Space}

def keep (ρ : Fin n → Fin n) := univ.image ρ

def plan (q : Fin n → ℝ) (ρ : Fin n → Fin n) : Plan n n :=
  ⟨ρ,id,q⟩

def merged (q : Fin n → ℝ) (ρ : Fin n → Fin n) := add q (plan q ρ)

def rep (ρ : Fin n → Fin n) : Fin (keep ρ).card ≃ keep ρ :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (keep ρ))).symm

def restrict {α : Type} (ρ : Fin n → Fin n) (v : Fin n → α)
    (j : Fin (keep ρ).card) := v (rep ρ j).val

theorem live [NeZero n] (ρ : Fin n → Fin n) : 0 < (keep ρ).card :=
  card_pos.mpr ⟨ρ 0,mem_image_of_mem _ (mem_univ _)⟩

theorem weight (q : Fin n → ℝ) (ρ : Fin n → Fin n) (i : Fin n) :
    merged q ρ i = ∑ j, if i = ρ j then q j else 0 := by
  simp [merged,add,plan,sum_sub_distrib]

theorem absent (q : Fin n → ℝ) {i : Fin n} (out : i ∉ keep ρ) : merged q ρ i = 0 := by
  rw [weight]
  exact sum_eq_zero fun j hj => if_neg fun eq => out (mem_image.mpr ⟨j,hj,eq.symm⟩)

theorem total {A : Type} [AddCommMonoid A] {f : Fin n → A}
    (zero : ∀ i ∉ keep ρ, f i = 0) : (∑ i, restrict ρ f i) = ∑ i, f i := by
  calc
    _ = ∑ i : keep ρ, f i.val := Equiv.sum_comp (rep ρ) fun i => f i.val
    _ = ∑ i ∈ keep ρ, f i := sum_attach (keep ρ) f
    _ = _ := sum_subset (subset_univ _) fun i _ => zero i

theorem mass (q : Fin n → ℝ) (ρ : Fin n → Fin n) :
    (∑ i, restrict ρ (merged q ρ) i) = ∑ i, q i :=
  (total (fun _ => absent q)).trans (net q (plan q ρ))

theorem physical (p : Fin n → Space) (q : Fin n → ℝ) (ρ : Fin n → Fin n) :
    field (restrict ρ p) (restrict ρ (merged q ρ)) = field p (merged q ρ) := by
  funext y
  exact total (ρ := ρ) (f := fun i =>
    Electrostatics.weight p (merged q ρ) y i • (y-p i)) fun i hi => by
      simp [Electrostatics.weight,absent q hi]

theorem regular (reg : Nondegenerate p (merged q ρ) x) :
    Nondegenerate (restrict ρ p) (restrict ρ (merged q ρ)) x := by
  refine ⟨⟨fun j => reg.1.1 _,?_⟩,?_⟩
  · rw [physical,reg.1.2]
  rw [physical]
  exact reg.2

theorem assignment (ok : ∀ x ∈ T, Equilibrium p q x ∧ Claimed p q (merged q ρ) x) :
    ∃ y : T → Space, Function.Injective y ∧
      ∀ i, Nondegenerate (restrict ρ p) (restrict ρ (merged q ρ)) (y i) ∧
        Owns p q i.val (y i) := by
  obtain ⟨y,inj,h⟩ := label ok
  exact ⟨y,inj,fun i => ⟨regular (h i).1,(h i).2⟩⟩

theorem send (ok : ∀ x ∈ T, Equilibrium p q x ∧ Claimed p q (merged q ρ) x) :
    Sends T (restrict ρ p) (restrict ρ (merged q ρ)) := by
  obtain ⟨y,inj,h⟩ := assignment ok
  exact ⟨y,inj,fun i => (h i).1⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneArray
