import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCluster

/-! # Realizing the entire orientation loss by disjoint pairs

Both coordinates are injective and the two ranges are disjoint.
Each pair lies on the same component. No choice of a path or of
an orientation pairing is built into the count.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePairs

open Electrostatics Finset
open JointWeakDeleteCell JointWeakDeleteIndex JointWeakDeleteCluster
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {U : Set Space}

private theorem select {k : ℕ} {S : Finset Space} (le : k ≤ S.card) :
    ∃ f : Fin k → Space, Function.Injective f ∧ ∀ i, f i ∈ S := by
  obtain ⟨f⟩ : Nonempty (Fin k ↪ S) := Function.Embedding.nonempty_of_card_le (by simpa)
  exact ⟨fun i => (f i).val,Subtype.val_injective.comp f.injective,fun i => (f i).property⟩

def jac (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  (fderiv ℝ (field p q) x).det

theorem local_pairs (p : Fin n → Space) (q : Fin n → ℝ) (U : Set Space) :
    ∃ f g : Fin (minority p q U) → Space,
      Function.Injective f ∧ Function.Injective g ∧
      ∀ i, f i ∈ part p q U ∧ 0 < jac p q (f i) ∧ g i ∈ part p q U ∧ jac p q (g i) < 0 := by
  let A := (part p q U).filter fun x => 0 < jac p q x
  let B := (part p q U).filter fun x => jac p q x < 0
  obtain ⟨f,hf,l⟩ := select (min_le_left A.card B.card)
  obtain ⟨g,hg,r⟩ := select (min_le_right A.card B.card)
  refine ⟨f,g,hf,hg,fun i => ?_⟩
  exact ⟨(mem_filter.mp (l i)).1,(mem_filter.mp (l i)).2,mem_filter.mp (r i)⟩

variable [NeZero n] {δ : ℝ} {T : Finset Space}

abbrev Row (p : Fin n → Space) (q : Fin n → ℝ) (δ : ℝ) (T : Finset Space) :=
  (C : family p q δ T) × Fin (minority p q C.val)

theorem size (p : Fin n → Space) (q : Fin n → ℝ) (δ : ℝ) (T : Finset Space) :
    Fintype.card (Row p q δ T) = budget p q δ T := by
  simp only [Row,Fintype.card_sigma,Fintype.card_fin,budget]

private theorem inj
    {f : (C : family p q δ T) → Fin (minority p q C.val) → Space}
    (each : ∀ C, Function.Injective (f C))
    (loc : ∀ C i, f C i ∈ C.val) :
    Function.Injective (fun a : Row p q δ T => f a.1 a.2) := by
  rintro ⟨C,i⟩ ⟨D,j⟩ h
  change f C i = f D j at h
  have same : C = D := by
    by_contra ne
    exact Set.disjoint_left.mp (separate p q δ T ne) (loc C i) (h.symm ▸ loc D j)
  subst D
  exact congrArg (Sigma.mk C) (each C h)

theorem pack (p : Fin n → Space) (q : Fin n → ℝ) (δ : ℝ) (T : Finset Space) :
    ∃ f g : Row p q δ T → Space, Function.Injective f ∧ Function.Injective g ∧
      (∀ i j, f i ≠ g j) ∧
      ∀ i, f i ∈ part p q i.1.val ∧ 0 < jac p q (f i) ∧
        g i ∈ part p q i.1.val ∧ jac p q (g i) < 0 := by
  choose f g hf hg h using fun C : family p q δ T => local_pairs p q C.val
  refine ⟨fun i => f i.1 i.2,fun i => g i.1 i.2,
    inj hf (fun C i => (mem_filter.mp (h C i).1).2),
    inj hg (fun C i => (mem_filter.mp (h C i).2.2.1).2),?_,fun i => h i.1 i.2⟩
  intro i j eq
  have pos := (h i.1 i.2).2.1
  change f i.1 i.2 = g j.1 j.2 at eq
  rw [eq] at pos
  exact pos.not_gt (h j.1 j.2).2.2.2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePairs
