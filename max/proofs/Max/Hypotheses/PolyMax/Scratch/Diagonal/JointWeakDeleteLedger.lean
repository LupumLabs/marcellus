import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteAtlas

/-! # All pairs charged by the defect regions

A pair inside a protected component stays in that component.
Among the others a pair can cross between components only by
approaching different affected poles in a magnitude tie.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteLedger

open Electrostatics Challenge Finset
open JointWeakDeleteRegion JointWeakDeleteIndex JointWeakDeletePartition
open JointWeakDeleteDefect JointWeakDeleteTips JointWeakDeletePairs
open JointWeakDeleteAtlas
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {ι : Type*} [Fintype ι] {V : ι → Set Space}

abbrev Row (p : Fin n → Space) (q : Fin n → ℝ) (V : ι → Set Space) :=
  (k : Option ι) × Fin (minority p q (complete V k))

omit [Fintype ι] in
private theorem inj
    (sep : Pairwise fun i j => Disjoint (V i) (V j))
    {f : (k : Option ι) → Fin (minority p q (complete V k)) → Space}
    (each : ∀ k, Function.Injective (f k))
    (loc : ∀ k a, f k a ∈ complete V k) :
    Function.Injective (fun a : Row p q V => f a.1 a.2) := by
  rintro ⟨C,i⟩ ⟨D,j⟩ h
  change f C i = f D j at h
  have same : C = D := by
    by_contra ne
    exact Set.disjoint_left.mp (pairwise sep ne) (loc C i) (h.symm ▸ loc D j)
  subst D
  exact congrArg (Sigma.mk C) (each C h)

theorem pack (p : Fin n → Space) (q : Fin n → ℝ)
    (sep : Pairwise fun i j => Disjoint (V i) (V j)) :
    ∃ f g : Fin (cost p q V) → Space, Function.Injective f ∧ Function.Injective g ∧
      (∀ a b, f a ≠ g b) ∧ ∀ a, 0 < jac p q (f a) ∧ jac p q (g a) < 0 ∧
        ∃ k, f a ∈ part p q (complete V k) ∧ g a ∈ part p q (complete V k) := by
  choose u v hu hv h using fun k : Option ι => local_pairs p q (complete V k)
  have count : Fintype.card (Row p q V) = cost p q V := by
    simp only [Row,Fintype.card_sigma,Fintype.card_fin,cost]
  let e := (Fintype.equivFinOfCardEq count).symm
  refine ⟨fun i => u (e i).1 (e i).2,fun i => v (e i).1 (e i).2,
    (inj sep hu (fun k a => (mem_filter.mp (h k a).1).2)).comp e.injective,
    (inj sep hv (fun k a => (mem_filter.mp (h k a).2.2.1).2)).comp e.injective,?_,?_⟩
  · intro i j eq
    change u (e i).1 (e i).2 = v (e j).1 (e j).2 at eq
    have pos := (h (e i).1 (e i).2).2.1
    rw [eq] at pos
    exact pos.not_gt (h (e j).1 (e j).2).2.2.2
  intro i
  obtain ⟨l,pos,r,neg⟩ := h (e i).1 (e i).2
  exact ⟨pos,neg,(e i).1,l,r⟩

structure Pairs (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (k : ℕ) where
  f : Fin k → Space
  g : Fin k → Space
  left : Function.Injective f
  right : Function.Injective g
  apart : ∀ a b, f a ≠ g b
  roots : ∀ a, Equilibrium p q (f a) ∧ Equilibrium p q (g a)
  signs : ∀ a, 0 < jac p q (f a) ∧ jac p q (g a) < 0
  places : ∀ a, joined p q i j (f a) (g a)

theorem extract (hp : Function.Injective p) (active : ∀ a, q a ≠ 0)
    (r : Regular p q) (dir : Directed q i j) :
    Nonempty (Pairs p q i j (cost p q (atlas p q i j))) := by
  obtain ⟨f,g,hf,hg,ne,loc⟩ := pack p q (disjoint p q i j)
  refine ⟨⟨f,g,hf,hg,ne,?_,fun a => ⟨(loc a).1,(loc a).2.1⟩,?_⟩⟩
  · intro a
    obtain ⟨k,l,u⟩ := (loc a).2.2
    exact ⟨((mem r).mp l).2,((mem r).mp u).2⟩
  intro a
  obtain ⟨k,l,u⟩ := (loc a).2.2
  exact link hp active r dir k l u

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteLedger
