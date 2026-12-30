import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTrim

/-! # Opposite roots on the original short weak sample

Each pair uses two of the selected observations. Neither endpoint
can occur in any other pair. The starts may be chosen after observing
the entire configuration and need not exhaust the old equilibria.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMatching

open Electrostatics Challenge Finset
open JointWeakDeleteCell JointWeakDeleteIndex JointWeakDeleteCluster JointWeakDeletePairs
open JointWeakDeletePair JointWeakDeleteChange JointWeakDeleteTrim
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {δ τ : ℝ} {T : Finset Space} {i j : Fin n}

structure Matching (p : Fin n → Space) (q : Fin n → ℝ) (δ : ℝ) (T : Finset Space) (k : ℕ) where
  f : Fin k → Space
  g : Fin k → Space
  left : Function.Injective f
  right : Function.Injective g
  apart : ∀ i j, f i ≠ g j
  selected : ∀ i, f i ∈ T ∧ g i ∈ T
  roots : ∀ i, Equilibrium p q (f i) ∧ Equilibrium p q (g i)
  signs : ∀ i, 0 < jac p q (f i) ∧ jac p q (g i) < 0
  same : ∀ i, g i ∈ cell p q δ (f i)
  singular : ∀ i, Critical p q δ (f i)

theorem restrict (r : Regular p q) (sub : T ⊆ captured p q δ T) :
    ∃ k, Nonempty (Matching p q δ T k) ∧
      budget p q δ T + T.card ≤ k + (captured p q δ T).card := by
  obtain ⟨f,g,hf,hg,ne,loc⟩ := pack p q δ T
  have paid (i : Row p q δ T) : f i ∈ captured p q δ T ∧ g i ∈ captured p q δ T :=
    ⟨mem_biUnion.mpr ⟨i.1,mem_univ _,(loc i).1⟩,
      mem_biUnion.mpr ⟨i.1,mem_univ _,(loc i).2.2.1⟩⟩
  obtain ⟨I,keep,inside⟩ := prune hf hg ne sub paid
  rw [size] at keep
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let a : Fin I.card → Row p q δ T := fun i => (e i).val
  have inj : Function.Injective a := Subtype.val_injective.comp e.injective
  have l (i) := (mem r).mp (loc (a i)).1
  have u (i) := (mem r).mp (loc (a i)).2.2.1
  have both (i) : f (a i) ∈ cell p q δ (f (a i)) ∧ g (a i) ∈ cell p q δ (f (a i)) := by
    rw [recover (l i).1]
    exact ⟨(l i).1,(u i).1⟩
  refine ⟨I.card,⟨{
    f := f ∘ a
    g := g ∘ a
    left := hf.comp inj
    right := hg.comp inj
    apart := fun i j => ne (a i) (a j)
    selected := fun i => inside _ (e i).property
    roots := fun i => ⟨(l i).2,(u i).2⟩
    signs := fun i => ⟨(loc (a i)).2.1,(loc (a i)).2.2.2⟩
    same := fun i => (both i).2
    singular := fun i => change r (both i).1 (both i).2
      (loc (a i)).2.1 (loc (a i)).2.2.2
  }⟩,keep⟩

theorem lower (hn : 2 ≤ n) (hp : Function.Injective p) (active : ∀ i, q i ≠ 0)
    (r : Regular p q) (best : Best p q i j) (dp : 0 < δ) (one : δ ≤ 1)
    (tn : 0 ≤ τ) (tol : τ ≤ JointWeakDeleteGuard.cost n δ)
    (starts : ∀ x ∈ T, Equilibrium p q x ∧ x ∈ JointWeak.weak p q τ d ∧ Short p q δ x) :
    ∃ k, Nonempty (Matching p q δ T k) ∧
      2*T.card ≤ maxCount n + maxCount (n-1) + 2*k := by
  obtain ⟨k,hit,keep⟩ := restrict r (JointWeakDeleteTrim.subset r ⟨0,active 0⟩ dp
    fun x hx => (starts x hx).1)
  obtain ⟨l,u⟩ := counts hn hp active r best dp one tn tol starts
  exact ⟨k,hit,by omega⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMatching
