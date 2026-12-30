import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCell

/-! # Billing occupied components just once

A single short weak start protects the entire relative small-field
component. The loss depends on both orientations of all old roots in
the component, even if only some of those roots were selected.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCluster

open Electrostatics Challenge Finset
open JointWeakDeleteCell JointWeakDeleteIndex JointWeakDeletePair
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y : Space} {δ τ : ℝ} {T : Finset Space} {i j : Fin n}

def family (p : Fin n → Space) (q : Fin n → ℝ) (δ : ℝ) (T : Finset Space) :=
  T.image (cell p q δ)

def budget (p : Fin n → Space) (q : Fin n → ℝ) (δ : ℝ) (T : Finset Space) :=
  ∑ U : family p q δ T, minority p q U.val

theorem locate (U : family p q δ T) : ∃ x ∈ T, cell p q δ x = U.val :=
  mem_image.mp U.property

theorem recover {U : family p q δ T} (hx : x ∈ U.val) :
    cell p q δ x = U.val := by
  obtain ⟨z,_,hz⟩ := locate U
  rw [← hz] at hx ⊢
  exact (connectedComponentIn_eq hx).symm

theorem separate (p : Fin n → Space) (q : Fin n → ℝ) (δ : ℝ) (T : Finset Space) :
    Pairwise fun U V : family p q δ T => Disjoint U.val V.val :=
  fun _ _ ne => Set.disjoint_left.mpr fun _ hu hv =>
    ne (Subtype.ext ((recover hu).symm.trans (recover hv)))

theorem charge (r : Regular p q) (active : ∃ i, q i ≠ 0) (dp : 0 < δ)
    (roots : ∀ x ∈ T, Equilibrium p q x) :
    T.card ≤ ∑ U : family p q δ T, (part p q U.val).card := by
  rw [cardinal p q (separate p q δ T)]
  apply card_le_card
  intro x hx
  let U : family p q δ T := ⟨_,mem_image_of_mem _ hx⟩
  exact mem_biUnion.mpr ⟨U,mem_univ U,(mem r).mpr
    ⟨self active dp (roots x hx),roots x hx⟩⟩

theorem price (hn : 2 ≤ n) (hp : Function.Injective p) (active : ∃ i, q i ≠ 0)
    (r : Regular p q) (best : Best p q i j) (dp : 0 < δ) (one : δ ≤ 1)
    (tn : 0 ≤ τ) (tol : τ ≤ JointWeakDeleteGuard.cost n δ)
    (starts : ∀ x ∈ T, Equilibrium p q x ∧ x ∈ JointWeak.weak p q τ d ∧ Short p q δ x) :
    T.card ≤ maxCount (n-1) + 2 * budget p q δ T := by
  refine (charge r active dp fun x hx => (starts x hx).1).trans ?_
  apply JointWeakDeleteFamily.weak (d := d) hn hp active r best dp one tn tol
    (separate p q δ T)
  intro U
  obtain ⟨z,hz,e⟩ := locate U
  obtain ⟨root,dim,short⟩ := starts z hz
  exact ⟨z,root,dim,e ▸ protected_cell active dp root short⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCluster
