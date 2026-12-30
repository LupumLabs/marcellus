import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPair

/-! # Disjoint physical pairs restricted to a fixed original set

Each endpoint is a distinct original root. A pair must lie in one
connected compact subset of the actual moving zero set. Different
pairs need not use disjoint subsets. Deleting an original label
can spoil at most one pair for the specified donor.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPacking

open Electrostatics Challenge SignSpread Graph Set Filter Topology
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSpine
open JointWeakDeleteGeneric JointWeakDeleteInventory JointWeakDeleteSafe
open JointWeakDeletePolynomialContact JointMixedReached JointWeakDeletePairs
open JointWeakDeleteContact JointMixedThrough JointWeakDeletePolynomialStep
open JointMixedStar JointWeakDeleteIndex
open JointMixedReplacement
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {S T : Finset Space}

structure Bundle (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n)
    (T : Finset Space) (k : ℕ) where
  pos : Fin k → Space
  neg : Fin k → Space
  left : Function.Injective pos
  right : Function.Injective neg
  link : ∀ a, Link p q i j (pos a) (neg a)
  keep : ∀ a, pos a ∈ T ∧ neg a ∈ T

def count (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (T : Finset Space) :=
  Nat.findGreatest (fun k => Nonempty (Bundle p q i j T k)) T.card

theorem maximum (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (T : Finset Space) :
    Nonempty (Bundle p q i j T (count p q i j T)) := by
  have base : Nonempty (Bundle p q i j T 0) :=
    ⟨⟨Fin.elim0,Fin.elim0,fun {a} => Fin.elim0 a,fun {a} => Fin.elim0 a,
      fun a => Fin.elim0 a,fun a => Fin.elim0 a⟩⟩
  exact Nat.findGreatest_spec (P := fun k => Nonempty (Bundle p q i j T k)) (Nat.zero_le _) base

theorem below (b : Bundle p q i j T k) : k ≤ count p q i j T := by
  apply Nat.le_findGreatest _ (show Nonempty (Bundle p q i j T k) from ⟨b⟩)
  let f : Fin k → T := fun a => ⟨b.pos a,(b.keep a).1⟩
  have inj : Function.Injective f := fun _ _ e => b.left (congrArg Subtype.val e)
  simpa using Fintype.card_le_of_injective f inj

theorem cover (b : Bundle p q i j T k)
    (hit : ∀ a, b.pos a ∈ S ∨ b.neg a ∈ S) : k ≤ S.card := by
  let f : Fin k → S := fun a => if ha : b.pos a ∈ S then ⟨_,ha⟩ else
    ⟨_,(hit a).resolve_left ha⟩
  have apart (a c) : b.pos a ≠ b.neg c := fun eq =>
    (b.link c).2.2.2.1.not_ge (eq ▸ (b.link a).2.2.1.le)
  have inj : Function.Injective f := by
    intro a c eq
    have same := congrArg Subtype.val eq
    unfold f at same
    split_ifs at same
    · exact b.left same
    · exact (apart a c same).elim
    · exact (apart c a same.symm).elim
    exact b.right same
  simpa using Fintype.card_le_of_injective f inj

theorem restrict (b : Bundle p q i j S k) (T : Finset Space) :
    k ≤ count p q i j T + (S \ T).card := by
  let A := Finset.univ.filter fun a => b.pos a ∈ T ∧ b.neg a ∈ T
  let B := Finset.univ \ A
  have trim (V : Finset (Fin k)) {U : Finset Space}
      (ok : ∀ a ∈ V, b.pos a ∈ U ∧ b.neg a ∈ U) :
      ∃ c : Bundle p q i j U V.card, ∀ l,
        c.pos l = b.pos (V.equivFin.symm l) ∧ c.neg l = b.neg (V.equivFin.symm l) := by
    let f : Fin V.card → Fin k := fun l => (V.equivFin.symm l).val
    have inj : Function.Injective f := Subtype.val_injective.comp V.equivFin.symm.injective
    exact ⟨⟨_,_,b.left.comp inj,b.right.comp inj,fun l => b.link (f l),
      fun l => ok _ (V.equivFin.symm l).property⟩,fun _ => ⟨rfl,rfl⟩⟩
  obtain ⟨h,_⟩ := trim A (U := T) (fun _ ha => (Finset.mem_filter.mp ha).2)
  obtain ⟨g,eq⟩ := trim B (U := S) (fun a _ => b.keep a)
  have low : B.card ≤ (S \ T).card := by
    have no (a) : ¬ (g.pos a ∈ T ∧ g.neg a ∈ T) := by
      rw [(eq a).1,(eq a).2]
      exact fun yes => (Finset.mem_sdiff.mp (B.equivFin.symm a).property).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩)
    apply cover g
    intro a
    by_cases h : g.pos a ∈ T
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨(g.keep a).2,fun y => no a ⟨h,y⟩⟩)
    exact Or.inl (Finset.mem_sdiff.mpr ⟨(g.keep a).1,h⟩)
  have size : B.card + A.card = k := by
    simpa [B] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
  have high := below h
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPacking
