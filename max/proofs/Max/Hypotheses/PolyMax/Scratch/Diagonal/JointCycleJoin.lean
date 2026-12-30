import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleLargest
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleOrder

/-! # The two root identities at each join

A slot names an actual directed component. The incoming tip at its
join is the negative end of that component. The outgoing tip is the
positive end of the next component. They are different roots of
the same endpoint field. Each is used just once in this transfer.
The path inside the small-field cell is only a spatial path.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleJoin

open Electrostatics Conditioned JointWeakDeleteGeneric JointWeakDeleteTips
open JointCycleEnds JointCyclePairing JointCycleFlux JointCycleComponent JointCycleCover
open JointCycleLargest JointCycleOrder Finset Set
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m L : ℕ} [NeZero m] {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
  {i j : Fin (m+1)} {r : Ready p q} {d : Directed q i j}

structure Book (r : Ready p q) (d : Directed q i j) (L : ℕ) where
  pairing : Matching r d
  edges : Finset (Plus p q i j)
  largest : Largest pairing L edges
  succ : Equiv.Perm ↥edges
  short : Short (fun a => start L a.val) (fun a => stop pairing L a.val) succ

theorem arrange (M : Matching r d) {G} (ok : Largest M L G) :
    ∃ B : Book r d L, B.pairing = M ∧ B.edges = G := by
  obtain ⟨f,h⟩ := normalize (fun a : ↥G => start L a.val) (fun a => stop M L a.val) ok.1
  exact ⟨⟨M,G,ok,f,h⟩,rfl,rfl⟩

theorem exists_book (r : Ready p q) (d : Directed q i j) (L : ℕ) : Nonempty (Book r d L) := by
  obtain ⟨M⟩ := exists_matching r d
  obtain ⟨G,ok⟩ := exists_largest M L
  exact ⟨(arrange M ok).choose⟩

def Together {n : ℕ} [NeZero n] (P : Fin n → Space) (Q : Fin n → ℝ) (L : ℕ) (x y : Space) :=
  x ≠ y ∧ cell P Q L x = cell P Q L y ∧ JoinedIn (smallField P Q ((2:ℝ)^L)⁻¹) x y

theorem together {n : ℕ} [NeZero n] {P : Fin n → Space} {Q : Fin n → ℝ} {x y : Space}
    (act : ∃ k, Q k ≠ 0) (hx : Equilibrium P Q x) (hy : Equilibrium P Q y)
    (ne : x ≠ y) (same : cell P Q L x = cell P Q L y) : Together P Q L x y := by
  have mem {z} (hz : Equilibrium P Q z) : z ∈ cell P Q L z :=
    mem_connectedComponentIn (Resolution.Barrier.root_mem act hz (by positivity))
  have op : IsOpen (cell P Q L x) := (JointGlobalBalance.open_field P Q _).connectedComponentIn
  have cc : IsConnected (cell P Q L x) := ⟨⟨_,mem hx⟩,isPreconnected_connectedComponentIn⟩
  have path := (op.isConnected_iff_isPathConnected.mp cc).joinedIn x (mem hx) y (same.symm ▸ mem hy)
  exact ⟨ne,same,path.mono (connectedComponentIn_subset ..)⟩

namespace Book

variable (B : Book r d L)

abbrev Slot := ↥B.edges

def origin (a : B.Slot) := a.val.val
def incoming (a : B.Slot) := (B.pairing.partner a.val).val
def outgoing (a : B.Slot) := B.origin (B.succ a)
def block (a : B.Slot) := edge r d a.val

theorem negative (a : B.Slot) : sign (B.incoming a) < 0 := (B.pairing.partner a.val).property
theorem positive (a : B.Slot) : 0 < sign (B.origin a) := a.val.property
theorem different (a b : B.Slot) : B.incoming a ≠ B.origin b := by
  intro eq
  exact (B.negative a).not_ge (eq.symm ▸ (B.positive b).le)

theorem incoming_once : Function.Injective B.incoming :=
  fun _ _ h => Subtype.ext (B.pairing.partner.injective (Subtype.ext h))

theorem origin_once : Function.Injective B.origin := fun _ _ h => Subtype.ext (Subtype.ext h)

theorem outgoing_once : Function.Injective B.outgoing :=
  fun _ _ h => B.succ.injective (B.origin_once h)

theorem block_once : Function.Injective B.block :=
  fun _ _ h => Subtype.ext (JointCycleComponent.injective r d h)

theorem meet (a : B.Slot) :
    (point r d (B.incoming a)).val ∈ B.block a ∧
    (point r d (B.outgoing a)).val ∈ B.block (B.succ a) ∧
    label L (B.incoming a) = label L (B.outgoing a) :=
  ⟨last B.pairing a.val,first r d _,(B.short.runs a).symm⟩

theorem roots (a : B.Slot) :
    (∃ x y : old p q, B.incoming a = .inl x ∧ B.outgoing a = .inl y ∧
      Together p q L x.val y.val) ∨
    (∃ x y : finalRoots p q i j, B.incoming a = .inr (.inl x) ∧
      B.outgoing a = .inr (.inl y) ∧
      Together (reduced p q i j).1 (reduced p q i j).2 L x.val y.val) := by
  have eq := (B.meet a).2.2
  have ne : B.incoming a ≠ B.outgoing a := B.different _ _
  generalize B.incoming a = e, B.outgoing a = f at eq ne ⊢
  rcases e with x|x|x <;> rcases f with y|y|y <;> simp only [label,Option.some.injEq,
    Prod.mk.injEq,true_and,Bool.true_eq_false,Bool.false_eq_true,false_and,reduceCtorEq] at eq
      <;> try contradiction
  · exact .inl ⟨x,y,rfl,rfl,together ⟨i,r.prepared.active i⟩ (((before r).zeros _).mp x.property)
      (((before r).zeros _).mp y.property) (fun h => ne (congrArg Sum.inl (Subtype.ext h))) eq⟩
  · have h := after r d
    exact .inr ⟨x,y,rfl,rfl,together ⟨Classical.arbitrary _,h.active _⟩
      ((h.zeros _).mp x.property) ((h.zeros _).mp y.property)
      (fun e => ne (congrArg Sum.inr (congrArg Sum.inl (Subtype.ext e)))) eq⟩

end Book
end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleJoin
