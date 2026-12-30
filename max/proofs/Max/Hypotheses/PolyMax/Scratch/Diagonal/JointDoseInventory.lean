import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeAccount

/-! # All overshoots for one target use one shortened array

Keep the actual ordered root pair just once across anchors, axes
and comparison ends. Count the distinct retained starts, with a
canonical injection into the same shortened inventory.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseInventory

open Electrostatics Challenge JointWeakDeleteGeneric JointWeakDeleteTips
open JointMixedStar JointMixedNetwork JointMixedMinority JointMixedMate JointOrderStar
open JointBridgeEnd JointBridgeRequest Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j l : Fin n}
  {T : Finset Space} {F : Finset (Edge n)} {x y : Space} {e : Name n}

def slice {n : ℕ} (S : Finset (Name n)) (l : Fin n) := S.filter fun e => e.1 = l

def labels {n : ℕ} (S : Finset (Name n)) (l : Fin n) :=
  (slice S l).biUnion endsOf

def saved (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) (l : Fin n) :=
  labels (missed p q j T F m) l

omit [NeZero n] in
theorem mem {S : Finset (Name n)} :
    x ∈ labels S l ↔ ∃ e ∈ S, e.1 = l ∧ x ∈ endsOf e := by
  simp only [labels,slice,mem_biUnion,mem_filter,and_assoc]

theorem subset {S : Finset (Name n)} (inc : S ⊆ requests p q j T F m) (l : Fin n) :
    labels S l ⊆ T := by
  intro z hz
  obtain ⟨e,he,_,a⟩ := mem.mp hz
  obtain ⟨u,v⟩ := mem_product.mp (mem_product.mp (mem_filter.mp (inc he)).1).2
  rcases mem_insert.mp a with rfl|b
  · exact u
  exact (mem_singleton.mp b).symm ▸ v

theorem card {S : Finset (Name n)} (r : Ready p q) (big : Hub q j)
    (sub : F ⊆ pool p q j T) (good : Good p q j T m F)
    (inc : S ⊆ requests p q j T F m) (l : Fin n) :
    (labels S l).card = 2*(slice S l).card := by
  have disj : Set.PairwiseDisjoint (↑(slice S l) : Set (Name n)) (endsOf (n := n)) := by
    intro a ha b hb ne
    obtain ⟨u,ea⟩ := mem_filter.mp ha
    obtain ⟨v,eb⟩ := mem_filter.mp hb
    exact disjoint_left.mpr fun _ f g =>
      ne (once r big sub good (inc u) (inc v) (ea.trans eb.symm) f g)
  have two : ∀ a ∈ slice S l, (endsOf a).card = 2 := by
    intro a ha
    obtain ⟨_,pos,neg,_⟩ := mem_filter.mp (inc (mem_filter.mp ha).1)
    exact card_pair (fun e => neg.not_ge (e ▸ pos.le))
  rw [labels,card_biUnion disj,sum_congr rfl two,sum_const,smul_eq_mul,mul_comm]

theorem kept (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) (l : Fin n) :
    saved p q j T F m l ⊆ T :=
  subset (filter_subset ..) l

theorem exact_count (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (l : Fin n) :
    (saved p q j T F m l).card = 2*(slice (missed p q j T F m) l).card :=
  card r big sub good (filter_subset ..) l

theorem reach (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (hx : x ∈ saved p q j T F m l) :
    ∃! z, Through p q l j x z := by
  obtain ⟨a,ha,rfl,h⟩ := mem.mp hx
  obtain ⟨z,w,_,u,v⟩ := returned r big sub good ha
  have d := direct big (mem_filter.mp ha).1
  rcases mem_insert.mp h with rfl|b
  · exact ⟨_,u,fun _ g => g.unique r d u⟩
  rw [mem_singleton.mp b]
  exact ⟨_,v,fun _ g => g.unique r d v⟩

theorem injection {a : ℕ} {P : Fin (a+1) → Space} {Q : Fin (a+1) → ℝ}
    {b i : Fin (a+1)} {G : Finset (Edge (a+1))}
    (r : Ready P Q) (big : Hub Q b) (sub : G ⊆ pool P Q b T)
    (good : Good P Q b T m G) (d : Directed Q i b) :
    ∃ f : ↥(saved P Q b T G m i) → JointCycleEnds.finalRoots P Q i b,
      Function.Injective f ∧ ∀ x z, Through P Q i b x.val z ↔ z = (f x).val := by
  choose f path using fun x : ↥(saved P Q b T G m i) => (reach r big sub good x.property).exists
  refine ⟨fun x => ⟨f x,reduced_root r d (path x)⟩,?_,?_⟩
  · intro x y eq
    have e : f x = f y := congrArg Subtype.val eq
    exact Subtype.ext ((path x).once r d (e.symm ▸ path y))
  intro x z
  exact ⟨fun u => u.unique r d (path x),fun e => e.symm ▸ path x⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseInventory
