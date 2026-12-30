import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleIdentity
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceTarget

/-! # One cycle packing per donor on the same star

The joins refer to the complete signed inventories. Restrict only
the edges whose incidences are to be charged, after the prescribed
rounds. No claim is made that this restriction is itself closed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleStar

open JointWeakDeleteGeneric JointWeakDeleteTips JointMixedStar JointMixedNetwork
open JointCycleJoin JointCycleComponent JointCycleLargest JointSliceExcess Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m L : ℕ} [NeZero m] {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
  {j : Fin (m+1)} {r : Ready p q} {big : Hub q j}
  {T : Finset Space} {F G : Finset (Edge (m+1))}

omit [NeZero m] in
def direct (big : Hub q j) (i : ↥(senders j)) : Directed q i.val j :=
  ⟨(mem_erase.mp i.property).1,big _⟩

abbrev Books (r : Ready p q) (big : Hub q j) (L : ℕ) :=
  (i : ↥(senders j)) → Book r (direct big i) L

def books (r : Ready p q) (big : Hub q j) (L : ℕ) : Books r big L :=
  fun i => Classical.choice (exists_book r (direct big i) L)

def loss (B : Books r big L) := ∑ i, (B i).discarded.card

def occurs (B : Books r big L) (e : Edge (m+1)) : Prop :=
  ∃ hi : e.1 ∈ senders j, ∃ a ∈ (B ⟨e.1,hi⟩).edges, edge r (direct big ⟨e.1,hi⟩) a = e.2

def packed (B : Books r big L) (F : Finset (Edge (m+1))) := F.filter (occurs B)

theorem packed_sub (B : Books r big L) (F) : packed B F ⊆ F := filter_subset ..

theorem charge (B : Books r big L) (inc : F ⊆ pool p q j T) :
    (F \ packed B F).card ≤ loss B := by
  let D (i : ↥(senders j)) := (B i).discarded.image
    (fun a => (⟨i.val,edge r (direct big i) a⟩ : Edge (m+1)))
  have cover : F \ packed B F ⊆ univ.biUnion D := by
    intro e he
    obtain ⟨inF,miss⟩ := mem_sdiff.mp he
    obtain ⟨hi,hm⟩ := JointMixedNetwork.member.mp (inc inF)
    let i : ↥(senders j) := ⟨e.1,hi⟩
    obtain ⟨a,eq⟩ := covered r (direct big i) hm
    have out : a ∈ (B i).discarded :=
      mem_sdiff.mpr ⟨mem_univ _,fun h => miss (mem_filter.mpr ⟨inF,hi,a,h,eq⟩)⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨a,out,by rw [eq]⟩⟩
  exact (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

theorem cost (H a : ℕ) :
    ∃ K : ℕ, ∀ {m : ℕ} [NeZero m] {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
      {j : Fin (m+1)} {r : Ready p q} {big : Hub q j} (B : Books r big (H*(m+1)^a)),
      loss B ≤ K*(m+1)^(9+6*a) := by
  obtain ⟨K,h⟩ := exceptions H a
  refine ⟨K,?_⟩
  intro m _ p q j r big B
  apply (Finset.sum_le_sum (s := univ) (g := fun _ => K*(m+1)^(8+6*a))
    (fun i _ => h (B i).largest)).trans
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_coe,JointMixedStar.count]
  refine (Nat.mul_le_mul_right _ (Nat.sub_le (m+1) 1)).trans_eq ?_
  rw [mul_left_comm,← pow_succ',show 8+6*a+1 = 9+6*a by omega]

omit [NeZero m] in
theorem restrict (r : Ready p q) (big : Hub q j) (inc : F ⊆ pool p q j T) (le : G ⊆ F) :
    excess T F ≤ excess T G + 2*(F \ G).card := by
  have h : ∑ x ∈ T, ((donors T x F).card - 3 + (donors T x G).card) ≤
      ∑ x ∈ T, ((donors T x G).card - 3 + (donors T x F).card) := by
    refine sum_le_sum fun x _ => ?_
    have small : (donors T x G).card ≤ (donors T x F).card :=
      card_le_card (image_mono _ (filter_subset_filter _ le))
    omega
  rw [sum_add_distrib,sum_add_distrib,← JointMixedReuse.double r big (le.trans inc),
    ← JointMixedReuse.double r big inc] at h
  rw [card_sdiff_of_subset le]
  unfold excess
  have := card_le_card le
  omega

theorem compare (B : Books r big L) (inc : F ⊆ pool p q j T) :
    excess T F ≤ excess T (packed B F) + 2*loss B :=
  (restrict r big inc (packed_sub B F)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (charge B inc)) _)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleStar
