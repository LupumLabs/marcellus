import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchTrim

/-! # Group starts by one common comparison array

Here h counts omitted donors, so the receiver is extra. Decrease
each pool to exactly n-1-h members without losing its tested
column. Only the identities of the two adjusted labels, the
omitted set and one integer on the grid enter the count.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchMenu

open Electrostatics Challenge JointWeakDeleteGeneric JointMixedNetwork JointMixedStar
open JointOrderStar JointBatchProbe JointBatchGrid JointBatchTrim JointBatchTune
open JointBatchLimit JointBatchResponse Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m b h : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {x : Space} {T X : Finset Space} {F : Finset (Edge n)} {V : Finset ↥(senders j)}

abbrev Ticket (j : Fin n) := Finset ↥(senders j) × ↥(senders j) × ↥(senders j) × ℤ

def menu (j : Fin n) (b h : ℕ) : Finset (Ticket j) :=
  univ.powersetCard (n-1-h) ×ˢ univ ×ˢ univ ×ˢ grid b n

def target (q : Fin n → ℝ) (j : Fin n) (b : ℕ) (u : Ticket j) :=
  tune q j u.1 u.2.1 u.2.2.1 b u.2.2.2

def budget (n b h : ℕ) := (n-1).choose h * (37 * 4^b * n^3)

theorem count (j : Fin n) (b : ℕ) (hn : h+4 < n) : (menu j b h).card ≤ budget n b h := by
  rw [menu,card_product,card_powersetCard,card_product,card_product,card_univ,
    Fintype.card_coe,JointMixedStar.count,Nat.choose_symm (by omega : h ≤ n-1)]
  unfold budget
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul (Nat.sub_le n 1)
    (Nat.mul_le_mul (Nat.sub_le n 1) (JointBatchGrid.count b (NeZero.pos n)))).trans_eq ?_
  ring

omit [NeZero n] in
theorem seats (q : Fin n → ℝ) (hn : h+4 < n) {u : Ticket j} (hu : u ∈ menu j b h) :
    ∃ I : Finset (Fin n), I.card = h+4 ∧ ∀ i ∉ I, target q j b u i = 0 := by
  have eq := (mem_powersetCard.mp (mem_product.mp hu).1).2
  obtain ⟨bound,zero⟩ := JointBatchTune.support q j u.1 u.2.1 u.2.2.1 b u.2.2.2
  obtain ⟨I,inc,_,num⟩ := exists_subsuperset_card_eq (subset_univ _)
    (show (keep j u.1 u.2.1 u.2.2.1).card ≤ h+4 by omega)
    (by rw [card_univ,Fintype.card_fin]; omega)
  exact ⟨I,num,fun i hi => zero i (fun h => hi (inc h))⟩

def covers (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m b h : ℕ) (x : Space) :=
  ∃ V : Finset ↥(senders j), n ≤ V.card+(h+1) ∧ Seat p q j T F m b x V

theorem shrink (hn : h+4 < n) (ok : covers p q j T F m b h x) :
    ∃ V : Finset ↥(senders j), V.card = n-1-h ∧ Seat p q j T F m b x V := by
  obtain ⟨V,num,i,y,k,w,anchor,a,ha,piv,le,fit⟩ := ok
  obtain ⟨U,hU,sub,card⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr ha)
    (show ({a} : Finset ↥(senders j)).card ≤ n-1-h by rw [card_singleton]; omega) (by omega)
  exact ⟨U,card,i,y,k,w,anchor,a,singleton_subset_iff.mp hU,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (JointBatchResponse.mono p q _ x sub) (by norm_num)) piv,
    fun l hl => le l (sub hl),fit⟩

theorem member (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (hn : h+4 < n) (tx : x ∈ T)
    (ok : covers p q j T F m b h x) :
    ∃ u ∈ menu j b h, x ∈ hits p q (target q j b u) j (bits m b n) T := by
  obtain ⟨V,num,seat⟩ := shrink hn ok
  obtain ⟨l,_,a,_,d,hd,hit⟩ := JointBatchTrim.price r big sub good seat
  exact ⟨(V,l,a,d),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,num⟩,
    mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,hd⟩⟩⟩,mem_filter.mpr ⟨tx,hit⟩⟩

theorem choose (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (hn : h+4 < n) (inc : X ⊆ T) (ne : X.Nonempty)
    (ok : ∀ x ∈ X, covers p q j T F m b h x) :
    ∃ (I : Finset (Fin n)) (Q : Fin n → ℝ), I.card = h+4 ∧ (∀ i ∉ I, Q i = 0) ∧
      X.card ≤ budget n b h * (hits p q Q j (bits m b n) X).card := by
  let B := menu j b h
  let S := fun u => hits p q (target q j b u) j (bits m b n) X
  have cover : X ⊆ B.biUnion S := by
    intro x hx
    obtain ⟨u,hu,hit⟩ := member r big sub good hn (inc hx) (ok _ hx)
    exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hx,(mem_filter.mp hit).2⟩⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨u,hu,_⟩ := mem_biUnion.mp (cover hx)
  obtain ⟨v,hv,mx⟩ := B.exists_max_image (fun i => (S i).card) ⟨u,hu⟩
  obtain ⟨I,num,zero⟩ := seats q hn hv
  exact ⟨I,target q j b v,num,zero,(card_le_card cover).trans
    ((card_biUnion_le_card_mul B S _ mx).trans (Nat.mul_le_mul_right _ (count j b hn)))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchMenu
