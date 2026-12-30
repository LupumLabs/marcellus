import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeAssign

/-! # Charge distinct requests to the original pool or to distinct returns

A request realized by a mixed component is charged once, even when
several source donors witnessed it. The realized components missing
from F are covered by the original round fee. Every edge in F that
does not appear this way has no visible coordinate at either start.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeAccount

open Electrostatics Conditioned SignSpread.EventModel JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeletePairs JointWeakDeletePolynomialContact
open JointMixedStar JointMixedNetwork JointMixedMate JointMixedLocus JointMixedRegularTest
open JointMixedMinority JointOrderStar JointOrderScale JointOrderReuse
open JointBridgeRequest JointBridgeSection Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j i : Fin n}
  {T : Finset Space} {F : Finset (Edge n)} {x y : Space} {e : Name n}

def realized (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) (F : Finset (Edge n)) (m : ℕ) :=
  (requests p q j T F m).filter fun e => Paired p q e.1 j e.2.1 e.2.2

def block {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (e : Name n) : Edge n :=
  ⟨e.1,component p q e.1 j e.2.1⟩

def taken (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) (F : Finset (Edge n)) (m : ℕ) :=
  (realized p q j T F m).image (block p q j)

theorem linked (he : e ∈ realized p q j T F m) : Link p q e.1 j e.2.1 e.2.2 := by
  obtain ⟨mem,ok|bad⟩ := mem_filter.mp he
  · exact ok
  exact ((mem_filter.mp mem).2.2.1.not_ge bad.2.2.1.le).elim

theorem included (r : Ready p q) (big : Hub q j) :
    taken p q j T F m ⊆ pool p q j T := by
  intro u hu
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  have h := (mem_filter.mp ha).1
  obtain ⟨i,roots⟩ := mem_product.mp (mem_filter.mp h).1
  obtain ⟨pos,neg⟩ := mem_product.mp roots
  exact JointMixedNetwork.member.mpr ⟨i,(JointMixedMinority.member r (direct big h)).mpr
    ⟨_,pos,_,neg,linked ha,rfl⟩⟩

theorem unique (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) :
    Set.InjOn (block p q j) (realized p q j T F m) := by
  rintro ⟨a,x,y⟩ ha ⟨b,z,w⟩ hb eq
  have id : a = b := congrArg Sigma.fst eq
  subst b
  have same : component p q a j x = component p q a j z :=
    congrArg (fun e : Edge n => e.2) eq
  have l := linked ha
  have v := linked hb
  have hi := (mem_filter.mp ha).1
  have hz : ((0:ℝ),z) ∈ component p q a j x := same.symm ▸ seated v.1 _ _
  have diff : z ≠ y := fun e => l.2.2.2.1.not_ge (e ▸ v.2.2.1.le)
  have e : z = x := (JointMixedComponent.singleton r (direct big hi) l hz).resolve_right diff
  subst z
  exact once r big sub good hi (mem_filter.mp hb).1 rfl (z := x)
    (mem_insert_self ..) (mem_insert_self ..)

theorem exact_count (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) :
    (taken p q j T F m).card + (missed p q j T F m).card =
      (requests p q j T F m).card := by
  unfold taken
  rw [card_image_iff.mpr (unique r big sub good)]
  exact card_filter_add_card_filter_not ..

theorem price (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) :
    F.card + (missed p q j T F m).card + (taken p q j T F m \ F).card =
      (requests p q j T F m).card + (F \ taken p q j T F m).card ∧
    (taken p q j T F m \ F).card ≤ (pool p q j T \ F).card := by
  have eq := exact_count r big sub good
  have a := card_sdiff_add_card_inter F (taken p q j T F m)
  have b := card_sdiff_add_card_inter (taken p q j T F m) F
  rw [inter_comm] at b
  exact ⟨by omega,card_le_card (sdiff_subset_sdiff (included r big) Subset.rfl)⟩

theorem self (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (hi : i ∈ users p q j T F x y) {k : Axis} (v : Visible p q (merge q i j) k m x) :
    asks p q j T F m i x y := by
  obtain ⟨mem,eq⟩ := mem_filter.mp hi
  have pair := (used r big sub mem).1
  have off := (ends r (JointOrderSides.direction big sub mem) pair).1.1
  have sp := slope_pos ⟨i,r.prepared.active i⟩ off
  have nz := abs_pos.mp ((mul_pos (pos _) (pow_pos sp 3)).trans_le v)
  exact ⟨i,hi,k,v,v,mul_self_pos.mpr nz⟩

theorem invisible (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    {a : Edge n} (ha : a ∈ F \ taken p q j T F m) :
    ∀ x ∈ starts T a.2, ∀ k, ¬Visible p q (merge q a.1 j) k m x := by
  obtain ⟨mem,no⟩ := mem_sdiff.mp ha
  obtain ⟨dir,mix⟩ := JointMixedNetwork.member.mp (sub mem)
  have d : Directed q a.1 j := ⟨(mem_erase.mp dir).1,big _⟩
  obtain ⟨u,tu,v,tv,ln,e⟩ := (JointMixedMinority.member r d).mp mix
  have user : a.1 ∈ users p q j T F u v := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨a,mem_filter.mpr ⟨mem,?_⟩,rfl⟩,
      JointMixedMate.eq r d (Or.inl ln)⟩
    exact mem_filter.mpr ⟨tu,e.symm ▸ seated ln.1 _ _⟩
  intro x hx k seen
  have hit := (mem_filter.mp hx).2
  rw [e] at hit
  apply no
  refine mem_image.mpr ⟨(a.1,u,v),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨dir,mem_product.mpr ⟨tu,tv⟩⟩,ln.2.2.1,ln.2.2.2.1,?_⟩,Or.inl ln⟩,?_⟩
  · rcases JointMixedComponent.singleton r d ln hit with rfl|rfl
    · exact Or.inl (self r big sub user seen)
    rw [JointOrderReuse.reverse r big sub] at user
    exact Or.inr (self r big sub user seen)
  exact Sigma.ext rfl (heq_of_eq e.symm)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeAccount
