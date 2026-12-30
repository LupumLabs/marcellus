import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderRim
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleStarTarget

/-! # Charge every donor at every exceptional start

Allow the same donor twice in the comparison. For distinct donors
use their common chamber. Even charging all n donors for a single
extremal root costs O(n^4 (m+1)^3) at m bits.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderStar

open Electrostatics SignSpread.EventModel JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointMixedMinority JointMixedStar JointMixedNetwork
open JointOrderPhysical JointOrderRim Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i l j : Fin n}
  {T : Finset Space} {F G : Finset (Edge n)} {x : Space}

abbrev Index (j : Fin n) := ↥(senders j) × ↥(senders j) × Axis × Bool

def test (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (m : ℕ) (u : Index j) :=
  rim p q (merge q u.1.val j) (merge q u.2.1.val j) u.2.2.1 m T u.2.2.2

def bad (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space) (m : ℕ) :=
  univ.biUnion (test p q j T m)

def Good (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space) (m : ℕ)
    (F : Finset (Edge n)) :=
  ∀ e ∈ F, ∀ x ∈ starts T e.2, x ∉ bad p q j T m

def trim (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space) (m : ℕ)
    (F : Finset (Edge n)) :=
  F.filter fun e => ∀ x ∈ starts T e.2, x ∉ bad p q j T m

theorem misses (out : x ∉ bad p q j T m) (hi : i ∈ senders j) (hl : l ∈ senders j) (k : Axis) :
    ∀ s, x ∉ rim p q (merge q i j) (merge q l j) k m T s :=
  fun s h => out (mem_biUnion.mpr ⟨(⟨i,hi⟩,⟨l,hl⟩,k,s),mem_univ _,h⟩)

theorem Good.restrict (h : Good p q j T m F) (sub : G ⊆ F) : Good p q j T m G :=
  fun e he => h e (sub he)

theorem Good.start (h : Good p q j T m F) (hi : i ∈ donors T x F) : x ∈ T ∧ x ∉ bad p q j T m := by
  obtain ⟨e,he,_⟩ := mem_image.mp hi
  obtain ⟨mem,hit⟩ := mem_filter.mp he
  exact ⟨(mem_filter.mp hit).1,h _ mem _ hit⟩

theorem clean (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space) (m : ℕ)
    (F : Finset (Edge n)) : Good p q j T m (trim p q j T m F) :=
  fun _ h => (mem_filter.mp h).2

theorem cost :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n},
      Ready p q → Hub q j → ∀ (T : Finset Space) (m : ℕ),
      (bad p q j T m).card ≤ K*n^3*(m+1)^3 := by
  obtain ⟨K,h⟩ := JointOrderRim.cost
  refine ⟨6*K,?_⟩
  intro n _ p q j r big T m
  have live' (i : ↥(senders j)) := live r
    (show Directed q i.val j from ⟨(mem_erase.mp i.property).1,big i.val⟩)
  have cap (u : Index j) (_ : u ∈ univ) : (test p q j T m u).card ≤ K*n*(m+1)^3 :=
    h ⟨j,r.prepared.active j⟩ (live' _) (live' _) _ _ _ _
  refine (card_biUnion_le_card_mul univ _ _ cap).trans ?_
  rw [card_univ]
  simp only [Index,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Axis,
    Fintype.card_fin,JointMixedStar.count]
  calc
    _ ≤ n * (n * (3*2)) * (K*n*(m+1)^3) := by gcongr <;> omega
    _ = _ := by ring

theorem all_edges (inc : F ⊆ pool p q j T) (m : ℕ) :
    (F \ trim p q j T m F).card ≤ (bad p q j T m).card * n := by
  let D x := F.filter (atRoot T x)
  have cover : F \ trim p q j T m F ⊆ (bad p q j T m).biUnion D := by
    intro e he
    obtain ⟨mem,miss⟩ := mem_sdiff.mp he
    have : ∃ x ∈ starts T e.2, x ∈ bad p q j T m := by
      by_contra! no
      exact miss (mem_filter.mpr ⟨mem,no⟩)
    obtain ⟨x,hx,out⟩ := this
    exact mem_biUnion.mpr ⟨x,out,mem_filter.mpr ⟨mem,hx⟩⟩
  refine (card_le_card cover).trans (card_biUnion_le_card_mul _ _ n fun x _ => ?_)
  rw [show D x = F.filter (atRoot T x) from rfl,← distinct inc]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem price (H : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {j : Fin n} {T : Finset Space} {F : Finset (Edge n)},
      Ready p q → Hub q j → F ⊆ pool p q j T →
      (F \ trim p q j T (H*n^17) F).card ≤ K*n^55 := by
  obtain ⟨K,h⟩ := cost
  refine ⟨K*(H+1)^3,?_⟩
  intro n _ p q j T F r big sub
  have le : H*n^17 + 1 ≤ (H+1)*n^17 := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_left (pow_pos (NeZero.pos n) _) _
  refine (all_edges sub _).trans
    ((Nat.mul_le_mul_right _ ((h r big T _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)))).trans_eq ?_)
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderStar
