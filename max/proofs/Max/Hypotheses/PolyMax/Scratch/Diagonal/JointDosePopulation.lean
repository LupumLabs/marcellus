import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseMargin
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseTarget

/-! # Two-sided population bounds for any one donor

Test demand and capacity on the anchor component only. The lower
and upper counts differ only on requests inside the relative margin.
A comparison from either end protects both original starts.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDosePopulation

open Electrostatics Challenge JointWeakDeleteGeneric JointWeakDeleteTips
open JointMixedStar JointMixedNetwork JointMixedMinority JointMixedMate JointOrderStar
open JointBridgeEnd JointBridgeRequest Finset
open JointDoseInventory JointCycleEnds JointCyclePairing JointCycleInventory
open JointOrderReuse JointBridgeSection JointDoseForce JointDoseMargin
open SignSpread.EventModel JointMixedLocus
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j l : Fin n}
  {T : Finset Space} {F : Finset (Edge n)} {x y : Space} {e : Name n}

abbrev Test (n : ℕ) := Fin n → Fin n → Space → Axis → Prop

def sees (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) (test : Test n) (l : Fin n) (x y : Space) :=
  ∃ i ∈ users p q j T F x y, ∃ k, Agree p q i l j x k m ∧ test i l x k

def selected (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) (test : Test n) :=
  (requests p q j T F m).filter fun e =>
    sees p q j T F m test e.1 e.2.1 e.2.2 ∨ sees p q j T F m test e.1 e.2.2 e.2.1

def certain (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) :=
  selected p q j T F m fun i l x k => Crosses p q i l j x k

def possible (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) :=
  selected p q j T F m fun i l x k => ¬Enough p q i l j x k

theorem lower (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) :
    certain p q j T F m ⊆ missed p q j T F m := by
  intro a ha
  obtain ⟨req,hit⟩ := mem_filter.mp ha
  have no {u v} (h : sees p q j T F m
      (fun i l x k => Crosses p q i l j x k) a.1 u v) :
      ¬Paired p q a.1 j u v := by
    obtain ⟨i,hi,k,same,cross⟩ := h
    obtain ⟨mem,rfl⟩ := mem_filter.mp hi
    obtain ⟨tx,out⟩ := good.start mem
    exact (over r (JointOrderSides.direction big sub mem) (direct big req)
      (used r big sub mem).1 tx out same cross).1
  exact mem_filter.mpr ⟨req,fun h => hit.elim (fun u => no u h)
    (fun v => no v (JointMixedMate.reverse h))⟩

theorem upper (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) :
    missed p q j T F m ⊆ possible p q j T F m := by
  intro a ha
  obtain ⟨req,no⟩ := mem_filter.mp ha
  have check {u v} (h : asks p q j T F m a.1 u v) (absent : ¬Paired p q a.1 j u v) :
      sees p q j T F m (fun i l x k => ¬Enough p q i l j x k) a.1 u v := by
    obtain ⟨i,hi,k,same⟩ := h
    refine ⟨i,hi,k,same,fun small => absent ?_⟩
    obtain ⟨mem,rfl⟩ := mem_filter.mp hi
    obtain ⟨tx,out⟩ := good.start mem
    exact under r (JointOrderSides.direction big sub mem) (direct big req)
      (used r big sub mem).1 tx out same small
  exact mem_filter.mpr ⟨req,(mem_filter.mp req).2.2.2.imp (fun h => check h no)
    (fun h => check h (fun p => no (JointMixedMate.reverse p)))⟩

def count (S : Finset (Name n)) (l : Fin n) := (JointDoseInventory.slice S l).card

theorem bounds (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (l : Fin n) :
    2*count (certain p q j T F m) l ≤ (saved p q j T F m l).card ∧
      (saved p q j T F m l).card ≤ 2*count (possible p q j T F m) l := by
  rw [exact_count r big sub good]
  exact ⟨Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (lower r big sub good))),
    Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (upper r big sub good)))⟩

theorem deficit (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (l : Fin n) (B : ℕ) :
    T.card - 2*count (possible p q j T F m) l - 2*B ≤
      T.card - (saved p q j T F m l).card - 2*B ∧
    T.card - (saved p q j T F m l).card - 2*B ≤
      T.card - 2*count (certain p q j T F m) l - 2*B := by
  have h := bounds r big sub good l
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDosePopulation
