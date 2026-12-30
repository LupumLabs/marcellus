import Max.Hypotheses.PolyMax.Scratch.SignSpread.Retain
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-! # Simultaneous codes for all small sets of reversals

A word records exactly the component in each chosen column. Bound
one projection by multiplying alphabet sizes. Then sum by the number
of columns. Neither estimate assumes independence of the coordinates.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeWords

open Finset

set_option autoImplicit false
noncomputable section


open scoped Classical
variable {X I Y : Type*} {n M : ℕ} {L : Finset I} {T : Finset X}

def word (f : I → X → Y) (S : Finset I) (x : X) (i : I) : Option Y :=
  if i ∈ S then some (f i x) else none

theorem same {f : I → X → Y} {S : Finset I} {x y : X} (h : word f S x = word f S y)
    {i : I} (hi : i ∈ S) : f i x = f i y := by
  simpa [word,hi] using congrFun h i

theorem cost (f : I → X → Y) (all : ∀ i ∈ L, (T.image (f i)).card ≤ M) :
    ∀ S ⊆ L, (T.image (word f S)).card ≤ M^S.card := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    have sub : T.image (word f ∅) ⊆ {fun _ => none} := by
      intro a ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      rw [mem_singleton]
      funext i
      simp [word]
    simpa using card_le_card sub
  | @insert i S out ih =>
    intro sub
    obtain ⟨hi,inside⟩ := insert_subset_iff.mp sub
    let g (z : Y × (I → Option Y)) (j : I) := if j = i then some z.1 else z.2 j
    have inc : T.image (word f (insert i S)) ⊆
        ((T.image (f i)) ×ˢ (T.image (word f S))).image g := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      refine mem_image.mpr ⟨(f i x,word f S x),mem_product.mpr
        ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩,?_⟩
      funext j
      by_cases he : j = i
      · subst j; simp [g,word]
      simp [g,word,he]
    refine (card_le_card inc).trans (card_image_le.trans ?_)
    rw [card_product,card_insert_of_notMem out,pow_succ']
    exact Nat.mul_le_mul (all i hi) (ih inside)

def family (L : Finset I) (R : Finset ℕ) := R.biUnion fun r => L.powersetCard r

theorem member {S : Finset I} {R : Finset ℕ} :
    S ∈ family L R ↔ S ⊆ L ∧ S.card ∈ R := by
  simp [family,mem_powersetCard,and_comm]

theorem price {R : Finset ℕ} (size : L.card ≤ n) (f : ℕ → I → X → Y)
    (A : ℕ → ℕ) (all : ∀ r ∈ R, ∀ i ∈ L, (T.image (f r i)).card ≤ A r)
    (budget : ∀ r ∈ R, (A r * n)^r ≤ M) :
    (Retain.codes (fun S => word (f S.card) S) (family L R) T).card ≤ R.card * M := by
  let g := fun S : Finset I => word (f S.card) S
  have inc : Retain.codes g (family L R) T ⊆
      R.biUnion fun r => Retain.codes g (L.powersetCard r) T := by
    rintro ⟨S,y⟩ h
    obtain ⟨hs,hy⟩ := Retain.mem.mp h
    obtain ⟨sub,hr⟩ := member.mp hs
    exact mem_biUnion.mpr ⟨S.card,hr,Retain.mem.mpr
      ⟨mem_powersetCard.mpr ⟨sub,rfl⟩,hy⟩⟩
  refine (card_le_card inc).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _r ∈ R, M := by
      refine sum_le_sum fun r hr => ?_
      have le (S) (hs : S ∈ L.powersetCard r) : (T.image (g S)).card ≤ (A r)^r := by
        obtain ⟨sub,eq⟩ := mem_powersetCard.mp hs
        subst r
        exact cost _ (all _ hr) S sub
      refine (Retain.price g _ _ _ le).trans ?_
      rw [card_powersetCard]
      refine (Nat.mul_le_mul_left _ ((Nat.choose_le_pow _ r).trans
        (Nat.pow_le_pow_left size _))).trans ?_
      rw [← mul_pow]
      exact budget r hr
    _ = _ := by simp

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeWords
