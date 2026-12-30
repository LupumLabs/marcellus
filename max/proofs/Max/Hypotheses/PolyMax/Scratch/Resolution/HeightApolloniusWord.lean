import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRich

/-! # Paying for the cells and markers together

Every original tube word already has over 2^e preimages. Thus one
can refine it by a list of static marker tests without paying a new
covering cost for the tube. The number of different refined words
is at most floor(rows/2^e) times the marker budget.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusWord

open SignSpread SignSpread.ArcColumn SignSpread.DeleteWitness SignSpread.TubeWords
open HeightApolloniusBlocks HeightApolloniusPanel HeightApolloniusRich Finset

set_option autoImplicit false
noncomputable section

open scoped Classical

abbrev Test (n : ℕ) := Finset (Fin n) × Finset (Option (Fin n))
abbrev Tags (n : ℕ) := Option (Fin n) → Space → Space

variable {n d e b : ℕ} {A : Table n} {S : Finset (Fin n)} {J : Finset (Option (Fin n))}
  {V : Finset Space} {D : Option (Fin n) → Set Space} {f : Tags n} {a : Test n}

def Tagging (A : Table n) (V : Finset Space) (D : Option (Fin n) → Set Space)
    (b : ℕ) (f : Tags n) :=
  ∀ j ∈ cols A, (V.image (f j)).card ≤ max 1 b ∧
    ∀ x ∈ V, f j x ∈ D j ∧ United (D j) b (read A j x) (f j x)

def Allowed (A : Table n) (e b : ℕ) (a : Test n) :=
  a.1 ⊆ A.L ∧ TubeWidth.Fits n e a.1.card ∧ a.2 ⊆ cols A ∧ Fits e b a.2.card

def sites (A : Table n) (e : ℕ) (S : Finset (Fin n)) (i : Fin n) (x : Space) :=
  EventTube.cell A.p A.q i (2^TubeWidth.share n e S.card) (A.f x i)

def code (A : Table n) (e : ℕ) (f : Tags n) (a : Test n) (x : Space) :=
  (word (sites A e a.1) a.1 x,word f a.2 x)

theorem assign (p : Panel A D b V) : ∃ f : Tags n, Tagging A V D b f := by
  choose! R inc num rep using p
  choose! g ok link using rep
  refine ⟨g,?_⟩
  intro j hj
  refine ⟨(card_le_card ?_).trans (num j hj),?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact ok j hj x hx
  exact fun x hx => ⟨inc j hj (ok j hj x hx),link j hj x hx⟩

theorem cell_count (all : TubeJoint.Together A.p A.q A.L A.T A.f e) (sub : S ⊆ A.L)
    (fit : TubeWidth.Fits n e S.card) :
    (A.T.image (word (sites A e S) S)).card ≤ A.T.card/2^e := by
  let g := word (sites A e S) S
  let T := A.T.image g
  have low (y) (hy : y ∈ T) : 2^e ≤ (A.T.filter fun x => g x = y).card := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨U,inc,_,big,joint⟩ := all z hz S sub fit
    refine big.le.trans (card_le_card ?_)
    intro x hx
    refine mem_filter.mpr ⟨inc hx,?_⟩
    funext i
    by_cases hi : i ∈ S
    · simp only [g,word,if_pos hi,Option.some.injEq]
      exact (connectedComponentIn_eq (joint i hi x hx)).symm
    simp [g,word,hi]
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^e)).mpr
  calc
    _ = ∑ _ ∈ T, 2^e := by simp [T,g]
    _ ≤ ∑ y ∈ T, (A.T.filter fun x => g x = y).card := sum_le_sum low
    _ = _ := (card_eq_sum_card_image g A.T).symm

private theorem pair_count {X Y Z : Type*} (c : X → Y) (m : X → Z)
    [DecidableEq Y] [DecidableEq Z] {U T : Finset X} (sub : U ⊆ T) :
    (U.image (fun x => (c x,m x))).card ≤ (T.image c).card * (U.image m).card := by
  have inc : U.image (fun x => (c x,m x)) ⊆ (T.image c) ×ˢ (U.image m) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem _ (sub hx),mem_image_of_mem _ hx⟩
  exact (card_le_card inc).trans_eq (card_product ..)

theorem image_le {X Y : Type*} {s : Finset X} {g : X → Y} {M : ℕ}
    {u v : DecidableEq Y} (h : (@Finset.image X Y u g s).card ≤ M) :
    (@Finset.image X Y v g s).card ≤ M := by
  rw [Subsingleton.elim v u]
  exact h

theorem paid (all : TubeJoint.Together A.p A.q A.L A.T A.f e) (sub : V ⊆ A.T)
    (tag : Tagging A V D b f) (h : Allowed A e b a) :
    (V.image (code A e f a)).card ≤ A.T.card/2^e * 2^(e/8) := by
  have small := TubeWords.cost (T := V) f (fun j hj => image_le (tag j hj).1) _ h.2.2.1
  exact (pair_count (word (sites A e a.1) a.1) (word f a.2) sub).trans
    (Nat.mul_le_mul (cell_count all h.1 h.2.1) (image_le (small.trans h.2.2.2)))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusWord
