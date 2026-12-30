import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRemainder

/-! # The common star after repeated removal at both roots and folds

Objects are actual mixed components tagged with their donor. Labels
are either original retained starts (shared across transfers) or fold
regions (local to a transfer). In the surviving family every endpoint
is reused by more than k distinct donors, and every region visited at
a fold contains more than n^51 surviving components of that same donor.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedNetwork

open Electrostatics JointMixedStar JointMixedRegions JointMixedCrowded
open JointWeakDeleteGeneric JointWeakDeleteTips JointMixedMinority
open scoped Classical

set_option autoImplicit false
noncomputable section

abbrev Edge (n : ℕ) := Σ _ : Fin n, Block
abbrev Label (n : ℕ) := Space ⊕ Edge n

variable {n k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {e : Edge n} {x : Space} {U C : Block}

def pool (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space) : Finset (Edge n) :=
  (senders j).sigma fun i => mixed p q i j T

theorem member : e ∈ pool p q j T ↔ e.1 ∈ senders j ∧ e.2 ∈ mixed p q e.1 j T :=
  Finset.mem_sigma

def atRoot (T : Finset Space) (x : Space) (e : Edge n) := x ∈ starts T e.2

def donors (T : Finset Space) (x : Space) (F : Finset (Edge n)) :=
  (F.filter (atRoot T x)).image Sigma.fst

theorem distinct {F : Finset (Edge n)} (sub : F ⊆ pool p q j T) (x : Space) :
    (donors T x F).card = (F.filter (atRoot T x)).card := by
  apply Finset.card_image_iff.mpr
  rintro ⟨i,C⟩ hc ⟨l,D⟩ hd eq
  change i = l at eq
  subst l
  obtain ⟨h,hx⟩ := Finset.mem_filter.mp hc
  obtain ⟨g,gx⟩ := Finset.mem_filter.mp hd
  have a := (Finset.mem_filter.mp (member.mp (sub h)).2).1
  have b := (Finset.mem_filter.mp (member.mp (sub g)).2).1
  have same : C = D := shared a b (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp gx).2
  rw [same]

variable [NeZero n]

def atZone (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (u e : Edge n) :=
  e.1 = u.1 ∧ hit p q u.1 j u.2 e.2

def uses (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space) :
    Label n → Edge n → Prop := Sum.elim (atRoot T) (atZone p q j)

def quota (n k : ℕ) : Label n → ℕ := Sum.elim (fun _ => k) (fun _ => n^51)

def network (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space) (k : ℕ) :=
  JointMixedPeel.core (uses p q j T) (quota n k) (pool p q j T)

theorem sub : network p q j T k ⊆ pool p q j T := JointMixedPeel.subset ..

theorem reuse (h : e ∈ network p q j T k) (hx : x ∈ starts T e.2) :
    k < (donors T x (network p q j T k)).card := by
  rw [distinct sub]
  exact JointMixedPeel.dense (uses p q j T) (quota n k) (pool p q j T) (.inl x) e h hx

/-- The distinct actual components of one donor in a subfamily. -/
def slice (F : Finset (Edge n)) (i : Fin n) :=
  (F.filter (fun e => e.1 = i)).image Sigma.snd

omit [NeZero n] in
theorem in_slice {F : Finset (Edge n)} : C ∈ slice F i ↔ (⟨i,C⟩ : Edge n) ∈ F := by
  constructor
  · intro h
    obtain ⟨⟨l,D⟩,hl,eq⟩ := Finset.mem_image.mp h
    obtain ⟨g,h⟩ := Finset.mem_filter.mp hl
    change l = i at h
    change D = C at eq
    subst l C
    exact g
  exact fun h => Finset.mem_image.mpr ⟨⟨i,C⟩,Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem share (h : (⟨i,C⟩ : Edge n) ∈ network p q j T k) (hu : hit p q i j U C) :
    n^51 < ((slice (network p q j T k) i).filter (hit p q i j U)).card := by
  let F := network p q j T k
  have pay : n^51 < (F.filter (atZone p q j ⟨i,U⟩)).card :=
    JointMixedPeel.dense (uses p q j T) (quota n k) (pool p q j T) (.inr ⟨i,U⟩)
      ⟨i,C⟩ h ⟨rfl,hu⟩
  refine pay.trans_le (Finset.card_le_card_of_injOn Sigma.snd ?_ ?_)
  · rintro ⟨l,D⟩ hd
    obtain ⟨g,eq,hit⟩ := Finset.mem_filter.mp hd
    change l = i at eq
    subst l
    exact Finset.mem_filter.mpr ⟨in_slice.mpr g,hit⟩
  rintro ⟨l,D⟩ hd ⟨m,E⟩ he eq
  have f : l = m := (Finset.mem_filter.mp hd).2.1.trans (Finset.mem_filter.mp he).2.1.symm
  change D = E at eq
  subst l D
  rfl

theorem local_sub : slice (network p q j T k) i ⊆ crowded p q i j T := by
  apply JointMixedPeel.largest
  · exact fun _ h => (member.mp (sub (in_slice.mp h))).2
  exact fun _ _ h hu => share (in_slice.mp h) hu

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedNetwork
