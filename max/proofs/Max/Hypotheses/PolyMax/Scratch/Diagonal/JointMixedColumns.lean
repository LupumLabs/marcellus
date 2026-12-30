import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStatic

/-! # Four named transfers with fixed initial regions at both ends

A row consists of a retained start and its four actual opposite mates.
Record the donor names, the original region of each entry, the sign
at the start and the full pattern of equalities within the row. The
number of possible records costs O(n^24) on the original array.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedColumns

open Electrostatics JointWeakDeleteGeneric JointWeakDeleteTips JointMixedStar
open JointMixedNetwork JointMixedMate JointMixedStationary JointMixedRepeat JointMixedMinority
open JointMixedScales JointMixedScaleBudget
open scoped Classical

set_option autoImplicit false
noncomputable section

abbrev Donors (n : ℕ) := Fin 4 → Fin n
abbrev Column := Option (Fin 4)
abbrev Pattern := Bool × (Column → Column → Bool)
abbrev Record (n : ℕ) := Donors n × (Column → Set Space) × Pattern

variable {n k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j i : Fin n}
  {T : Finset Space} {F : Finset (Edge n)} {d : Donors n} {x : Space}

def entry (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (d : Donors n)
    (a : Column) (x : Space) := a.elim x fun s => mate p q (d s) j x

def location (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) := cell p q (bits n 1) x

def record (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (d : Donors n) (x : Space) :
    Record n :=
  (d,fun a => location p q (entry p q j d a x),plus p q x,
    fun a b => decide (entry p q j d a x = entry p q j d b x))

def names (p : Fin n → Space) (q : Fin n → ℝ) (T : Finset Space) : Finset (Record n) :=
  let S := cells p q T 1
  Finset.univ ×ˢ ((Finset.univ.image (fun f : Column → S => fun a => (f a).val)) ×ˢ Finset.univ)

theorem size :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → ∀ T : Finset Space, (names p q T).card ≤ C*n^24 := by
  obtain ⟨K,h⟩ := JointMixedStationary.inventory
  refine ⟨(K*87^3)^5 * Fintype.card Pattern,?_⟩
  intro n _ p q act T
  have np := NeZero.pos n
  let S := cells p q T 1
  have lim : S.card ≤ K*87^3*n^4 := by
    calc
      _ ≤ K*n*(bits n 1+1)^3 := h (p := p) act _ T
      _ ≤ K*n*(87*n)^3 := by unfold bits; rw [pow_one]; gcongr; omega
      _ = _ := by ring
  have count : (Finset.univ.image (fun f : Column → S => fun a => (f a).val)).card ≤
      (K*87^3*n^4)^5 := by
    apply Finset.card_image_le.trans
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_coe]
    exact Nat.pow_le_pow_left lim 5
  rw [names,Finset.card_product,Finset.card_product,Finset.card_univ,Finset.card_univ]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ count)).trans_eq
  rw [show Fintype.card (Donors n) = n^4 by simp [Donors]]
  ring

def applies (T : Finset Space) (F : Finset (Edge n)) (d : Donors n) (x : Space) :=
  Function.Injective d ∧ ∀ s, d s ∈ donors T x F

def fits (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (t : Record n) (F : Finset (Edge n)) (e : Edge n) :=
  t ∈ names p q T ∧ e.1 = t.1 0 ∧ ∃ x ∈ starts T e.2,
    applies T F t.1 x ∧ record p q j t.1 x = t

theorem mono (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (t : Record n) (U V : Finset (Edge n)) (sub : U ⊆ V) (e : Edge n) :
    fits p q j T t U e → fits p q j T t V e := by
  rintro ⟨name,eq,x,hx,⟨inj,all⟩,recEq⟩
  exact ⟨name,eq,x,hx,⟨inj,fun s => Finset.image_subset_image (Finset.filter_subset_filter _ sub)
    (all s)⟩,recEq⟩

theorem site (r : Ready p q)
    (h : AtScales p q j T (senders j) k (tests n 18) F) (use : i ∈ donors T x F) :
    location p q x ∈ cells p q T 1 := by
  obtain ⟨e,he,_⟩ := Finset.mem_image.mp use
  obtain ⟨edge,st⟩ := Finset.mem_filter.mp he
  have low := JointMixedRepeatRoots.initial r h edge st (by decide : 1 ≤ 18)
  exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp st).1,low⟩,rfl⟩

theorem valid (r : Ready p q) (big : Hub q j)
    (h : AtScales p q j T (senders j) k (tests n 18) F) (all : applies T F d x) :
    record p q j d x ∈ names p q T := by
  have each (a) : location p q (entry p q j d a x) ∈ cells p q T 1 := by
    cases a with
    | none => exact site r h (all.2 0)
    | some s =>
      exact site r h (used r big (h.mixed.trans (JointMixedScales.sub (Finset.Subset.refl (senders j)))) (all.2 s)).2.2.1
  let f (a) : cells p q T 1 := ⟨_,each a⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr
    ⟨Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩,Finset.mem_univ _⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedColumns
