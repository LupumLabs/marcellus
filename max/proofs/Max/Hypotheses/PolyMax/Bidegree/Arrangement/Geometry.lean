import Max.Hypotheses.PolyMax.Bidegree.Arrangement.Choices

/-! # Transversality and separation of the selected affine factors -/

namespace Max.Hypotheses.PolyMax.Bidegree.Arrangement

open Finset

set_option autoImplicit false
noncomputable section

variable {α β ι : Type} [Fintype α] [Fintype β] {D : ι → Degree}
  {t : Label D → ℝ}

/-- Either a left or a right affine factor, with a private parameter
for each occurrence across all rows. -/
def face (t : Label D → ℝ) (i : ι) (a : Slot D i) : Form α β :=
  if a.isLeft then affine left (t ⟨i,a⟩) else affine right (t ⟨i,a⟩)

private theorem capacity {γ : Type} [Fintype γ] {Z : Type} {z : Z} (x : γ → Z → ℝ)
    (inj : Function.Injective t) {s : Finset (Label D)}
    (hit : ∀ i ∈ s, affine x (t i) z = 0) : s.card ≤ Fintype.card γ := by
  by_contra! lt
  let V := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Z => ℝ) z)
  have lin : linear x ≤ V := affine_span x inj lt.le V (fun h => (lt.ne h).elim) hit
  exact one_ne_zero (show (1 : ℝ) = 0 from lin (linear_one _))

/-- When exactly as many rows use a block as its dimension, a further
factor in that block cannot vanish at the same point. -/
private theorem exclude {γ : Type} [Fintype γ] {Z : Type} {z : Z} (x : γ → Z → ℝ)
    (inj : Function.Injective t) {s : Finset (Label D)} (size : Fintype.card γ = s.card)
    (hit : ∀ i ∈ s, affine x (t i) z = 0) {j : Label D} (fresh : j ∉ s) :
    affine x (t j) z ≠ 0 := by
  classical
  intro extra
  have bound := capacity x inj (s := insert j s) (z := z) (by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact extra
    exact hit i hi)
  rw [card_insert_of_notMem fresh] at bound
  omega

variable [Fintype ι] {w : Choice D}

/-- Recover the selected forms from the two sets of marked labels. -/
private theorem recover {P : Form α β → Prop} (all : ∀ i, P (face t i (w i))) :
    (∀ a ∈ (first w).map (mark w), P (affine left (t a))) ∧
    (∀ a ∈ (second w).map (mark w), P (affine right (t a))) := by
  constructor
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    have h : (w i).isLeft := (mem_filter.mp hi).2
    have hi := all i
    rw [face,if_pos h] at hi
    exact hi
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    have h : ¬ (w i).isLeft := (mem_filter.mp hi).2
    have hi := all i
    rw [face,if_neg h] at hi
    exact hi

/-- A common zero can occur only at the specified allocation. -/
theorem balanced (inj : Function.Injective t)
    (size : Fintype.card ι = Fintype.card α + Fintype.card β)
    {z : Point α β} (hz : ∀ i, face t i (w i) z = 0) :
    Fintype.card α = (first w).card := by
  obtain ⟨l,r⟩ := recover (P := fun f => f z = 0) hz
  have a := capacity left inj l
  have b := capacity right inj r
  rw [card_map] at a b
  have := split w
  omega

variable (inj : Function.Injective t)
  (size : Fintype.card ι = Fintype.card α + Fintype.card β)
  (valid : Fintype.card α = (first w).card)
include inj size valid

theorem separate {z : Point α β} (hz : ∀ i, face t i (w i) z = 0)
    (i : ι) (a : Slot D i) (ne : a ≠ w i) : face t i a z ≠ 0 := by
  obtain ⟨l,r⟩ := recover (P := fun f => f z = 0) hz
  have fresh (s : Finset ι) : (⟨i,a⟩ : Label D) ∉ s.map (mark w) := by
    intro h
    obtain ⟨j,_,e⟩ := mem_map.mp h
    obtain rfl : j = i := congrArg Sigma.fst e
    exact ne (eq_of_heq (Sigma.mk.inj e).2).symm
  unfold face
  split_ifs
  · exact exclude left inj (by rw [card_map,valid]) l (fresh _)
  · exact exclude right inj (by rw [card_map]; have := split w; omega) r (fresh _)

/-- The selected affine system is injective. -/
theorem determine {z y : Point α β} (eq : ∀ i, face t i (w i) z = face t i (w i) y) :
    z = y := by
  let ev : Point α β → Form α β →ₗ[ℝ] ℝ := fun z => LinearMap.proj z
  let V := LinearMap.ker (ev z - ev y)
  have one : 1 ∈ V := sub_self (1 : ℝ)
  have all (i) : face t i (w i) ∈ V := sub_eq_zero.mpr (eq i)
  obtain ⟨l,r⟩ := recover (P := fun f => f ∈ V) all
  have L := affine_span left inj (by rw [card_map,valid]) V (fun _ => one) l
  have R := affine_span right inj (by rw [card_map]; have := split w; omega) V (fun _ => one) r
  exact Prod.ext (funext fun i => sub_eq_zero.mp (L (linear_base _ i)))
    (funext fun i => sub_eq_zero.mp (R (linear_base _ i)))

end
end Max.Hypotheses.PolyMax.Bidegree.Arrangement
