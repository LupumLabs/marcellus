import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSelect
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderBudget

/-! # A necessary projected dose at both ends of every shared pair

Use a single named anchor component in F. A candidate sender needs
no known component to be tested. Whenever both are visible, the
signed columns must agree and the projected capacity must exceed
the measured demand at every anchor position.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSender

open Electrostatics SignSpread.EventModel JointWeakDeleteGeneric JointWeakDeleteMerge
open JointMixedStar JointMixedNetwork JointMixedMate JointMixedLocus JointOrderScale
open JointOrderStar JointOrderReuse JointOrderAngle JointBridgeSection JointDoseForce
open JointDoseMargin JointDoseColumn Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i l j : Fin n}
  {T : Finset Space} {F : Finset (Edge n)} {x y : Space}

def Clear (p : Fin n → Space) (q : Fin n → ℝ) (j i l : Fin n) (m : ℕ) (x : Space) :=
  ∀ k, Visible p q (merge q i j) k m x → Visible p q (merge q l j) k m x →
    Agree p q i l j x k m ∧ ¬Crosses p q i l j x k

def sendersFor (p : Fin n → Space) (q : Fin n → ℝ) (j i : Fin n) (m : ℕ) (x y : Space) :=
  (eligible p q j x y m).filter fun l => Clear p q j i l m x ∧ Clear p q j i l m y

theorem clear (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F)
    (hi : i ∈ users p q j T F x y) (hl : l ∈ users p q j T F x y) :
    Clear p q j i l m x := by
  obtain ⟨a,ea⟩ := mem_filter.mp hi
  obtain ⟨b,eb⟩ := mem_filter.mp hl
  have di := JointOrderSides.direction big sub a
  have dl := JointOrderSides.direction big sub b
  have first : Paired p q i j x y := ea ▸ (used r big sub a).1
  have last : Paired p q l j x y := eb ▸ (used r big sub b).1
  obtain ⟨tx,out⟩ := good.start a
  intro k vi vl
  have agree : Agree p q i l j x k m :=
    ⟨vi,vl,(JointOrderMates.same r di dl first last tx out vi vl).mp rfl⟩
  refine ⟨agree,?_⟩
  rintro ⟨w,hw,le⟩
  exact le.not_gt (JointDoseMargin.necessary r di dl first tx out agree last w hw)

theorem allowed (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (hi : i ∈ users p q j T F x y) :
    users p q j T F x y ⊆ sendersFor p q j i m x y := by
  intro l hl
  refine mem_filter.mpr ⟨both r big sub good x y hl,clear r big sub good hi hl,?_⟩
  rw [JointOrderReuse.reverse r big sub] at hi hl
  exact clear r big sub good hi hl

theorem capacity_count {H : ℕ} {k : Axis} {w : JointMixedSliceMap.Point}
    (vis : Visible p q (merge q i j) k m x) (hw : w ∈ component p q i j x)
    {V : Finset (Fin n)} (showing : ∀ l ∈ V, Visible p q (merge q l j) k m x)
    (pay : Affordable V (fun l => capacity p q l j k w.2) (demand p q k w.2) H) :
    ((sendersFor p q j i m x y) ∩ V).card ≤ H := by
  apply price pay (fun _ _ => abs_nonneg _) inter_subset_right
  intro l hl
  obtain ⟨mem,hv⟩ := mem_inter.mp hl
  have no := ((mem_filter.mp mem).2.1 k vis (showing l hv)).2
  exact (lt_of_not_ge (fun h => no ⟨w,hw,h⟩)).le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSender
