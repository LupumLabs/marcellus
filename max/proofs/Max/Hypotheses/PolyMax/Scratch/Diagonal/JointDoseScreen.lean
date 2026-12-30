import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseOutside

/-! # When the anchor covers the opposing columns

Charge only the net receiver and the negative side of the entire
star. If the anchor covers this sum, all but at most one other
agreeing donor protect both starts. A small strict margin removes
even that exception. The anchor is excluded exactly once.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseScreen

open Electrostatics SignSpread.EventModel JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointMixedStar JointMixedSliceMap
open JointMixedMate JointMixedLocus JointMixedLinear JointOrderSpread JointOrderScale
open JointOrderStar JointBridgeSection JointDoseSecant JointDoseForce Set
open JointDoseSign JointDoseBalance Finset
open JointMixedNetwork JointOrderReuse JointDoseColumn JointDoseAverage
open JointDoseOutside JointDoseInventory JointDoseMargin
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {i l j : Fin n} {x y z : Space} {k : Axis} {T : Finset Space} {w : Point}
  {F : Finset (Edge n)} {S V : Finset ↥(senders j)}

def exposure (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n)
    (k : Axis) (x z : Space) :=
  center p q i j k x z + debt univ (inflow p q i j k x z)

def Screen (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n)
    (k : Axis) (x z : Space) (H : ℕ) :=
  250001 * exposure p q i j k x z + demand p q k z ≤
    250001 * capacity p q i j k z + H * (250000 * demand p q k z)

omit [NeZero n] in
theorem anchor_value (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (k : Axis)
    (z : Space) :
    capacity p q i j k z = |q i * (radial p q j k z - radial p q i k z)| :=
  congrArg abs (site p q i j k z)

variable (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (h : Probe p q j T F m i x y k w V)
    (skip : ∀ l ∈ V, l.val ≠ i)

include r big sub good h

theorem reserve :
    demand p q k w.2 < capacity p q i j k w.2 := by
  obtain ⟨pos,eq,early,_⟩ := measure r big sub good h
  rw [eq] at pos ⊢
  exact mul_lt_of_lt_one_left (pos_of_mul_pos_right pos h.later.le) early

theorem loose (le : exposure p q i j k x w.2 ≤ capacity p q i j k w.2) :
    Screen p q i j k x w.2 1 := by
  have pos := (measure r big sub good h).1
  unfold Screen
  norm_num
  linarith only [le,pos]

theorem tight (le : 250001 * exposure p q i j k x w.2 ≤
    250000 * capacity p q i j k w.2) : Screen p q i j k x w.2 0 := by
  unfold Screen
  norm_num
  linarith only [le,reserve r big sub good h]

include skip

theorem credit : capacity p q i j k w.2 ≤ help Vᶜ (inflow p q i j k x w.2) := by
  obtain ⟨act,eq⟩ := mem_filter.mp h.anchor
  have di := JointOrderSides.direction big sub act
  have pair : Paired p q i j x y := eq ▸ (used r big sub act).1
  obtain ⟨tx,out⟩ := good.start act
  have sp := Conditioned.slope_pos ⟨i,r.prepared.active i⟩ (ends r di pair).1.1
  have nz := abs_pos.mp
    ((mul_pos (JointMixedRegularTest.pos _) (pow_pos sp 3)).trans_le h.vis)
  have same : Agree p q i i j x k m := ⟨h.vis,h.vis,mul_self_pos.mpr nz⟩
  let a : ↥(senders j) := ⟨i,mem_erase.mpr ⟨di.ne,mem_univ _⟩⟩
  have ha : a ∈ Vᶜ := mem_compl.mpr fun yes => skip a yes rfl
  have eq' : inflow p q i j k x w.2 a = capacity p q i j k w.2 :=
    magnitude r di di pair tx out same h.point
  rw [← eq']
  exact (le_max_left _ 0).trans
    (single_le_sum (f := fun l => max (inflow p q i j k x w.2 l) 0)
      (fun _ _ => le_max_right ..) ha)

theorem pays (ok : Screen p q i j k x w.2 H) :
    Affordable V (fun l => capacity p q l.val j k w.2) (demand p q k w.2) (H+1) := by
  have le : debt Vᶜ (inflow p q i j k x w.2) ≤ debt univ (inflow p q i j k x w.2) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right ..
  apply affordable r big sub good h
  rw [Nat.cast_add,Nat.cast_one]
  unfold Screen exposure at ok
  linarith only [ok,le,credit r big sub good h skip]

theorem both (ok : Screen p q i j k x w.2 H) :
    (V.filter fun l => x ∉ saved p q j T F m l.val ∨ y ∉ saved p q j T F m l.val).card ≤ H := by
  refine sharp (pays r big sub good h skip ok) (fun _ _ => abs_nonneg _) (filter_subset ..) ?_
  intro l hl
  obtain ⟨mem,miss⟩ := mem_filter.mp hl
  by_contra! no
  obtain ⟨a,b⟩ := saves r big sub good h.anchor l.property (h.agrees l mem) ⟨w,h.point,no⟩
  exact miss.elim (fun f => f a) (fun f => f b)

theorem price {u : Space} (atEnd : u = x ∨ u = y) (inc : V ⊆ S)
    (ok : Screen p q i j k x w.2 H) :
    Price p q j T F m S u ((S \ V).card + H) :=
  Or.inr ⟨x,y,atEnd,i,h.anchor,k,w,h.point,V,inc,H,le_rfl,h.agrees,
    pays r big sub good h skip ok⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseScreen
