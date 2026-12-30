import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseBalance
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseAverage

/-! # The one-sided cost of the excluded senders

Evaluate all columns at a single point of the real anchor.
Keep the favorable part of the complement available to pay
the receiver and the opposing columns, with their signs.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseOutside

open Electrostatics SignSpread.EventModel JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointMixedStar JointMixedSliceMap
open JointMixedMate JointMixedLocus JointMixedLinear JointOrderSpread JointOrderScale
open JointOrderStar JointBridgeSection JointDoseSecant JointDoseForce Set
open JointDoseSign JointDoseBalance Finset
open JointMixedNetwork JointOrderReuse JointDoseColumn JointDoseAverage
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {i l j : Fin n} {x y z : Space} {k : Axis} {T : Finset Space} {w : Point}
  {F : Finset (Edge n)} {S V : Finset ↥(senders j)}

def inflow (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n)
    (k : Axis) (x z : Space) (l : ↥(senders j)) :=
  orient p q i j k x * signed p q j k z l.val

def center (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n)
    (k : Axis) (x z : Space) := orient p q i j k x * hub p q j k z

def debt {ι : Type*} (V : Finset ι) (f : ι → ℝ) :=
  ∑ l ∈ V, max (-f l) 0

def help {ι : Type*} (V : Finset ι) (f : ι → ℝ) :=
  ∑ l ∈ V, max (f l) 0

theorem split {ι : Type*} (V : Finset ι) (f : ι → ℝ) :
    ∑ l ∈ V, f l = help V f - debt V f := by
  rw [help,debt,← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  rcases le_total 0 (f l) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

structure Probe (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) (i : Fin n) (x y : Space) (k : Axis) (w : Point)
    (V : Finset ↥(senders j)) : Prop where
  anchor : i ∈ users p q j T F x y
  vis : Visible p q (merge q i j) k m x
  point : w ∈ component p q i j x
  later : 0 < w.1
  agrees : ∀ l ∈ V, Agree p q i l.val j x k m

variable (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (h : Probe p q j T F m i x y k w V)

include r big sub good h

theorem measure :
    0 < demand p q k w.2 ∧
    demand p q k w.2 = w.1 * capacity p q i j k w.2 ∧ w.1 < 1 ∧
    (∑ l ∈ V, capacity p q l.val j k w.2) +
      help Vᶜ (inflow p q i j k x w.2) =
      demand p q k w.2 + center p q i j k x w.2 + debt Vᶜ (inflow p q i j k x w.2) := by
  obtain ⟨act,eq⟩ := mem_filter.mp h.anchor
  have di := JointOrderSides.direction big sub act
  have pair : Paired p q i j x y := eq ▸ (used r big sub act).1
  obtain ⟨tx,out⟩ := good.start act
  have base := ends r di pair
  have root := (JointMixedComponent.exhausted r di base.1 (other pair) base.2).2 w h.point
  have sp := Conditioned.slope_pos ⟨i,r.prepared.active i⟩ base.1.1
  have nz := abs_pos.mp
    ((mul_pos (JointMixedRegularTest.pos _) (pow_pos sp 3)).trans_le h.vis)
  have same : Agree p q i i j x k m := ⟨h.vis,h.vis,mul_self_pos.mpr nz⟩
  have pos := JointDoseSign.positive r di di pair tx out same h.point
  rw [magnitude r di di pair tx out same h.point] at pos
  have val := projected (w := w) k root.2
  rw [abs_of_pos h.later] at val
  refine ⟨(mul_pos h.later pos).trans_eq val.symm,val,root.1,?_⟩
  rw [balance r big di pair tx out h.vis h.point h.agrees]
  change _ + center p q i j k x w.2 - (∑ l ∈ Vᶜ, inflow p q i j k x w.2 l) + _ = _
  rw [split]
  ring

theorem one_sided :
    (∑ l ∈ V, capacity p q l.val j k w.2) ≤ demand p q k w.2 +
      |hub p q j k w.2| + debt Vᶜ (inflow p q i j k x w.2) := by
  have le : center p q i j k x w.2 ≤ |hub p q j k w.2| := by
    simpa only [center,abs_mul,unit,one_mul] using le_abs_self (center p q i j k x w.2)
  have nn : 0 ≤ help Vᶜ (inflow p q i j k x w.2) :=
    sum_nonneg fun _ _ => le_max_right ..
  linarith only [le,nn,(measure r big sub good h).2.2.2]

theorem affordable
    (bound : 250001 * (demand p q k w.2 + center p q i j k x w.2 +
        debt Vᶜ (inflow p q i j k x w.2)) ≤
      H * (250000 * demand p q k w.2) + 250001 * help Vᶜ (inflow p q i j k x w.2)) :
    Affordable V (fun l => capacity p q l.val j k w.2) (demand p q k w.2) H := by
  have a := measure r big sub good h
  refine ⟨a.1,?_⟩
  rw [← a.2.2.2,mul_add] at bound
  exact le_of_add_le_add_right bound

theorem quote {u : Space} (atEnd : u = x ∨ u = y) (inc : V ⊆ S)
    (bound : 250001 * (demand p q k w.2 + center p q i j k x w.2 +
        debt Vᶜ (inflow p q i j k x w.2)) ≤
      ((H+1:ℕ):ℝ) * (250000 * demand p q k w.2) +
        250001 * help Vᶜ (inflow p q i j k x w.2)) :
    Price p q j T F m S u ((S \ V).card + H) :=
  Or.inr ⟨x,y,atEnd,i,h.anchor,k,w,h.point,V,inc,H,le_rfl,h.agrees,
    affordable r big sub good h bound⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseOutside
