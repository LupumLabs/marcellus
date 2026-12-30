import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseForce

/-! # A two-sided physical test from the anchor alone

Compare projected force to the target's full projected charge
at the same anchor position. One large sample forces two through
ends. A uniform reverse margin forces a genuine return.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseMargin

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel Set
open JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteSpine JointWeakDeleteMerge
open JointMixedMate JointMixedLocus JointMixedSliceMap JointOrderCoord JointOrderSection
open JointOrderScale JointOrderPhysical JointOrderCurve JointOrderStar JointBridgeSection
open JointBridgeDeparture JointBridgeEnd JointDoseTube JointDoseSecant JointOrderSpread
open JointDoseForce JointDoseRatio JointMixedLinear JointBridgeSwitch
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q Q R : Fin n → ℝ} {i l j : Fin n}
  {T : Finset Space} {x y : Space} {k : Axis} {f h : ℝ → Point}

def Crosses (p : Fin n → Space) (q : Fin n → ℝ) (i l j : Fin n) (x : Space)
    (k : Axis) :=
  ∃ w ∈ component p q i j x, 250001 * capacity p q l j k w.2 ≤ 250000 * demand p q k w.2

def Enough (p : Fin n → Space) (q : Fin n → ℝ) (i l j : Fin n) (x : Space)
    (k : Axis) :=
  ∀ w ∈ component p q i j x, 250001 * demand p q k w.2 ≤ 250000 * capacity p q l j k w.2

theorem compare (r : Ready p q) (di : Directed q i j) (dl : Directed q l j)
    (pair : Paired p q i j x y) (tx : x ∈ T) (out : x ∉ bad p q j T m)
    (same : Agree p q i l j x k m) :
    ∃ f h, Arc p q i j x y k m f ∧ f '' Icc (0:ℝ) 1 = component p q i j x ∧
      Arc p q l j x y k m h ∧ ∀ u ∈ Icc (0:ℝ) 1,
        (f u).2 k = (h u).2 k ∧
        ratio p q i j (f u).2 = |dose q i f u| ∧
        ratio p q l j (h u).2 = |dose q l h u| ∧
        0 < capacity p q l j k (f u).2 ∧
        Close (demand p q k (f u).2) ((h u).1 * capacity p q l j k (f u).2) := by
  obtain ⟨f,h,first,all,last,along⟩ := JointDoseCommon.sections r di dl pair tx out same
  refine ⟨f,h,first,all,last,fun u hu => ?_⟩
  obtain ⟨eq,z,a,b,hf,hh⟩ := along u hu
  refine ⟨eq,(JointDoseForce.measured r di first hu).1,
    (JointDoseForce.measured r dl last hu).1,positive r dl b hf,?_⟩
  rw [projected (w := f u) _ (first.zero u hu)]
  have test := JointDoseRatio.compare ⟨i,r.prepared.active i⟩
    (JointOrderPhysical.live r di) (JointOrderPhysical.live r dl)
    a b hf hh eq (first.zero u hu) (last.zero u hu)
  rwa [abs_of_nonneg (nonnegative last hu)] at test

theorem necessary (r : Ready p q) (di : Directed q i j) (dl : Directed q l j)
    (pair : Paired p q i j x y) (tx : x ∈ T) (out : x ∉ bad p q j T m)
    (same : Agree p q i l j x k m) (pay : Paired p q l j x y) :
    ∀ w ∈ component p q i j x, 250000 * demand p q k w.2 < 250001 * capacity p q l j k w.2 := by
  obtain ⟨f,h,_,all,arc,along⟩ := compare r di dl pair tx out same
  rw [← all]
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨_,_,_,pos,le,_⟩ := along u hu
  exact le.trans_lt (mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left pos
    ((JointDoseCommon.actual r dl pay arc).1 u hu)) (by norm_num))

theorem over (r : Ready p q) (di : Directed q i j) (dl : Directed q l j)
    (pair : Paired p q i j x y) (tx : x ∈ T) (out : x ∉ bad p q j T m)
    (same : Agree p q i l j x k m) (high : Crosses p q i l j x k) :
    ¬Paired p q l j x y ∧ ∃ z w, z ≠ w ∧ Through p q l j x z ∧ Through p q l j y w := by
  obtain ⟨u,hu,le⟩ := high
  have no := fun pay => le.not_gt (necessary r di dl pair tx out same pay u hu)
  exact ⟨no,alternative r di dl pair tx out same no⟩

theorem under (r : Ready p q) (di : Directed q i j) (dl : Directed q l j)
    (pair : Paired p q i j x y) (tx : x ∈ T) (out : x ∉ bad p q j T m)
    (same : Agree p q i l j x k m) (low : Enough p q i l j x k) :
    Paired p q l j x y := by
  obtain ⟨f,h,_,all,arc,along⟩ := compare r di dl pair tx out same
  refine (JointBridgeSwitch.connected r di dl pair arc ?_).1
  intro u hu
  obtain ⟨_,_,_,pos,_,le⟩ := along u hu
  have test := le.trans (low _ (all ▸ mem_image_of_mem f hu))
  have bound := (le_of_mul_le_mul_left test (by norm_num))
  exact le_of_mul_le_mul_right (bound.trans_eq (one_mul _).symm) pos

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseMargin
