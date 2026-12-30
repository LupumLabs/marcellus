import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchUnanimous

/-! # One-sided costs on a real anchor

Only the positive part of each projected change is charged.
A screen bounds their sum over every sender other than the
anchor. There is no visibility assumption on those senders.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchAnchor

open Electrostatics Conditioned SignSpread.EventModel JointWeakDeleteGeneric
open JointWeakDeleteMerge (merge)
open JointWeakDeleteTips JointMixedStar JointOrderScale
open JointMixedRegularTest JointDosePower
open JointDoseSign (signed orient)
open JointBatchResponse JointBatchMerge JointBatchPay
open JointBatchProbe JointBatchSign Finset
open JointMixedSliceMap
open JointMixedNetwork JointOrderStar JointOrderReuse JointMixedMate JointWeakDeleteSpine
open JointDoseOutside JointDoseScreen
open JointDoseForce (demand capacity)
open JointBatchChoose
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x y z : Space} {w : Point} {T : Finset Space} {F : Finset (Edge n)}
  {k : Axis} {B V W : Finset ↥(senders j)} {a : ↥(senders j)}

def toll (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (k : Axis)
    (x z : Space) (l : ↥(senders j)) :=
  max (inflow p q i j k x z l) 0 / demand p q k z

theorem nn (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (k : Axis)
    (x z : Space) (l : ↥(senders j)) : 0 ≤ toll p q i j k x z l :=
  div_nonneg (le_max_right ..) (abs_nonneg _)

theorem high (d : 0 < demand p q k z)
    (cost : ∑ l ∈ B, toll p q i j k x z l ≤ 99/100) :
    250001 * (orient p q i j k x * projected p q (send q j B-q) k z) <
      250000 * demand p q k z := by
  unfold toll at cost
  rw [← Finset.sum_div,div_le_iff₀ d] at cost
  rw [JointBatchMerge.sum,Finset.mul_sum]
  have le := (sum_le_sum (s := B) fun l => fun _ =>
    le_max_left (inflow p q i j k x z l) (0 : ℝ)).trans cost
  unfold inflow at le
  linarith only [le,d]

variable (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (h : Probe p q j T F m i x y k w V)

include r big sub h

theorem real : Directed q i j ∧ Paired p q i j x y := by
  obtain ⟨act,eq⟩ := mem_filter.mp h.anchor
  exact ⟨JointOrderSides.direction big sub act,eq ▸ (used r big sub act).1⟩

include good

theorem claim (sg : Signal p q (send q j B) i j k (m+n+2) x)
    (cost : ∑ l ∈ B, toll p q i j k x w.2 l ≤ 99/100) :
    Claim p q (send q j B) j (m+n+2) x := by
  obtain ⟨di,pair⟩ := real r big sub h
  exact ⟨i,di,y,pair,k,JointBatchUnanimous.visible h.vis,sg,w,h.point,
    high (measure r big sub good h).1 cost⟩

theorem total : help univ (inflow p q i j k x w.2) =
    demand p q k w.2 + exposure p q i j k x w.2 := by
  have h' : Probe p q j T F m i x y k w ∅ := ⟨h.anchor,h.vis,h.point,h.later,by simp⟩
  have e := (measure r big sub good h').2.2.2
  simpa only [sum_empty,zero_add,compl_empty,exposure,add_assoc] using e

theorem bound (skip : ∀ l ∈ W, l.val ≠ i)
    {C : ℝ} (screen : demand p q k w.2 + exposure p q i j k x w.2 ≤
      capacity p q i j k w.2 + C*demand p q k w.2) :
    ∑ l ∈ W, toll p q i j k x w.2 l ≤ C := by
  obtain ⟨di,pair⟩ := real r big sub h
  let a : ↥(senders j) := ⟨i,mem_erase.mpr ⟨di.ne,mem_univ _⟩⟩
  obtain ⟨tx,out⟩ := good.start (mem_filter.mp h.anchor).1
  have sp := slope_pos ⟨i,r.prepared.active i⟩ (ends r di pair).1.1
  have nz := abs_pos.mp ((mul_pos (pos _) (pow_pos sp 3)).trans_le h.vis)
  have same : JointBridgeSection.Agree p q i i j x k m :=
    ⟨h.vis,h.vis,mul_self_pos.mpr nz⟩
  have eq : inflow p q i j k x w.2 a = capacity p q i j k w.2 :=
    JointDoseSign.magnitude r di di pair tx out same h.point
  have inc : W ⊆ univ.erase a := fun l hl =>
    mem_erase.mpr ⟨fun e => skip l hl (congrArg Subtype.val e),mem_univ _⟩
  unfold toll
  rw [← Finset.sum_div,div_le_iff₀ (measure r big sub good h).1]
  apply (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => le_max_right ..)).trans
  rw [sum_erase_eq_sub (mem_univ a),eq]
  change help univ _ - _ ≤ _
  rw [total r big sub good h]
  linarith only [le_max_left (capacity p q i j k w.2) (0:ℝ),screen]

theorem loose (skip : ∀ l ∈ W, l.val ≠ i)
    (screen : exposure p q i j k x w.2 ≤ capacity p q i j k w.2) :
    ∑ l ∈ W, toll p q i j k x w.2 l ≤ 1 :=
  bound r big sub good h skip (by linarith only [screen])

theorem double (skip : ∀ l ∈ W, l.val ≠ i) (screen : Screen p q i j k x w.2 1) :
    ∑ l ∈ W, toll p q i j k x w.2 l ≤ 2 := by
  apply bound r big sub good h skip
  have d := (measure r big sub good h).1
  unfold Screen at screen
  norm_num at screen
  linarith only [screen,d]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchAnchor
