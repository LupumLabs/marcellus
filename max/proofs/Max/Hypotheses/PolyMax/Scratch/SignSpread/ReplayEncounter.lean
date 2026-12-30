import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayOrdinary
import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayLeft
import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplaySheet

/-! # Actual events on the same descending reversal from 9/8

Both turns have a unique physical lift and an invertible augmented
linearization. The left regular branch reaches the central turn. No
regular starting point can arrive at the other turn along this reversal.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayEncounter

open Electrostatics Challenge Folds ReplaySites ReplayAxis ReplayTurn Set

set_option autoImplicit false
noncomputable section


open ReplayReach EndMap

variable {s : ℝ}

def U : ℝ := 9/8
def when (s : ℝ) := time U s
def shift (s : ℝ) := Prepared.time (q U) 0 (when s)
def path := Prepared.line p (q U) 0

theorem change (a : 1 ≤ demand s) (b : demand s ≤ U) :
    path (shift s) = (p,q (demand s)) := by
  rw [path,shift,Prepared.path,when,changed (by norm_num [U]) a b]

structure Event (s : ℝ) : Prop where
  lift : ∃! w, PhysicalSheet.Positive p (q (demand s)) (point s) w
  crit : Critical (path (shift s)) (point s) axis
  fold : Fold path (shift s) (point s) axis

theorem event (h : Inside s) (z : turn s = 0) (ne : speed s ≠ 0)
    (a : 1 ≤ demand s) (b : demand s ≤ U) : Event s := by
  have e := change a b
  have c : Critical (path (shift s)) (point s) axis := by
    rw [e]
    refine ⟨root h,ReplayKernel.norm,?_⟩
    change jacobian p (q (demand s)) (point s) axis = 0
    rw [ReplayOrdinary.matrix h z,ReplayKernel.ker,smul_zero]
  refine ⟨PhysicalSheet.unique.mpr (root h),c,(FoldCriterion.iff c).mpr ?_⟩
  change FoldOrdinary.Axis p (path (shift s)).2 (point s) axis ∧
    FoldHeight.radial p 0 (point s) axis ≠ 0 ∧
    FoldDetRate.cubic p (path (shift s)).2 (point s) axis ≠ 0
  rw [e,ReplayOrdinary.radial h]
  exact ⟨ReplayOrdinary.rank h z,div_ne_zero (by norm_num) (pow_ne_zero _ (sub_pos.mpr h.2).ne'),
    (ReplayOrdinary.cubic h z).trans_ne (mul_ne_zero (ReplayTurn.pos h).ne' ne)⟩

theorem reached : ∃ x, Ends p (q U) 0 x (when 0) (point 0) := by
  have big : 1 < U := by norm_num [U]
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc' (by norm_num : -(1:ℝ)/10 ≤ 0) ReplayLeft.cont
    (show U ∈ Icc (demand 0) (demand (-1/10)) from ⟨center.1.le.trans big.le,ReplayLeft.high.le⟩)
  have lo : a < 0 := ha.2.lt_of_ne (by rintro rfl; linarith [center.1])
  have sub : Ico a 0 ⊆ ReplayLeft.interval := fun _ h => ⟨ha.1.trans h.1,h.2.le⟩
  have ran : ∀ x ∈ Ico a 0, 1 ≤ demand x ∧ demand x ≤ U := by
    intro x hx
    have m := ReplayLeft.down.antitoneOn
    exact ⟨center.1.ge.trans (m (sub hx) ⟨by norm_num,le_rfl⟩ hx.2.le),
      (m ha (sub hx) hx.1).trans e.le⟩
  refine ⟨point a,reaches big e (show a ∈ Ico a 0 from ⟨le_rfl,lo⟩) ?_
    isPreconnected_Ico (ReplayLeft.cont.mono sub) ?_ ran⟩
  · rw [closure_Ico lo.ne]
    exact ⟨lo.le,le_rfl⟩
  exact fun x hx => ReplayLeft.regular (sub hx) hx.2 (ran x hx).1 (ran x hx).2

theorem refused (h : ReplayBracket.Band s) (z : turn s = 0) (e : Event s) :
    ¬∃ x, Ends p (q U) 0 x (when s) (point s) := by
  rintro ⟨x,a⟩
  have u : 0 < U := by norm_num [U]
  have d := FoldArrival.sign (active u 0) a e.crit e.fold
  have b := ReplayBracket.bounds h
  have k := ReplayBracket.inside h
  rw [when,changed u b.1.le b.2.le,ReplayOrdinary.radial k,ReplayOrdinary.cubic k z] at d
  have neg : -1/(1-s)^2 < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (pow_pos (sub_pos.mpr k.2) _)
  exact d.not_ge (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg u neg)
    (mul_neg_of_pos_of_neg (ReplayTurn.pos k) (ReplayBracket.negative h))).le

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayEncounter
