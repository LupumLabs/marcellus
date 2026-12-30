import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayEncounter

/-! # A single reversal separates critical positions from reached positions

At the same four sites start the first charge at 9/8 and reverse it.
Two distinct early events share the kernel axis, radial direction and
Jacobian up to positive scaling. Their oriented cubics have opposite
signs. Only the later of these two events can receive original starts.
This is a refusal test for counting the entire discriminant. It makes
no claim of duplicate reached folds on a maximizing table.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayBoth

open Electrostatics ReplaySites ReplayAxis ReplayTurn ReplayEncounter

set_option autoImplicit false
noncomputable section


open ReplayBracket EndMap FoldDetRate

def J (s : ℝ) := jacobian p (q (demand s)) (point s)
def Q (s : ℝ) := cubic p (q (demand s)) (point s) axis

structure Pair (s : ℝ) : Prop where
  location : Band s
  zero : turn s = 0
  different : point s ≠ point 0
  order : 0 < (when s:ℝ) ∧ (when s:ℝ) < (when 0:ℝ) ∧ (when 0:ℝ) = 1/18
  first : Event s
  second : Event 0
  sameRay : FoldResponse.direction p 0 (point s) = FoldResponse.direction p 0 (point 0)
  sameShape : ∃ c : ℝ, 0 < c ∧ ∀ v, J s v = c • J 0 v
  orientation : Q s < 0 ∧ 0 < Q 0
  empty : ¬∃ x, Ends p (q U) 0 x (when s) (point s)
  occupied : ∃ x, Ends p (q U) 0 x (when 0) (point 0)

theorem both : ∃ s, Pair s := by
  obtain ⟨s,h,z⟩ := exists_turn
  have k := inside h
  have a := bounds h
  have b : Inside 0 := near.self_of_nhds
  have y : turn 0 = 0 := by norm_num [turn,radius]
  have e := event k z (negative h).ne a.1.le a.2.le
  have f := event b y (by norm_num [speed]) center.1.ge
    (show demand 0 ≤ U by rw [center.1]; norm_num [U])
  refine ⟨s,⟨h,z,?_,?_,e,f,?_,?_,?_,refused h z e,reached⟩⟩
  · intro eq
    have t : s = 0 := congrArg (fun v : Space => v 0) eq
    linarith [h.1]
  · have u : 0 < U := by norm_num [U]
    have hi : demand 0 ≤ U := by rw [center.1]; norm_num [U]
    rw [when,when,ReplayReach.value u a.1.le a.2.le,ReplayReach.value u center.1.ge hi,
      center.1]
    unfold U
    constructor
    · exact div_pos (sub_pos.mpr a.2) (by norm_num)
    constructor
    · exact div_lt_div_of_pos_right (sub_lt_sub_left a.1 _) (by norm_num)
    norm_num
  · rw [ReplayOrdinary.direction k,ReplayOrdinary.direction b]
  · refine ⟨_,inv_pos.mpr (pow_pos (radius_pos s) 5),fun v => ?_⟩
    simpa only [J,center.1] using ReplayOrdinary.matrix k z v
  unfold Q
  rw [ReplayOrdinary.cubic k z,ReplayOrdinary.cubic b y]
  exact ⟨mul_neg_of_pos_of_neg (ReplayTurn.pos k) (negative h),
    mul_pos (ReplayTurn.pos b) (by norm_num [speed])⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayBoth
