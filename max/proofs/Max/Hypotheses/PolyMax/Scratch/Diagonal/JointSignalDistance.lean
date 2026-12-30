import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalSource

/-! # Distance and charge bounds for large physical columns

The mixed bound couples the force of one donor to the
charge of any other label at its own distance. No global
ratio of largest to smallest distances is needed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalDistance

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear (J)
open JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointSignalSource JointSignalRank JointSignalPool
open JointDoseBalance (radial)
open Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j l : Fin n}
  {x v : Space} {k : Axis} {B t : ℝ}

variable [NeZero n] {a : ↥(senders j)}

theorem nonneg (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (i : Fin n) :
    0 ≤ size p q j x i := (norm_nonneg _).trans (le_max_right ..)

variable (off : ∀ i, x ≠ p i) (big : Hub q j)
include off big

theorem finer (a : ↥(senders j)) :
    ∃ d : ℝ, 0 < d ∧ d ≤ dist x (p a.val) ∧ size p q j x a.val ≤ 2*slope p q x*d ∧
      size p q j x a.val ≤ 2*|q a.val|/d^2 := by
  obtain ⟨d,hp,le,low,hi⟩ := distance off big a
  refine ⟨d,hp,le,hi.trans ?_,hi⟩
  rw [div_le_iff₀ (by positivity : 0 < d^2)]
  linarith only [low]

theorem radius (a : ↥(senders j)) : size p q j x a.val ≤ 2*slope p q x*dist x (p a.val) := by
  obtain ⟨d,hp,le,low,hi⟩ := finer off big a
  exact low.trans (mul_le_mul_of_nonneg_left le
    (mul_nonneg (by norm_num) (JointMixedLinear.slope_nonneg ..)))

theorem cube (a : ↥(senders j)) : size p q j x a.val^3 ≤ (2*slope p q x)^2 * (2*|q a.val|) := by
  obtain ⟨d,hp,le,low,hi⟩ := finer off big a
  rw [pow_succ]
  refine (mul_le_mul (pow_le_pow_left₀ (nonneg ..) low 2) hi (nonneg ..)
    (sq_nonneg _)).trans_eq ?_
  field_simp

theorem mixed (a : ↥(senders j)) (i : Fin n) :
    size p q j x a.val * |q i| ≤ 2 * slope p q x * |q j| * dist x (p i) := by
  obtain ⟨d,hp,le,low,hi⟩ := finer off big a
  have sp := JointMixedLinear.slope_nonneg p q x
  rcases le_total d (dist x (p i)) with h|h
  · have cap := low.trans (mul_le_mul_of_nonneg_left h (by positivity))
    exact (mul_le_mul cap (big i) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hd := dist_pos.mpr (off i)
  have inc := (big a.val)
  refine (mul_le_mul hi (charge off q i) (abs_nonneg _) (by positivity)).trans ?_
  have step : 2*|q a.val|/d^2 ≤ 2*|q j|/dist x (p i)^2 := by gcongr
  refine (mul_le_mul_of_nonneg_right step (by positivity)).trans_eq ?_
  field_simp

theorem many (i : Fin n) :
    JointBatchScale.mass p q j x univ * |q i| ≤
      n * (2*slope p q x * |q j| * dist x (p i)) := by
  rw [JointBatchScale.mass,Finset.sum_mul]
  refine (sum_le_sum fun a _ => mixed off big a i).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  have hn := JointBatchRoster.card j
  have sp := JointMixedLinear.slope_nonneg p q x
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalDistance
