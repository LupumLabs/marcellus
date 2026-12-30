import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalSelect

/-! # Receiver payment forces both near-neutrality and significant slope

The net charge comes from exact equilibrium. To eliminate all
distance ratios, estimate the product of total transfer mass and
the selected label's charge before cancelling its distance.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalHub

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedLinear (J)
open JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointSignalSelect JointSignalFocus JointSignalSource JointSignalRank JointSignalPool
open JointDoseBalance (radial)
open Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j l : Fin n}
  {x v : Space} {k : Axis} {B t : ℝ}

variable [NeZero n] {a : ↥(senders j)}

def NearNeutral (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :=
  slopeAbs p q x * |∑ i, q i| ≤ n * fee p q x * |q j| ∧
    slopeAbs p q x^3 ≤ (12*n:ℝ)^3 * slope p q x * share p q x j^2

variable (h : Selected p q j x k m v i)
include h

theorem capNet :
    |∑ l, q l| * |radial p q j k x| ≤ n * |read (J p q x) k v| * tol (n+1) *
      JointBatchScale.mass p q j x univ := by
  have e := JointDoseBalance.total p q j k x
  rw [JointDoseSecant.column,h.root.2,map_zero,sub_zero,JointDoseBalance.hub] at e
  rw [← abs_mul,← e]
  have nn := JointSignalLimit.nonneg p q j x m
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun a _ =>
    JointSignalLimit.all h.quiet a.val).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,JointMixedStar.count]
  have low : ((n-1:ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  refine (mul_le_mul_of_nonneg_right low nn).trans ?_
  change (n:ℝ) * (2*(tol (m+n+2)*slope p q x^2 * JointBatchScale.mass p q j x univ)) ≤ _
  have pos : 0 ≤ JointBatchScale.mass p q j x univ :=
    sum_nonneg fun _ _ => (norm_nonneg _).trans (le_max_right ..)
  rw [← mul_assoc 2,← mul_assoc 2,JointSignalBudget.multiply]
  linarith only [mul_le_mul_of_nonneg_left h.seen
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (JointMixedRegularTest.pos (n+1)).le) pos)]

variable (big : Hub q j)
    (uses : slopeAbs p q x * |read (J p q x) k v| * dist x (p i) ≤
      12*n * |q i| * |radial p q j k x|)
include big uses

theorem neutral : slopeAbs p q x * |∑ l, q l| ≤ n * fee p q x * |q j| := by
  have hp := dist_pos.mpr (h.root.1 i)
  have hi := h.pos
  have step := mul_le_mul_of_nonneg_left (capNet h) (show 0 ≤ 12*n * |q i| by positivity)
  have prod := JointSignalDistance.many h.root.1 big i
  have cost := mul_le_mul_of_nonneg_left prod
    (show 0 ≤ 12*n*n * |read (J p q x) k v| * tol (n+1) by have := pos (n+1); positivity)
  apply le_of_mul_le_mul_right _ (mul_pos hi hp)
  unfold JointSignalSelect.fee
  linarith only [mul_le_mul_of_nonneg_right uses (abs_nonneg (∑ l, q l)),step,cost]

theorem strong : slopeAbs p q x^3 ≤ (12*n:ℝ)^3 * slope p q x * share p q x j^2 := by
  have hi := dist_pos.mpr (h.root.1 i)
  have hj := dist_pos.mpr (h.root.1 j)
  have cap : slopeAbs p q x ≤ 12*n * |q i| / (dist x (p i)*dist x (p j)^2) := by
    rw [le_div_iff₀ (by positivity : 0 < dist x (p i)*dist x (p j)^2)]
    apply le_of_mul_le_mul_right _ h.pos
    linarith only [mul_le_mul_of_nonneg_right uses (sq_nonneg (dist x (p j))),
      mul_le_mul_of_nonneg_left (point h.root.1 h.peak j) (show 0 ≤ 12*n * |q i| by positivity)]
  refine (pow_le_pow_left₀ (abs_nonneg _) cap 3).trans ?_
  have le : |q i|^3 ≤ (slope p q x * dist x (p i)^3) * |q j|^2 := by
    rw [show |q i|^3 = |q i| * |q i|^2 by ring]
    exact mul_le_mul (charge h.root.1 q i) (pow_le_pow_left₀ (abs_nonneg _) (big i) 2)
      (sq_nonneg _) (mul_nonneg h.sp.le (by positivity))
  unfold share
  field_simp
  linarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ (n:ℝ)^3 by positivity)]

theorem necessary : NearNeutral p q j x := ⟨neutral h big uses,strong h big uses⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalHub
