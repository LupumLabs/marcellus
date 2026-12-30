import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoRemote
import Max.Hypotheses.PolyMax.SignSpread.Rate

/-! # Fit the resolution cost into the physical no-signal gain

Allow a quarter of the available bits for outer charges.
The denominator depends only on the quartic estimate.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoRate

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointWeakDeleteGeneric JointMixedStar JointMixedNetwork JointMixedMate
open JointMixedColumns JointMixedGroup JointMixedGroupPrice JointOrderStar
open JointOrderReuse JointDoseUncovered JointDoseNet JointBatchNet JointBatchRemainder
open JointMixedRegularTest (tol)
open JointThreeExclude JointTwoCore JointTwoCount Finset
open JointSignalFocus (slopeAbs)
open JointSignalSelect (fee)
open JointSignalRank (leading)
open JointSignalGap (Far)
open JointSignalSource (share)
open JointTwoShell
open JointTwoRemote Filter
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R h H A b W : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {j i : Fin n} {T U V X : Finset Space} {F : Finset (Edge n)}
  {x y : Space} {k : Axis} {l : Fin n} {ι : Fin 2 ↪ Fin n}

def bits (D n : ℕ) := n/(16*(D+5))

def FitsBudget (n m b W : ℕ) :=
  24*n^4*2^(b+2*(W+1)+m) ≤ 2^n

theorem enough (D : ℕ) : ∀ᶠ n : ℕ in atTop,
    FitsBudget n (bits D n) (n/4) (need D (bits D n)) := by
  filter_upwards [SignSpread.Rate.poly 24 4 4 (by decide),
    eventually_ge_atTop (128*(D+5))] with n price high
  let m := bits D n
  have cost : m*(16*(D+5)) ≤ n := Nat.div_mul_le_self n _
  have middle : 4*(2*(need D m+1)+m) ≤ 2*n := by
    unfold need
    nlinarith
  apply (Nat.mul_le_mul_right _ price).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change n/4+(n/4+2*(need D m+1)+m) ≤ n
  omega

omit [NeZero n] in
theorem allow (sp : 0 < slope p q x) (high : 2*tol m*slope p q x ≤ slopeAbs p q x)
    (budget : FitsBudget n m b W) : Allow p q x b W := by
  have c : 24*(n:ℝ)^4*2^(b+2*(W+1)+m) ≤ 2^n := by
    unfold FitsBudget at budget
    exact_mod_cast budget
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left high (sq_nonneg (tol (W+1))))
  rw [JointSignalSelect.fee]
  unfold tol
  have eq : 2^(b+2*(W+1)+m) = (2:ℝ)^b*(2^(W+1))^2*2^m := by
    rw [pow_add,pow_add,mul_comm 2 (W+1),pow_mul]
  rw [eq] at c
  rw [pow_succ (2:ℝ) n]
  field_simp
  linarith only [c,show 0 < (2:ℝ)^n by positivity]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoRate
