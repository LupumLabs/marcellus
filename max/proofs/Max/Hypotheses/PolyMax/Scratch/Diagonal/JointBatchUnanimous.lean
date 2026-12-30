import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchResponse

/-! # Add compatible normalized cofactor estimates

Every nonempty subset of a single agreeing roster is a
strict visible response. This argument uses only the start,
independently of what charge is available on the physical line.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchUnanimous

open Electrostatics Conditioned SignSpread.EventModel JointWeakDeleteGeneric
open JointWeakDeleteMerge (merge)
open JointWeakDeleteTips JointMixedStar JointOrderScale
open JointMixedRegularTest JointDosePower
open JointDoseSign (signed orient)
open JointBatchResponse JointBatchMerge JointBatchPay
open JointBatchProbe JointBatchSign Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x : Space} {k : Axis} {B V W : Finset ↥(senders j)} {a : ↥(senders j)}

omit [NeZero n] in
theorem less (m n : ℕ) : tol (m+n+2) < tol m := by
  have h : 1 < (2:ℝ)^(n+2) := one_lt_pow₀ (by norm_num) (by omega)
  rw [tol,tol,add_assoc,pow_add]
  exact inv_strictAnti₀ (by positivity) (lt_mul_of_one_lt_right (by positivity) h)

theorem visible {Q : Fin n → ℝ} (vi : Visible p q Q k m x) :
    Visible p q Q k (m+n+2) x :=
  (mul_le_mul_of_nonneg_right (less m n).le
    (pow_nonneg (JointMixedLinear.slope_nonneg ..) _)).trans vi

theorem each (r : Ready p q) (big : Hub q j) (off : ∀ l, x ≠ p l)
    (h : JointBridgeSection.Agree p q i a.val j x k m) :
    tol (m+n+2) * slope p q x ^ 2 * magnitude p (delta q j a) x <
      orient p q i j k x * signed p q j k x a.val ∧
      0 < minor p q (merge q i j) k x * signed p q j k x a.val := by
  have act := JointOrderPhysical.live r
    (show Directed q a.val j from ⟨(mem_erase.mp a.property).1,big _⟩)
  have live : ∃ l, q l ≠ 0 := ⟨j,r.prepared.active j⟩
  have sg := h.2.2
  rw [raw off q (merge q a.val j),mul_left_comm] at sg
  have yes := pos_of_mul_pos_right sg (safety off live act).pos.le
  refine ⟨?_,yes⟩
  have ok : 0 < orient p q i j k x * signed p q j k x a.val := oriented yes
  rw [← abs_of_pos ok,abs_mul,JointDoseSign.unit,one_mul]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (less m n) (pow_pos (slope_pos live off) _))
    (JointDoseCarry.positive off act))
      ((JointDoseCarry.normalized off live act k _).mp h.2.1)

theorem signal (r : Ready p q) (big : Hub q j) (off : ∀ l, x ≠ p l) (ne : B.Nonempty)
    (h : ∀ a ∈ B, JointBridgeSection.Agree p q i a.val j x k m) :
    Signal p q (send q j B) i j k (m+n+2) x := by
  have all := fun a ha => each r big off (h a ha)
  apply one off
  · have le := sum_lt_sum_of_nonempty ne fun a ha => (all a ha).1
    rw [← Finset.mul_sum,← Finset.mul_sum] at le
    apply le.trans_le
    simpa only [value,abs_mul,JointDoseSign.unit,one_mul] using
      le_abs_self (orient p q i j k x * value p q j k x B)
  rw [value,Finset.mul_sum]
  exact sum_pos (fun a ha => (all a ha).2) ne

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchUnanimous
