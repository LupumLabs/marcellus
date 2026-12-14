import Navier.CyclicTail.Capture.Funs
import Navier.CyclicTail.RemoteLoss

/-!
# One shared velocity budget

The captured test uses budget units of 10⁻⁸ and loss units of 10⁻¹⁸.
Its endpoint charges the largest permitted low part before the remote part.
-/

namespace Navier.CyclicTail

open Aeneas Aeneas.Std WP Result NavierCyclicTailCapture
open hom_poly.cyclic hom_poly.kernel
open scoped InnerProductSpace

set_option autoImplicit false

def velocityLoss (total low : ℕ) : ℕ :=
  let l := min low total
  let r := total - l
  7071070000 * l + r * (2200 + 163 * r)

/-- Every input returns the indicated status, including zero budgets and
low caps larger than the total. All arithmetic fits in the captured widths. -/
theorem check_velocity_loss_exact (b : VelocityBudget) (t : U64) :
    check_velocity_loss b t = ok
      (if 1000000 < b.total_cap.val then HomStatus.InvalidScale
       else if velocityLoss b.total_cap.val b.low_cap.val ≤ t.val
        then HomStatus.Ok else HomStatus.BracketFailed) := by
  unfold check_velocity_loss
  split
  next bad =>
    rw [if_pos (show 1000000 < b.total_cap.val from (UScalar.lt_equiv _ _).mp bad)]
  next good =>
    have total : b.total_cap.val ≤ 1000000 := (UScalar.le_equiv _ _).mp (le_of_not_gt good)
    rw [if_neg (not_lt.mpr total)]
    have low : ∃ l : U32, (if b.low_cap < b.total_cap then ok b.low_cap else ok b.total_cap)
        = ok l ∧ l.val = min b.low_cap.val b.total_cap.val := by
      split
      next h => exact ⟨_, rfl, (min_eq_left ((UScalar.lt_equiv _ _).mp h).le).symm⟩
      next h => exact ⟨_, rfl, (min_eq_right ((UScalar.le_equiv _ _).mp (le_of_not_gt h))).symm⟩
    obtain ⟨l, hl, lv⟩ := low
    obtain ⟨r, hr, rv, _⟩ := spec_imp_exists (U32.sub_spec (x := b.total_cap) (y := l)
      (by rw [lv]; exact min_le_right _ _))
    have rb : (UScalar.cast .U128 r).val ≤ 1000000 := by rw [U32.cast_U128_val_eq, rv]; omega
    have lb : (UScalar.cast .U128 l).val ≤ 1000000 := by rw [U32.cast_U128_val_eq, lv]; omega
    obtain ⟨a, ha, av⟩ := spec_imp_exists (U128.mul_spec (x := 7071070000#u128)
      (y := UScalar.cast .U128 l)
      (by rw [U128.max_eq, show (7071070000#u128).val = 7071070000 from rfl]; omega))
    rw [show (7071070000#u128).val = 7071070000 from rfl] at av
    obtain ⟨p, hp, pv⟩ := spec_imp_exists (U128.mul_spec (x := 163#u128)
      (y := UScalar.cast .U128 r)
      (by rw [U128.max_eq, show (163#u128).val = 163 from rfl]; omega))
    rw [show (163#u128).val = 163 from rfl] at pv
    obtain ⟨q, hq, qv⟩ := spec_imp_exists (U128.add_spec (x := 2200#u128) (y := p)
      (by rw [U128.max_eq, show (2200#u128).val = 2200 from rfl]; omega))
    rw [show (2200#u128).val = 2200 from rfl] at qv
    have bound := Nat.mul_le_mul rb (show q.val ≤ 163002200 by omega)
    obtain ⟨z, hz, zv⟩ := spec_imp_exists (U128.mul_spec (x := UScalar.cast .U128 r) (y := q)
      (bound.trans (by rw [U128.max_eq]; decide)))
    obtain ⟨w, hw, wv⟩ := spec_imp_exists (U128.add_spec (x := a) (y := z)
      (by rw [U128.max_eq]; omega))
    simp only [hl, hr, lift, bind_tc_ok, ha, hp, hq, hz, hw, UScalar.le_equiv,
      wv, av, zv, qv, pv, U32.cast_U128_val_eq, rv, lv, U64.cast_U128_val_eq, velocityLoss]
    split <;> rfl

theorem check_velocity_loss_iff (b : VelocityBudget) (t : U64) :
    check_velocity_loss b t = ok HomStatus.Ok ↔ b.total_cap.val ≤ 1000000 ∧
      velocityLoss b.total_cap.val b.low_cap.val ≤ t.val := by
  rw [check_velocity_loss_exact, Result.ok.injEq]
  split_ifs <;> simp <;> omega

open RemoteLoss

/-- Charge any unused budget at the remote rate. Moving budget from the
remote part to the low part increases the cost throughout this interval. -/
theorem velocity_allocation {L H l r : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hr : 0 ≤ r) (low : L ≤ l) (total : L + H ≤ l + r) (scale : l + r ≤ 1 / 100) :
    h * L + 22 / 100000000 * H + 163 / 100 * H ^ 2 ≤
      h * l + 22 / 100000000 * r + 163 / 100 * r ^ 2 := by
  let rate := 22 / 100000000 + 163 / 100 * (H + r)
  have nonneg : 0 ≤ rate := by unfold rate; positivity
  have cheap : rate ≤ h := by
    unfold rate h
    linarith only [hL, low, total, scale]
  unfold rate at nonneg cheap
  linarith only [mul_le_mul_of_nonneg_left total nonneg,
    mul_le_mul_of_nonneg_left low (sub_nonneg.mpr cheap)]

/-- Successful integer comparison bounds all true splits below both caps. -/
theorem velocity_loss_bound (b : VelocityBudget) (t : U64)
    (run : check_velocity_loss b t = ok HomStatus.Ok)
    {L H : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    (low : L ≤ b.low_cap.val / (10 : ℝ) ^ 8)
    (total : L + H ≤ b.total_cap.val / (10 : ℝ) ^ 8) :
    H ≤ 1 / 100 ∧ h * L + 22 / 100000000 * H + 163 / 100 * H ^ 2 ≤
      t.val / (10 : ℝ) ^ 18 := by
  obtain ⟨scale, price⟩ := (check_velocity_loss_iff b t).mp run
  let l := min b.low_cap.val b.total_cap.val
  let r := b.total_cap.val - l
  have scale' : (b.total_cap.val : ℝ) ≤ 1000000 := by exact_mod_cast scale
  have cap : (b.total_cap.val : ℝ) / 10 ^ 8 ≤ 1 / 100 := by linarith only [scale']
  have low' : L ≤ (l : ℝ) / 10 ^ 8 := by
    unfold l
    rw [Nat.cast_min, ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 10 ^ 8)]
    exact le_min low (by linarith only [total, hH])
  have sum : (l : ℝ) / 10 ^ 8 + (r : ℝ) / 10 ^ 8 = b.total_cap.val / (10 : ℝ) ^ 8 := by
    rw [← add_div, ← Nat.cast_add, show l + r = b.total_cap.val from
      Nat.add_sub_of_le (min_le_right _ _)]
  have endpoint : 7071070000 * (l : ℝ) + r * (2200 + 163 * (r : ℝ)) ≤ (t.val : ℝ) := by
    change 7071070000 * l + r * (2200 + 163 * r) ≤ t.val at price
    exact_mod_cast price
  refine ⟨by linarith only [total, hL, cap], ?_⟩
  refine (velocity_allocation hL hH (r := (r : ℝ) / 10 ^ 8)
    (by positivity) low' (by rw [sum]; exact total) (by rw [sum]; exact cap)).trans ?_
  unfold h
  linarith only [endpoint]

/-- A true low operator may have either sign. Its norm is charged against L,
while H scales the normalized remote perturbation. -/
theorem floor_of_velocity_loss {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    {A P Q V E : T →L[ℝ] T} {u : T} {β L H : ℝ}
    (b : VelocityBudget) (t : U64) (run : check_velocity_loss b t = ok HomStatus.Ok)
    (ref : Reference A P Q u β) (pert : Perturbation P Q V u (22 / 100000000))
    (hL : 0 ≤ L) (hH : 0 ≤ H)
    (low : L ≤ b.low_cap.val / (10 : ℝ) ^ 8)
    (total : L + H ≤ b.total_cap.val / (10 : ℝ) ^ 8)
    (charge : ‖E‖ ≤ h * L) (x : T) :
    (β - t.val / (10 : ℝ) ^ 18) * ‖x‖ ^ 2 ≤ ⟪(A + H • V + E) x, x⟫_ℝ := by
  obtain ⟨hmax, loss⟩ := velocity_loss_bound b t run hL hH low total
  have remote := floor_eleven ref pert hH hmax x
  have err := (abs_real_inner_le_norm (E x) x).trans
    (mul_le_mul_of_nonneg_right ((E.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right charge (norm_nonneg x))) (norm_nonneg x))
  rw [add_apply, inner_add_left]
  linarith only [remote, (abs_le.mp err).1, mul_le_mul_of_nonneg_right loss (sq_nonneg ‖x‖)]

end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.check_velocity_loss_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.check_velocity_loss_exact

/-- info: 'Navier.CyclicTail.floor_of_velocity_loss' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.floor_of_velocity_loss
