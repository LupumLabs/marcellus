import Navier.Analysis.ShearColumnPair

/-!
#. Recover the low transport from the full Fourier convolution

Insert the two unit roll modes, restore both pairs of diagonal scalar
coefficients and evaluate the shifted sums at the low waves. The shifts
come from putting the derivative on the output wave by incompressibility.
In these two rows the factor i is the only omitted multiplier.
-/

namespace Navier.Shear.Nonlinear.Column.Pair

open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

/-- Insert one real unit-wave pair into a velocity component. -/
def insertRoll (v : Index → ℂ) (d : Index) (x : ℂ) (k : Index) : ℂ :=
  if k = d then x else if k = -d then conj x else v k

/-- All fast scalar modes, with their four diagonal coefficients restored. -/
def fast (q : Index → ℂ) (p n : ℂ) (k : Index) : ℂ :=
  (if k = (1,1) then p else 0) + (if k = (-1,-1) then conj p else 0) +
  (if k = (1,-1) then n else 0) + (if k = (-1,1) then conj n else 0) + q k

private theorem single (v : Index → ℂ) (h j : Index) (w : ℂ) :
    HasSum (fun k => conj (v k) * (if k + h = j then w else 0)) (conj (v (j-h)) * w) := by
  refine (hasSum_ite_eq (j-h) (conj (v (j-h)) * w)).congr_fun fun k => ?_
  by_cases hk : k = j-h
  · simp [hk]
  simp [hk, ← eq_sub_iff_add_eq]

variable {y z q v : Index → ℂ} {D Y : ℝ}

private theorem restore (H : Tail q D) (hv : Summable fun k => ‖v k‖^2)
    (x p n : ℂ) (d h : Index) (hp : gap (d+h) < 3) (hm : gap (-d+h) < 3) :
    let w := insertRoll v d x
    HasSum (fun k => conj (w k) * fast q p n (k+h))
      (conj (w ((1,1)-h)) * p + conj (w ((-1,-1)-h)) * conj p +
        conj (w ((1,-1)-h)) * n + conj (w ((-1,1)-h)) * conj n + tail v q h) := by
  intro w
  have keep (k : Index) : conj (v k) * q (k+h) = conj (w k) * q (k+h) := by
    have zero (j : Index) (hj : gap j < 3) : q j = 0 :=
      by_contra fun hne => hj.not_ge (H.support _ hne)
    unfold w insertRoll
    split
    · rename_i hk
      rw [hk, zero _ hp, mul_zero, mul_zero]
    split
    · rename_i hk
      rw [hk, zero _ hm, mul_zero, mul_zero]
    rfl
  have main := ((((single w h (1,1) p).add (single w h (-1,-1) (conj p))).add
    (single w h (1,-1) n)).add (single w h (-1,1) (conj n))).add (H.summable hv h).hasSum
  refine main.congr_fun fun k => ?_
  simp only [fast, mul_add, keep]

/-- The diagonal dissipation equals the diagonal energy. -/
theorem Tail.fast_cost (H : Tail q D) (p n : ℂ) :
    HasSum (cost (fast q p n)) (2 * (‖p‖^2 + ‖n‖^2 + D)) := by
  have cap := ((((hasSum_ite_eq ((1,1) : Index) (‖p‖^2)).add
    (hasSum_ite_eq (-1,-1) (‖p‖^2))).add (hasSum_ite_eq (1,-1) (‖n‖^2))).add
    (hasSum_ite_eq (-1,1) (‖n‖^2))).add H.finite
  rw [show 2 * (‖p‖^2 + ‖n‖^2 + D) =
      ‖p‖^2 + ‖p‖^2 + ‖n‖^2 + ‖n‖^2 + 2 * D by ring]
  refine cap.congr_fun fun k => ?_
  have zero (j : Index) (hj : gap j < 3) : q j = 0 :=
    by_contra fun hne => hj.not_ge (H.support _ hne)
  by_cases hk : k = (1,1) ∨ k = (-1,-1) ∨ k = (1,-1) ∨ k = (-1,1)
  · have hz := zero k (by rcases hk with rfl | rfl | rfl | rfl <;> decide)
    rcases hk with rfl | rfl | rfl | rfl <;> norm_num [cost, gap, fast, hz]
  push Not at hk
  simp [cost, fast, hk]

private theorem roll_add (v : Index → ℂ) (hr : ∀ k, v (-k) = conj (v k))
    (d : Index) (hd : d ≠ -d) (hv : v d = 0) (x : ℂ) :
    HasSum (fun k => ‖insertRoll v d x k‖^2 - ‖v k‖^2) (‖x‖^2 + ‖x‖^2) := by
  refine ((hasSum_ite_eq d (‖x‖^2)).add (hasSum_ite_eq (-d) (‖x‖^2))).congr_fun fun k => ?_
  by_cases hk : k = d
  · simp [insertRoll, hk, hv, hd]
  by_cases hm : k = -d
  · simp [insertRoll, hm, hr, hv, Ne.symm hd]
  simp [insertRoll, hk, hm]

/-- With the two slots empty the energy budget splits orthogonally. -/
theorem Domain.roll_energy (H : Domain y z q Y D) (hy : y (0,1) = 0) (hz : z (1,0) = 0)
    (a b : ℂ) :
    HasSum (mass (insertRoll y (0,1) a) (insertRoll z (1,0) b))
      (2 * (‖a‖^2 + ‖b‖^2 + Y^2)) := by
  have h₁ := roll_add y H.real_y (0,1) (by decide) hy a
  have h₂ := roll_add z H.real_z (1,0) (by decide) hz b
  rw [show 2 * (‖a‖^2 + ‖b‖^2 + Y^2) = ‖a‖^2 + ‖a‖^2 + (‖b‖^2 + ‖b‖^2) + 2 * Y^2 by ring]
  refine ((h₁.add h₂).add H.energy).congr_fun fun k => ?_
  unfold mass
  ring

/-- Exact identification with the two infinite Fourier sums. The slot
a replaces y(0,1), and b replaces z(1,0). When these slots were zero
the total roll energy is exactly ‖a‖² + ‖b‖² + Y². -/
theorem Domain.convolution (H : Domain y z q Y D) (a b p n : ℂ) :
    transferSq a b y z q p n =
      ‖tail (insertRoll y (0,1) a) (fast q p n) (1,0)‖^2 +
      ‖tail (insertRoll z (1,0) b) (fast q p n) (0,1)‖^2 := by
  have hy : Summable fun k => ‖y k‖^2 :=
    .of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => le_add_of_nonneg_right
      (sq_nonneg ‖z k‖)) H.energy.summable
  have hz : Summable fun k => ‖z k‖^2 :=
    .of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => le_add_of_nonneg_left
      (sq_nonneg ‖y k‖)) H.energy.summable
  have yrow := (restore H.high hy a p n (0,1) (1,0) (by decide) (by decide)).tsum_eq
  have zrow := (restore H.high hz b p n (1,0) (0,1) (by decide) (by decide)).tsum_eq
  unfold transferSq
  conv_rhs =>
    unfold tail
    rw [yrow, zrow]
  have ey : y (-2,-1) = conj (y (2,1)) := H.real_y (2,1)
  have ez : z (-1,-2) = conj (z (1,2)) := H.real_z (1,2)
  norm_num [axial, outer, insertRoll, Prod.ext_iff, ey, ez, Prod.mk_sub_mk]
  congr 3 <;> ring

end
end Navier.Shear.Nonlinear.Column.Pair

/-- info: 'Navier.Shear.Nonlinear.Column.Pair.Domain.convolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Pair.Domain.convolution

/-- info: 'Navier.Shear.Nonlinear.Column.Pair.Domain.roll_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Pair.Domain.roll_energy

/-- info: 'Navier.Shear.Nonlinear.Column.Pair.Tail.fast_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Pair.Tail.fast_cost
