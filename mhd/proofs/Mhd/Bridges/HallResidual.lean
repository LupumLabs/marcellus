import Mhd.Bridges.HallResidualArithmetic
import Mhd.Kyp.Hall.Locality.PhysicalAdjoint

/-!
# From extracted node charges to a physical exclusion

Each column uses the same positive denominator S. The lower endpoint
for the squared frequency has its own fixed denominator. The caller
supplies both enclosures and the exact cancelling reference columns.
-/

namespace Mhd.HallResidual
noncomputable section

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallResidual.hall_residual
open Mhd.Kyp.Hall.Model.Cycle Sampled Physical.Affine.Adjoint

structure Encloses (b : ResidualBounds) (lo : U32) (S y : ℝ) (r : Columns) : Prop where
  node : (lo.val:ℝ) ≤ scale*y
  u : S*|r.u| ≤ b.u.val
  p : S*|r.p| ≤ b.p.val
  w : S*|r.w| ≤ b.w.val
  v : S*|r.v| ≤ b.v.val

variable {b : ResidualBounds} {lo : U32} {out : U128} {S y : ℝ} {r : Columns}

private theorem expand (b : ResidualBounds) (lo : U32) :
    (numerator b lo : ℝ) = (9*b.u.val + 14*b.p.val + 7*b.v.val:ℝ)*scale +
      (14*scale - 5*lo.val:ℝ)*b.w.val := by
  have h : 5*lo.val ≤ 14*scale := by have := node_bound lo; omega
  rw [numerator,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h]
  push_cast
  rfl

theorem cost_bound (h : Encloses b lo S y r) (hs : 0 < S)
    (run : weighted_numerator b lo = ok out) :
    5*scale*S*cost y r.u r.p r.w r.v ≤ out.val := by
  obtain ⟨a,ha,hv⟩ := weighted_exact b lo
  rw [run] at ha
  cases ha
  rw [hv,expand]
  have hl : (lo.val:ℝ) ≤ scale := by exact_mod_cast node_bound lo
  have hp : (0:ℝ) ≤ scale := Nat.cast_nonneg _
  have hw : (0:ℝ) ≤ 14*scale - 5*lo.val := by linarith only [hp,hl]
  unfold cost
  linear_combination
    9 * mul_le_mul_of_nonneg_left h.u hp + 14 * mul_le_mul_of_nonneg_left h.p hp +
    7 * mul_le_mul_of_nonneg_left h.v hp + mul_le_mul_of_nonneg_left h.w hw +
    5 * mul_le_mul_of_nonneg_right h.node (mul_nonneg hs.le (abs_nonneg r.w))

/-- A mathematical sum of at most 2^26 returned charges fits in u128. -/
theorem sum_fits {n : ℕ} (hn : n ≤ 2^26) (b : Fin n → ResidualBounds)
    (lo : Fin n → U32) (out : Fin n → U128)
    (run : ∀ i, weighted_numerator (b i) (lo i) = ok (out i)) :
    ∑ i, (out i).val ≤ U128.max := by
  have h (i : Fin n) : (out i).val ≤ 44*scale*18446744073709551615 := by
    obtain ⟨a,ha,hv⟩ := weighted_exact (b i) (lo i)
    rw [run] at ha
    cases ha
    exact hv.trans_le (numerator_bound _ _)
  refine le_trans (Finset.sum_le_sum fun i _ => h i) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,U128.max_eq]
  exact (Nat.mul_le_mul_right _ hn).trans (by decide)

/-- The extracted computation supplies only the charge. Trace, cone
membership, reference moments and enclosure evidence remain explicit. -/
theorem radius_excluded {m R : ℕ} (hm : 3 ≤ m) {Z : Fin (m/2) → Multiplier}
    {H : Fin (m/2) → Columns} (hz : ∀ i, (Z i).PSD) (ht : 0 < totalTrace m Z)
    (hh : Moments m R H) (hs : 0 < S)
    (b : Fin (m/2) → ResidualBounds) (lo : Fin (m/2) → U32) (out : Fin (m/2) → U128)
    (he : ∀ i, Encloses (b i) (lo i) S (gap (m := m) i) (residual m R Z H i))
    (run : ∀ i, weighted_numerator (b i) (lo i) = ok (out i))
    (hc : 5*scale*S*constant m Z + ∑ i, ((out i).val:ℝ) ≤ 0) :
    R < weakRadius m ∧ R < strictRadius m := by
  apply radius_lower hm
  apply residual_obstruction hm hz ht hh
  have hp : (0:ℝ) < 5*scale*S := by unfold scale; positivity
  rw [← mul_le_mul_iff_right₀ hp,mul_zero,mul_add,Physical.Affine.Adjoint.error,Finset.mul_sum]
  exact le_trans (add_le_add_right (Finset.sum_le_sum fun i _ => cost_bound (he i) hs (run i)) _) hc

end
end Mhd.HallResidual
