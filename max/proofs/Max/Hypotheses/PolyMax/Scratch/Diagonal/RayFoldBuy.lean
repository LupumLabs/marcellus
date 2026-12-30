import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldHard

/-! # One area bound for the union of the inexpensive cases

There are two costs. The spatial fold and support balls cost a common
three-dimensional grid. All points satisfying at least one cancellation
test cost a two-dimensional angular comparison. Both prices apply to
the actual reached positions, and count full multiplicities there.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldBuy

open Level RayAtlas RayReached RayFoldHard RayClusterLoss MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m b : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {C D : ℝ} {z : Fin m → Space}

def base (n : ℕ) := RaySlopeArea.price n + RayDipoleMenu.price n

def price (n L b : ℕ) :=
  RayFoldZone.price n L b + RayClusterLine.price n L + (2^L)^2 * base n

theorem cancel (L : ℕ) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (live : (∑ i, q i) ≠ 0) (s : Sample p q 0 z) (A : Atlas (ends s)) :
    RaySpatial.mass p q A {x | weight L ≤ best p q x} ≤ ((2^L)^2 * base n : ℕ) := by
  have le := mul_meas_ge_le_lintegral (μ := RaySpatial.mass p q A)
    (RayClusterLoss.measurable p q) (weight L)
  rw [base,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add]
  apply (ENNReal.inv_mul_le_iff (by positivity) (by finiteness)).mp
  exact le.trans (estimate hp hq live (sub s) A)

theorem actual (hc : RayFoldPhysical.Constants C b) (hd : RayClusterModel.Constants D)
    (L : ℕ) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (live : (∑ i, q i) ≠ 0)
    (s : Sample p q 0 z) :
    RayApart.charge p q (ends s ∩ bought p q L b D) ≤ price n L b := by
  obtain ⟨A⟩ := charts hp hq 0 s
  rw [← RaySpatial.apply A (sub s) (RayFoldHard.measurable ..),price,
    Nat.cast_add,Nat.cast_add]
  apply (measure_union_le _ _).trans
  apply add_le_add _ (cancel L hp hq live s A)
  apply (measure_union_le _ _).trans
  exact add_le_add (RayFoldZone.estimate hc ⟨0,hq 0⟩ (sub s) A L)
    (RayClusterLine.mass hd ⟨0,hq 0⟩ L s A)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldBuy
