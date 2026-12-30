import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscMenu
import Max.Hypotheses.PolyMax.Diagonal.RayApart

/-! # Angular price for the full set of eligible positions

A bounded pointwise bill suffices. Centers, inverse choices, thresholds
and radii need no measurable selector. The lower integral also gives
a necessary count on the actual complementary set: subtract the constant
payment before integrating, so no additivity over an arbitrary partition
is required. No uniformity is claimed for the still unpaid population.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscArea

open Electrostatics Diagonal Diagonal.Level Diagonal.RaySurface Diagonal.RayReached
open Diagonal.RayIntegral Diagonal.RayPartition Diagonal.RayBudget
open BranchPairsRayOscMenu Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m k B : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {X : Plane → Fin k → Space} {b : Plane → Fin k → ℕ}

theorem charge (s : Sample p q 0 z)
    (bill : ∀ᵐ a : Plane ∂volume, ∑ i, (b a i + 1) ≤ B) :
    RayApart.charge p q (paid s X b) ≤ B := by
  calc
    _ ≤ ∫⁻ a, (B : ℝ≥0∞) * window a := by
      apply lintegral_mono_ae
      filter_upwards [bill] with a h
      exact mul_le_mul_left ((BranchPairsRayOscMenu.all s X b a).trans
        (Nat.cast_le.mpr h)) _
    _ = B := by rw [lintegral_const_mul _ RayBudget.measurable,unit,mul_one]

/-- No exception for contacts at chart boundaries or on exceptional rays
is hidden in the residual set. Only the pointwise bill is almost everywhere. -/
theorem residual (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (bill : ∀ᵐ a : Plane ∂volume, ∑ i, (b a i + 1) ≤ B) :
    (m : ℝ≥0∞) ≤ (n + 2*(B : ℝ≥0∞)) +
      2 * RayApart.charge p q (ends s \ paid s X b) := by
  let i : Fin n := ⟨0,NeZero.pos _⟩
  let U := ends s \ paid s X b
  have sub : paid s X b ⊆ ends s := fun _ h => h.1
  have h := side (RayBudget.lower hp hq i s fun _ _ e => ((fiber s).mpr e).1)
  have cmp : (∫⁻ a, (m : ℝ≥0∞) * window a) ≤
      ∫⁻ a, (n + 2*(B : ℝ≥0∞)) * window a + 2 * (number U (bearing p q) a * window a) := by
    apply lintegral_mono_ae
    filter_upwards [h,bill] with a lo hi
    rw [RayApart.plus p q sub] at lo
    have le := (BranchPairsRayOscMenu.all s X b a).trans (Nat.cast_le.mpr hi)
    have cost : (m : ℝ≥0∞) ≤ (n + 2*(B : ℝ≥0∞)) + 2 * number U (bearing p q) a := by
      apply lo.trans
      rw [mul_add,← add_assoc,add_right_comm]
      exact add_le_add_left (add_le_add_right (mul_le_mul_right le _) _) _
    simpa only [add_mul,mul_assoc] using mul_le_mul_left cost (window a)
  rwa [lintegral_add_left (measurable_const.mul RayBudget.measurable),
    lintegral_const_mul _ RayBudget.measurable,lintegral_const_mul _ RayBudget.measurable,
    lintegral_const_mul' 2 _ (by simp),unit,mul_one,mul_one] at cmp

theorem uniform (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (X : Plane → Fin k → Space) (J : ℕ) :
    RayApart.charge p q (paid s X (fun _ _ => J)) ≤ ↑(k*(J+1)) ∧
    (m : ℝ≥0∞) ≤ (n + 2*(↑(k*(J+1)) : ℝ≥0∞)) +
      2 * RayApart.charge p q (ends s \ paid s X (fun _ _ => J)) := by
  have bill : ∀ᵐ _a : Plane ∂volume, ∑ _i : Fin k, (J+1) ≤ k*(J+1) :=
    Filter.Eventually.of_forall fun _ => by simp
  exact ⟨charge s bill,residual hp hq s bill⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscArea
