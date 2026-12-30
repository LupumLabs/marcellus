import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentZone
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentDebit

/-! # Debiting the grouped fold area from the reached integral

The same list of plans pays for both tests. Each plan contributes
one first derivative menu and one fold grid, independently of the
number of signed transfers. The remaining mass is no larger than
either older residual. No bound on that mass is asserted here.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentResidual

open Level RayAtlas RayReached RaySignedPlan RaySignedList RayMomentZone
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {n l m b d : ℕ} [NeZero n]
  {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space} {C D E : ℝ}

def rest (s : Sample p q 0 z) (A : Atlas (ends s)) (π : ι → Plan n l)
    (L b d : ℕ) (D : ℝ) :=
  RayMomentDebit.remaining s A (menu p q π) L b D (zone p q π L d)

def cost (n L b d k : ℕ) := RayFoldLoss.cost n L b + k * RayDipoleMenu.price n +
  price n L d k

theorem smaller (s : Sample p q 0 z) (A : Atlas (ends s)) (π : ι → Plan n l)
    (L b d : ℕ) (D : ℝ) :
    rest s A π L b d D ≤ RaySignedArea.rest s A (menu p q π) L b D :=
  (RayMomentDebit.split s A (RayMomentZone.isOpen p q π L d).measurableSet
    (menu p q π) L b D).1

theorem original (s : Sample p q 0 z) (A : Atlas (ends s)) (π : ι → Plan n l)
    (L b d : ℕ) (D : ℝ) :
    rest s A π L b d D ≤ RayFoldLoss.rest s A L b D :=
  (smaller s A π L b d D).trans (RaySignedList.smaller s A π L b D)

theorem actual (hc : RayFoldPhysical.Constants C b) (hd : RayClusterModel.Constants D)
    (he : RayMomentPhysical.Budget E d) (L : ℕ) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (live : (∑ i, q i) ≠ 0)
    (s : Sample p q 0 z) (A : Atlas (ends s)) (π : ι → Plan n l) :
    rest s A π L b d D ≤ m ∧
      (m : ℝ≥0∞) ≤ n + 2 * (cost n L b d (Fintype.card ι) + rest s A π L b d D) := by
  obtain ⟨up,lo⟩ := RaySignedList.actual hc hd L hp hq live s A π
  obtain ⟨low,high⟩ := RayMomentDebit.split s A
    (RayMomentZone.isOpen p q π L d).measurableSet (menu p q π) L b D
  have area := estimate he (RayReached.sub s) A π L
  rw [cost,Nat.cast_add,add_assoc _ (price n L d (Fintype.card ι) : ℝ≥0∞)]
  exact ⟨low.trans up,lo.trans (add_le_add le_rfl (mul_le_mul_right
    (add_le_add le_rfl (high.trans (add_le_add area le_rfl))) 2))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentResidual
