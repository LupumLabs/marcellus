import Max.Hypotheses.PolyMax.Diagonal.RayFinite
import Max.Hypotheses.PolyMax.Diagonal.JointDepth

/-! # Payment on every resolved position, including all reached folds

At d bits the unpaid integral consists precisely of the reached
directions in the unit square where the field norm is smaller than
the unsigned nearest-site slope scale times 2⁻ᵈ. No assumption is
made on the signs, dipole, cubic or accessibility of other points.
-/
namespace Max.Hypotheses.PolyMax.Diagonal.JointBitLoss

open Electrostatics RaySurface RayAtlas RayIntegral JointDepth RaySpatial
open Level Resolution.SplitScale Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {S : Set Space}

def layer (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) :=
  {x | gap p x * Conditioned.slope p q x ≤ (2:ℝ)^d * ‖field p q x‖}

theorem measured (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) :
    MeasurableSet (layer p q d) := by
  have hs : Measurable (Conditioned.slope p q) := by unfold Conditioned.slope; fun_prop
  exact measurableSet_le ((RayLayers.gap_cont p).measurable.mul hs)
    (measurable_const.mul (RayReached.field_measurable p q).norm)

theorem charge (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (M : Models p q (d+3)) (sub : S ⊆ Domain p q) (A : Atlas S) :
    mass p q A (layer p q d) ≤ (budget n d : ℝ≥0∞) := by
  have ms : MeasurableSet S := A.cover ▸ MeasurableSet.iUnion A.measurable
  rw [RaySpatial.apply A sub (measured ..)]
  exact polynomial hp hq M (inter_subset_left.trans sub)
    (trim A inter_subset_left (ms.inter (measured ..))) fun _ h _ => h.2

theorem remove (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (M : Models p q (d+3)) (sub : S ⊆ Domain p q) (A : Atlas S) :
    RayApart.charge p q S ≤ (budget n d : ℝ≥0∞) +
      RayApart.charge p q (RaySlopeResidual.severe p q (2^d) S) := by
  have ms : MeasurableSet S := A.cover ▸ MeasurableSet.iUnion A.measurable
  have mt := RaySlopeResidual.measurable p q (2^d) ms
  let cut := trim A sdiff_subset (ms.diff mt)
  rw [RayApart.charge,angular A sub RayBudget.measurable,
    RayApart.split A sub (RaySlopeResidual.sub ..) mt]
  exact add_le_add_left (polynomial hp hq M (sdiff_subset.trans sub) cut fun _ h sq =>
    le_of_not_gt fun high => h.2 ⟨h.1,sq,high⟩) _

theorem actual {m : ℕ} {z : Fin m → Space} (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (M : Models p q (d+3)) (s : Sample p q 0 z) :
    let V := RayApart.charge p q (RaySlopeResidual.severe p q (2^d) (RayReached.ends s))
    V ≤ m ∧ (m : ℝ≥0∞) ≤ n + 2 * ((budget n d : ℝ≥0∞) + V) := by
  obtain ⟨A⟩ := RayReached.charts hp hq 0 s
  obtain ⟨upper,lower⟩ := RayFinite.actual hp hq 0 s A
  rw [← angular A (RayReached.sub s) RayBudget.measurable] at upper lower
  exact ⟨(RayApart.mono _ _ (RaySlopeResidual.sub ..)).trans upper,lower.trans
    (add_le_add le_rfl (mul_le_mul_right (remove hp hq M (RayReached.sub s) A) 2))⟩

end
end Max.Hypotheses.PolyMax.Diagonal.JointBitLoss
