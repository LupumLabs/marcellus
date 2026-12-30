import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySlopeArea
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLayers
import Max.Hypotheses.PolyMax.Conditioned.Barrier

/-! # Reachable positions remaining after the all-scale estimate

The residual requires a large ratio of gap times unsigned slope to field.
At threshold nB this implies cancellation against a single source at
threshold B. One can independently remove the positions paid by the
actual tangent test. The integral left over counts only reachable folds
in the chosen open square with absolute multiplicity.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySlopeResidual

open Electrostatics Level Resolution.SplitScale RayAtlas RayIntegral RaySlopeArea RayBad
open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {B : ℝ} {S : Set Space}

def severe (p : Fin n → Space) (q : Fin n → ℝ) (B : ℝ) (S : Set Space) :=
  S ∩ {x | bearing p q x ∈ RayBudget.square ∧
    B * ‖field p q x‖ < gap p x * Conditioned.slope p q x}

theorem sub (p : Fin n → Space) (q : Fin n → ℝ) (B : ℝ) (S : Set Space) :
    severe p q B S ⊆ S := inter_subset_left

theorem measurable (p : Fin n → Space) (q : Fin n → ℝ) (B : ℝ) (ms : MeasurableSet S) :
    MeasurableSet (severe p q B S) := by
  have hf := RayReached.field_measurable p q
  have hb : Measurable (bearing p q) := by unfold bearing RayAngle.angle; fun_prop
  have sq : MeasurableSet (RayBudget.square) := measurableSet_Ioo.prod measurableSet_Ioo
  have hs : Measurable (Conditioned.slope p q) := by unfold Conditioned.slope; fun_prop
  exact ms.inter ((sq.preimage hb).inter (measurableSet_lt (measurable_const.mul hf.norm)
    ((RayLayers.gap_cont p).measurable.mul hs)))

theorem source (subS : S ⊆ Domain p q) (B : ℝ) :
    severe p q (n * B) S ⊆ RayDefect.hard p q B S := by
  rintro x ⟨mem,sq,high⟩
  refine ⟨mem,sq,?_⟩
  by_contra! small
  have bound (i) (_ : i ∈ Finset.univ) : RayCoordinate.amp p q x i ≤ B * ‖field p q x‖ :=
    le_of_not_gt fun h => small ⟨i,h⟩
  have le := Finset.sum_le_sum bound
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at le
  exact (not_lt_of_ge ((Conditioned.slope_le_amplitude
    (gap_pos (subS mem).1.1) (nearest p x)).trans le)) high

theorem remove (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (mass : (∑ i, q i) ≠ 0)
    (subS : S ⊆ Domain p q) (b : 1 ≤ B) (A : Atlas S) :
    RayApart.charge p q S ≤
      ENNReal.ofReal B ^ 2 * price n + RayApart.charge p q (severe p q B S) := by
  have ms : MeasurableSet S := A.cover ▸ MeasurableSet.iUnion A.measurable
  have mt := measurable p q B ms
  have cut := trim A sdiff_subset (ms.diff mt)
  rw [RayApart.charge,angular A subS RayBudget.measurable,
    RayApart.split A subS (sub p q B S) mt]
  apply add_le_add_left
  exact estimate hp hq mass (sdiff_subset.trans subS) b cut fun _ h inside =>
    le_of_not_gt fun high => h.2 ⟨h.1,inside,high⟩

theorem actual (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (mass : (∑ i, q i) ≠ 0)
    (i : Fin n) (b : 1 ≤ B) (s : Sample p q 0 z) :
    let V := RayApart.charge p q (severe p q B (RayReached.ends s))
    V ≤ m ∧ (m : ℝ≥0∞) ≤ n + 2 * (ENNReal.ofReal B ^ 2 * price n + V) := by
  obtain ⟨A⟩ := RayReached.charts hp hq i s
  obtain ⟨upper,lower⟩ := RayFinite.actual hp hq i s A
  rw [← angular A (RayReached.sub s) RayBudget.measurable] at upper lower
  exact ⟨(RayApart.mono _ _ (sub ..)).trans upper,lower.trans
    (add_le_add le_rfl (mul_le_mul_right (remove hp hq mass (RayReached.sub s) b A) 2))⟩

theorem both (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (mass : (∑ i, q i) ≠ 0)
    (i : Fin n) (b : 1 ≤ B) (s : Sample p q 0 z) (A : Atlas (RayReached.ends s)) :
    let V := RayApart.charge p q (severe p q B (failure p q B A))
    V ≤ m ∧ (m : ℝ≥0∞) ≤ n + 2 * (ENNReal.ofReal B * RayEstimate.price n +
      (ENNReal.ofReal B ^ 2 * price n + V)) := by
  obtain ⟨upper,lower⟩ := RayBad.actual hp hq i (zero_le_one.trans b) s A
  have ss := RayReached.sub s
  have subF := RayBad.subset p q B A
  let C := trim A subF (RayBad.measurable ss B A)
  exact ⟨(RayApart.mono _ _ (sub ..)).trans upper,lower.trans
    (add_le_add le_rfl (mul_le_mul_right (add_le_add le_rfl
      (remove hp hq mass (subF.trans ss) b C)) 2))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySlopeResidual
