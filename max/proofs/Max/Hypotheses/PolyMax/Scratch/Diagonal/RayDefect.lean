import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAmplitude
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBad

/-! # The residual must have both cancellation and a large normal response

Remove positions without severe field cancellation. Optionally first
remove all positions where the actual chart normal already pays through
the radial source directions. Every charge below is an absolute count
integral on a Borel set of physical positions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDefect

open Electrostatics Level RayAtlas RayIntegral RayCoordinate RayAmplitude RayBad
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {B : ℝ} {S : Set Space}

def hard (p : Fin n → Space) (q : Fin n → ℝ) (B : ℝ) (S : Set Space) :=
  S ∩ {x | bearing p q x ∈ RayBudget.square ∧ cancels p q B x}

theorem sub (p : Fin n → Space) (q : Fin n → ℝ) (B : ℝ) (S : Set Space) :
    hard p q B S ⊆ S := inter_subset_left

theorem measurable (p : Fin n → Space) (q : Fin n → ℝ) (B : ℝ) (ms : MeasurableSet S) :
    MeasurableSet (hard p q B S) := by
  have hf := RayReached.field_measurable p q
  have hb : Measurable (bearing p q) := by unfold bearing RayAngle.angle; fun_prop
  have sq : MeasurableSet (RayBudget.square) := measurableSet_Ioo.prod measurableSet_Ioo
  apply ms.inter
  apply (sq.preimage hb).inter
  change MeasurableSet {x | cancels p q B x}
  rw [show {x | cancels p q B x} = ⋃ i, {x | B * ‖field p q x‖ < amp p q x i} by
    ext; simp [cancels]]
  exact MeasurableSet.iUnion fun i => measurableSet_lt (measurable_const.mul hf.norm)
    (show Measurable (fun x => amp p q x i) by unfold amp; fun_prop)

theorem remove (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (mass : (∑ i, q i) ≠ 0)
    (subS : S ⊆ Domain p q) (b : 0 ≤ B) (A : Atlas S) :
    RayApart.charge p q S ≤
      ENNReal.ofReal B ^ 2 * price n + RayApart.charge p q (hard p q B S) := by
  have ms : MeasurableSet S := A.cover ▸ MeasurableSet.iUnion A.measurable
  have mt := measurable p q B ms
  have cut := trim A sdiff_subset (ms.diff mt)
  rw [RayApart.charge,angular A subS RayBudget.measurable,
    RayApart.split A subS (sub p q B S) mt]
  apply add_le_add_left
  exact restricted hp hq mass (sdiff_subset.trans subS) b cut fun _ h inside large =>
    h.2 ⟨h.1,inside,large⟩

theorem ratio (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (mass : (∑ i, q i) ≠ 0)
    (i : Fin n) (b : 0 ≤ B) (s : Sample p q 0 z) :
    let V := RayApart.charge p q (hard p q B (RayReached.ends s))
    V ≤ m ∧ (m : ℝ≥0∞) ≤ n + 2 * (ENNReal.ofReal B ^ 2 * price n + V) := by
  obtain ⟨A⟩ := RayReached.charts hp hq i s
  obtain ⟨upper,lower⟩ := RayFinite.actual hp hq i s A
  rw [← angular A (RayReached.sub s) RayBudget.measurable] at upper lower
  exact ⟨(RayApart.mono _ _ (sub ..)).trans upper,lower.trans
    (add_le_add le_rfl (mul_le_mul_right (remove hp hq mass (RayReached.sub s) b A) 2))⟩

theorem both (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (mass : (∑ i, q i) ≠ 0)
    (i : Fin n) (b : 0 ≤ B) (s : Sample p q 0 z) (A : Atlas (RayReached.ends s)) :
    let V := RayApart.charge p q (hard p q B (failure p q B A))
    V ≤ m ∧ (m : ℝ≥0∞) ≤ n + 2 * (ENNReal.ofReal B * RayEstimate.price n +
      (ENNReal.ofReal B ^ 2 * price n + V)) := by
  obtain ⟨upper,lower⟩ := RayBad.actual hp hq i b s A
  have ss := RayReached.sub s
  have subF := RayBad.subset p q B A
  let C := trim A subF (RayBad.measurable ss B A)
  exact ⟨(RayApart.mono _ _ (sub ..)).trans upper,lower.trans
    (add_le_add le_rfl (mul_le_mul_right (add_le_add le_rfl
      (remove hp hq mass (subF.trans ss) b C)) 2))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDefect
