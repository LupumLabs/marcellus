import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayMenu

/-! # Angular payment for covered positions and the severe remainder

Almost every direction of nonzero weight may choose its own menu
and its own uncovered set. Only their pointwise budgets survive the
integration. No measurability of these choices or disjointness among
the frames is used. The integral of the remaining multiplicity is
kept explicitly, including when it is infinite.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayIntegral

open Electrostatics Diagonal Diagonal.Level Diagonal.RaySurface Diagonal.RayAtlas
open Diagonal.RayAngle Diagonal.RayIntegral Diagonal.RayPartition Diagonal.RayReached
open HeightApolloniusOrientation HeightApolloniusRayMenu Set MeasureTheory Filter
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m b d l : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {s : Sample p q 0 z} {S U : Set Space} {w r : Plane → ℝ≥0∞}

def Covered (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space) (b d l : ℕ)
    (w : Plane → ℝ≥0∞) :=
  ∀ᵐ a : Plane ∂volume, w a ≠ 0 →
    ∃ L : Finset (Frame n b d), L.card ≤ l ∧ S ∩ bearing p q ⁻¹' {a} ⊆ pool p L

def Remainder (s : Sample p q 0 z) (b d l : ℕ) (w r : Plane → ℝ≥0∞) :=
  ∀ᵐ a : Plane ∂volume, w a ≠ 0 →
    ∃ (L : Finset (Frame n b d)) (U : Set Space), L.card ≤ l ∧
      (ends s \ U) ∩ bearing p q ⁻¹' {a} ⊆ pool p L ∧ number U (bearing p q) a ≤ r a

theorem area_le (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (A : Atlas S) (sub : S ⊆ ends s) (hw : Measurable w) (hit : Covered p q S b d l w) :
    area A (bearing p q) w ≤ cost n b d l * ∫⁻ a, w a := by
  obtain ⟨B⟩ := exists_atlas hp hq i
  rw [← angular A (sub.trans (RayReached.sub s)) hw,← lintegral_const_mul _ hw]
  apply lintegral_mono_ae
  filter_upwards [RayPanels.generic B,hit] with a ok offered
  by_cases zero : w a = 0
  · simp [zero]
  obtain ⟨L,len,fit⟩ := offered zero
  apply mul_le_mul_left
  exact (reading s sub ok fit).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ len))

theorem deficit (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (loss : Remainder s b d l w r) :
    ∀ᵐ a : Plane ∂volume, w a ≠ 0 →
      (m : ℝ≥0∞) ≤ n + 2 * ((cost n b d l : ℝ≥0∞) + r a) := by
  obtain ⟨B⟩ := exists_atlas hp hq i
  have need := RayBudget.lower hp hq i s (S := ends s) fun _ _ h => ((fiber s).mpr h).1
  filter_upwards [RayBudget.side need,RayPanels.generic B,loss] with a low ok offered nonzero
  obtain ⟨L,U,len,fit,rest⟩ := offered nonzero
  refine low.trans (add_le_add le_rfl (mul_le_mul_right ?_ _))
  exact (HeightApolloniusRayMenu.split s ok fit).trans
    (add_le_add (Nat.cast_le.mpr (Nat.mul_le_mul_right _ len)) rest)

theorem charge (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (hw : Measurable w) (unit : ∫⁻ a, w a = 1) (loss : Remainder s b d l w r) :
    (m : ℝ≥0∞) ≤ n + 2 * ((cost n b d l : ℝ≥0∞) + ∫⁻ a, r a * w a) := by
  have h : (∫⁻ a, (m : ℝ≥0∞) * w a) ≤
      ∫⁻ a, (n : ℝ≥0∞) * w a + 2 * ((cost n b d l : ℝ≥0∞) * w a + r a * w a) := by
    apply lintegral_mono_ae
    filter_upwards [deficit hp hq i loss] with a low
    by_cases zero : w a = 0
    · simp [zero]
    simpa only [add_mul,mul_assoc] using mul_le_mul_left (low zero) (w a)
  rwa [lintegral_add_left (measurable_const.mul hw),lintegral_const_mul _ hw,
    lintegral_const_mul _ hw,lintegral_const_mul' 2 _ (by simp),
    lintegral_add_left (measurable_const.mul hw),lintegral_const_mul _ hw,unit,mul_one,
    mul_one,mul_one] at h

theorem uncovered (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (A : Atlas U) (sub : U ⊆ Domain p q) (hw : Measurable w) (unit : ∫⁻ a, w a = 1)
    (hit : Covered p q (ends s \ U) b d l w) :
    (m : ℝ≥0∞) ≤ n + 2 * ((cost n b d l : ℝ≥0∞) + area A (bearing p q) w) := by
  rw [← angular A sub hw]
  apply charge hp hq i hw unit (s := s)
  filter_upwards [hit] with a ok nz
  obtain ⟨L,len,fit⟩ := ok nz
  exact ⟨L,U,len,fit,le_rfl⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayIntegral
