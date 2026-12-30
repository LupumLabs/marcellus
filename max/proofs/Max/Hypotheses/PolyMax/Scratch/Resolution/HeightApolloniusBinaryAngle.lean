import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryTable
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryMass

/-! # A positive angular remainder forces robust independent distance products

The input S can be any subset of attained terminal positions, including
a severe remainder defined after all endpoints are known. When its
angular charge exceeds the stated threshold, a positive outer measure
set of directions has the obstruction on the same bearing. No hypothesis
on measurability of the selected positions enters the implication.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryAngle

open Electrostatics Diagonal Diagonal.Level Diagonal.RaySurface Diagonal.RayAtlas
open Diagonal.RayAngle Diagonal.RayIntegral Diagonal.RayPartition Diagonal.RayReached
open HeightApolloniusBinaryRich HeightApolloniusRate HeightApolloniusRayTrace
open SignSpread.Rates Set MeasureTheory Filter
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m M d k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin M → Space}
  {s : Sample p q 0 z} {S : Set Space} {w : Plane → ℝ≥0∞} {D : ℕ → ℕ}

theorem charge (hw : Measurable w) (unit : ∫⁻ a, w a = 1)
    (big : (k : ℝ≥0∞) < ∫⁻ a, number S (bearing p q) a * w a) :
    ∃ᶠ a in ae volume, w a ≠ 0 ∧ (k : ℕ∞) < (S ∩ bearing p q ⁻¹' {a}).encard := by
  by_contra! small
  apply big.not_ge
  calc
    _ ≤ ∫⁻ a, (k : ℝ≥0∞) * w a := by
      apply lintegral_mono_ae
      filter_upwards [small] with a no
      by_cases zero : w a = 0
      · simp [zero]
      apply mul_le_mul_left
      simpa only [number,ENat.toENNReal_coe] using ENat.toENNReal_mono (no zero)
    _ = k := by rw [lintegral_const_mul _ hw,unit,mul_one]

theorem many (sub : Slow D) (hd : 0 < d) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : Fin n → Space) (q : Fin n → ℝ),
      Function.Injective p → (∀ i, q i ≠ 0) → ∀ (M : ℕ) (z : Fin M → Space)
        (s : Sample p q 0 z) S, S ⊆ ends s →
      ∀ w : Plane → ℝ≥0∞, Measurable w → (∫⁻ a, w a = 1) →
      ∀ u, depth n d/4 ≤ u → u ≤ depth n d →
      (↑(2^(u+2) : ℕ) : ℝ≥0∞) < (∫⁻ a, number S (bearing p q) a * w a) →
      ∃ᶠ a in ae volume, w a ≠ 0 ∧ RayDirection.Good p q (dir a) ∧
        (↑(2^(u+2) : ℕ) : ℕ∞) < (S ∩ bearing p q ⁻¹' {a}).encard ∧
        Rich p (S ∩ bearing p q ⁻¹' {a}) (D n) m u (2^u/n) := by
  filter_upwards [lane sub hd hm,eventually_ge_atTop 1] with n get pos
  intro p q hp hq M z s S inc w hw unit u lo hi big
  obtain ⟨A⟩ := exists_atlas hp hq ⟨0,pos⟩
  apply ((charge hw unit big).and_eventually (RayPanels.generic A)).mono
  rintro a ⟨⟨nz,large⟩,ok⟩
  refine ⟨nz,ok,large,get p q (some (dir a)) _ ?_ u lo hi large⟩
  intro y hy
  exact HeightApolloniusRayRate.lane_of_arrival
    (arrival ok (HeightApolloniusRayMenu.terminal s (inc hy.1) hy.2))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryAngle
