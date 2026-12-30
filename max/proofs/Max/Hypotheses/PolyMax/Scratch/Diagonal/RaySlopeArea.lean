import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySlope
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySpread

/-! # A common bound across every bias scale

At n distinct active sites with nonzero total charge, absolute angular
multiplicity on the critical set with gap times unsigned slope at most
B times the field norm costs 2^52 · 384n² · 4 · lineCost(n) · B² for B ≥ 1.
There is no dependence on the number of occupied spatial or field shells.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySlopeArea

open Electrostatics Resolution.SplitScale RaySlope RayAtlas RayIntegral RayPanels RayApart
open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {B : ℝ} {S : Set Space}

def price (n : ℕ) := 2^52 * (384 * n^2 * (4 * RayLines.cost n))

omit [NeZero n] in
theorem slots (n : ℕ) : Fintype.card (Label n) = 384 * n^2 := by
  simp only [Label,RayCompass.Choice,RayLengths.Index,RayCompass.Axis,
    Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_bool]
  ring

omit [NeZero n] in
theorem cast_price (n : ℕ) (b : 0 ≤ B) :
    ENNReal.ofReal (((Fintype.card RayCompass.Axis : ℝ) * (16777216 * B))^2) *
      ((Fintype.card (Label n) : ℝ≥0∞) * (4 * RayLines.cost n)) =
      ENNReal.ofReal B ^ 2 * price n := by
  rw [slots,show Fintype.card RayCompass.Axis = 4 by simp [RayCompass.Axis],
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat,price]
  push_cast
  ring

theorem estimate (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (sub : S ⊆ Domain p q) (b : 1 ≤ B) (A : Atlas S)
    (ok : ∀ x ∈ S, bearing p q x ∈ RayBudget.square →
      gap p x * Conditioned.slope p q x ≤ B * ‖field p q x‖) :
    charge p q S ≤ ENNReal.ofReal B ^ 2 * price n := by
  rw [RayApart.charge,angular A sub RayBudget.measurable,← cast_price n (zero_le_one.trans b)]
  apply RaySelect.area_le hp hq mass sub (menu p q) (sq_nonneg _) A
  intro j y hy inside
  obtain ⟨mem,_,hf⟩ := represented A j y hy
  have hs := A.sub j mem
  exact selected (sub hs) hf inside hq b (ok _ hs inside)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySlopeArea
