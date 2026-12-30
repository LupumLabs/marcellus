import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRows
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayApart

/-! # Height-independent control away from field cancellation

Suppose every single-source amplitude is at most B times the total
field norm. Its contribution to angular multiplicity, even over the
entire critical set where this holds, is bounded by a polynomial in n
times B². The nonzero total charge permits the uniform line estimate
also for lines missing all sites.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAmplitude

open Electrostatics RaySurface RayAtlas RayIntegral RayPanels RayBudget RayRelative RayWedge
open RayCoordinate RayRows RayApart
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {f : Plane → Space} {y : Plane} {B : ℝ} {S : Set Space}

def cancels (p : Fin n → Space) (q : Fin n → ℝ) (B : ℝ) (x : Space) :=
  ∃ i, B * ‖field p q x‖ < amp p q x i

def price (n : ℕ) := (n*4*48)^2 * ((n*3)^4 * (4 * RayLines.cost n))

theorem selected (live : ∀ i, q i ≠ 0) (i : Fin n) (h : f y ∈ Domain p q)
    (hf : ContDiffAt ℝ 1 f y) (inside : bearing p q (f y) ∈ square)
    (b : 0 ≤ B) (ok : ¬ cancels p q B (f y)) :
    RaySelect.Pays (pairs (table p q)) (((Fintype.card (Label n) : ℝ)*(48*B))^2)
      p q f y := by
  letI : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨C⟩ := exists_frame h.1.1 q i
  have low (j) : amp p q (f y) j ≤ B * ‖field p q (f y)‖ :=
    le_of_not_gt fun high => ok ⟨j,high⟩
  exact pay hf _ (slot C) _ (valid C live) (cap C h live inside b low) (rows C h live hf)

theorem cast_price (n : ℕ) (b : 0 ≤ B) :
    ENNReal.ofReal (((Fintype.card (Label n) : ℝ)*(48*B))^2) *
        ((Fintype.card (Index n × Index n) : ℝ≥0∞) * (4 * RayLines.cost n)) =
      ENNReal.ofReal B ^ 2 * price n := by
  simp only [Label,Index,Slot,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,price]
  rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]
  push_cast
  ring

theorem estimate (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (mass : (∑ i, q i) ≠ 0)
    (sub : S ⊆ Domain p q) (b : 0 ≤ B) (A : Atlas S)
    (ok : ∀ x ∈ S, bearing p q x ∈ square → ¬ cancels p q B x) :
    area A (bearing p q) window ≤ ENNReal.ofReal B ^ 2 * price n := by
  have ex : Nonempty (Fin n) := by
    by_contra! none
    exact mass (Finset.sum_of_isEmpty _)
  obtain ⟨i⟩ := ex
  rw [← cast_price n b]
  apply RaySelect.area_le hp hq mass sub (pairs (table p q)) (sq_nonneg _) A
  intro j y hy inside
  have r := represented A j y hy
  have hs := A.sub j r.1
  exact selected hq i (sub hs) r.2.2 inside b (ok _ hs inside)

theorem restricted (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (mass : (∑ i, q i) ≠ 0)
    (sub : S ⊆ Domain p q) (b : 0 ≤ B) (A : Atlas S)
    (ok : ∀ x ∈ S, bearing p q x ∈ square → ¬ cancels p q B x) :
    RayApart.charge p q S ≤ ENNReal.ofReal B ^ 2 * price n := by
  rw [RayApart.charge,angular A sub measurable]
  exact estimate hp hq mass sub b A ok

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAmplitude
