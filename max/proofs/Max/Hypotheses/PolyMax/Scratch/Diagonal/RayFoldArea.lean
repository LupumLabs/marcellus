import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayApart
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldDyadic
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldProjection

/-! # An absolute angular budget via an injective field projection

An injective projected field can coexist with many images on the
same angular ray. The estimate counts all of them, including changes
of orientation, at a universal cost per spatial patch.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldArea

open Electrostatics (field)
open RayAtlas RayPanels RaySurface RayArea RayPartition RayIntegral RayBudget RayNormal
open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {S : Set Space}
  {k : Fin 3} {h s : ℝ} {f : Plane → Space} {y : Plane}

structure Control (p : Fin n → Space) (q : Fin n → ℝ)
    (S : Set Space) (k : Fin 3) (h s : ℝ) : Prop where
  pos : 0 < s
  base : 0 ≤ h
  projection : InjOn (RayFoldProjection.image p q k) S
  low : ∀ x ∈ S, h ≤ ‖field p q x‖
  support : ∀ x ∈ S, ∃ e, Axis p q x e ∧ 1 ≤ 4*|e k| ∧
    |⟪field p q x,e⟫| * s ≤ h*s + 9*‖field p q x‖^2 ∧ |⟪field p q x,e⟫| ≤ h+s

theorem point (ctl : Control p q S k h s) (legal : S ⊆ Domain p q)
    (hy : f y ∈ S) (hf : ContDiffAt ℝ 1 f y) :
    density (bearing p q ∘ f) y * window (bearing p q (f y)) ≤
      density (RayFoldProjection.image p q k ∘ f) y *
        RayFoldWeight.weight h s (RayFoldProjection.image p q k (f y)) := by
  by_cases inside : bearing p q (f y) ∈ square
  · have hit := legal hy
    have up := norm_pos_iff.mpr (show field p q (f y) ≠ 0 from fun z => by
      have a := hit.2; rw [z] at a; exact lt_irrefl _ a)
    obtain ⟨e,axis,view,near,far⟩ := ctl.support _ hy
    obtain ⟨w,wp,price,paid⟩ :=
      RayFoldDyadic.control ctl.base ctl.pos up (ctl.low _ hy) near far k
    rw [window,indicator_of_mem inside,Pi.one_apply,mul_one]
    apply le_trans _ (mul_le_mul_right price _)
    rw [density,density,← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (RayFoldProjection.compare hit hf inside axis view wp paid)
  simp [window,inside]

theorem fee (ctl : Control p q S k h s) (legal : S ⊆ Domain p q) (A : Atlas S) :
    area A (RayFoldProjection.image p q k) (RayFoldWeight.weight h s) ≤ 24576 := by
  rw [← RayIntegral.formula A (fun x hx => RayFoldProjection.smooth (legal hx).1.1 q k)
    (RayFoldWeight.measurable_weight h s)]
  apply le_trans _ (RayFoldWeight.integral ctl.base ctl.pos.le)
  apply lintegral_mono
  intro a
  have cap : (S ∩ (RayFoldProjection.image p q k) ⁻¹' {a}).encard ≤ 1 := by
    apply encard_le_one_iff.mpr
    rintro x z ⟨hx,ex⟩ ⟨hz,ez⟩
    exact ctl.projection hx hz ((mem_singleton_iff.mp ex).trans (mem_singleton_iff.mp ez).symm)
  have bound : number S (RayFoldProjection.image p q k) a ≤ 1 := by
    simpa [number] using ENat.toENNReal_mono cap
  exact (mul_le_mul_left bound _).trans_eq (one_mul _)

theorem charge (ctl : Control p q S k h s) (legal : S ⊆ Domain p q) (A : Atlas S) :
    RayApart.charge p q S ≤ 24576 := by
  rw [RayApart.charge,RayIntegral.angular A legal RayBudget.measurable]
  apply le_trans _ (fee ctl legal A)
  apply ENNReal.tsum_le_tsum
  intro j
  apply setLIntegral_mono' (A.image j)
  intro a ha
  have data := represented A j a ha
  exact point ctl legal (A.sub j data.1) data.2.2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldArea
