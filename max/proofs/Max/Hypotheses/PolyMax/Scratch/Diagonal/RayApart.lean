import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEstimate

/-! # Absolute multiplicity on a designated exceptional set

The exceptional integral counts actual positions, once each, on every
direction. A bound on the complement needs the normal inequality only
at its own chart points. The exceptional set may depend on the atlas.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayApart

open RaySurface RayAtlas RayIntegral RayPanels RayPartition RayEstimate RayBudget
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {B : ℝ} {S T : Set Space}

def charge (p : Fin n → Space) (q : Fin n → ℝ) (T : Set Space) :=
  ∫⁻ a, number T (bearing p q) a * window a

theorem mono (p : Fin n → Space) (q : Fin n → ℝ) (h : T ⊆ S) :
    charge p q T ≤ charge p q S := by
  apply lintegral_mono
  intro a
  exact mul_le_mul_left (ENat.toENNReal_mono
    (encard_mono (inter_subset_inter_left _ h))) _

theorem plus (p : Fin n → Space) (q : Fin n → ℝ) (h : T ⊆ S) (a : Plane) :
    number S (bearing p q) a =
      number (S \ T) (bearing p q) a + number T (bearing p q) a := by
  unfold number
  conv_lhs =>
    rw [← sdiff_union_of_subset h,union_inter_distrib_right,
      encard_union_eq ((disjoint_sdiff_left.inter_left _).inter_right _),ENat.toENNReal_add]

theorem split (A : Atlas S) (sub : S ⊆ Domain p q) (h : T ⊆ S) (mt : MeasurableSet T) :
    area A (bearing p q) window = charge p q (S \ T) + charge p q T := by
  have ae : AEMeasurable (fun a => number T (bearing p q) a * window a) volume := by
    let C := trim A h mt
    simp_rw [count C,← ENNReal.tsum_mul_right]
    exact AEMeasurable.tsum fun j => RayArea.measurable (C.image j)
      (smooth C (differentiable (h.trans sub)) j) measurable
  rw [← angular A sub measurable]
  simp_rw [plus p q h,add_mul]
  exact lintegral_add_right' _ ae

theorem outside (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (sub : S ⊆ Domain p q)
    (b : 0 ≤ B) (A : Atlas S) (h : T ⊆ S) (mt : MeasurableSet T)
    (good : ∀ j x, x ∈ A.piece j → x ∉ T → bearing p q x ∈ square →
      RayControl.Pays p q x B (RayControl.tangent (A.param j) (A.proj j x))) :
    area A (bearing p q) window ≤ ENNReal.ofReal B * price n + charge p q T := by
  rw [split A sub h mt]
  apply add_le_add_left
  have ms : MeasurableSet S := A.cover ▸ MeasurableSet.iUnion A.measurable
  let C : Atlas (S \ T) := trim A sdiff_subset (ms.diff mt)
  have cs := (show S \ T ⊆ S from sdiff_subset).trans sub
  rw [charge,angular C cs measurable]
  refine area_le hp hq cs b C ?_
  intro j
  filter_upwards [ae_restrict_mem (C.image j)] with y hy
  obtain ⟨x,hx,rfl⟩ := hy
  rw [(C.charts j).inverse x hx]
  exact good j x hx.1 hx.2.2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayApart
