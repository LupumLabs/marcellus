import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakWide
import Max.Hypotheses.PolyMax.Diagonal.RayFinite

/-! # Terminal area outside the common window

The horizontal remainder can contain any number of exceptional
bearings. Its total terminal area is bounded by its width times the
number of starting positions. The same bound applies to arbitrary
subsets of reached points, using the lower integral directly.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakBand

open BranchPairsRayWeakWide Diagonal RaySurface RayPartition RayIntegral RayReached RayAtlas
open Set Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {m n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {γ : ℝ} {S : Set Space} {a : Plane}

def band (γ : ℝ) : Set Plane := Ioo (0:ℝ) 1 ×ˢ Ioc (0:ℝ) γ

theorem small (sq : a ∈ RayBudget.square) (outside : a ∉ window γ) : a ∈ band γ :=
  ⟨sq.1,sq.2.1,le_of_not_gt (fun h => outside ⟨sq,h⟩)⟩

theorem measure (γ : ℝ) : volume (band γ) = ENNReal.ofReal γ := by
  rw [band,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioc]
  norm_num

def charge (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space) :=
  ∫⁻ a, number S (bearing p q) a * RayBudget.window a

theorem upper [NeZero n] (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0)
    (sample : Level.Sample p q 0 z) (sub : S ⊆ ends sample)
    (excluded : ∀ y ∈ S, bearing p q y ∉ window γ) :
    charge p q S ≤ (m:ℝ≥0∞) * ENNReal.ofReal γ := by
  obtain ⟨A⟩ := exists_atlas hp hq 0
  have cap : charge p q S ≤ ∫⁻ a, (band γ).indicator (fun _ => (m:ℝ≥0∞)) a := by
    apply lintegral_mono_ae
    filter_upwards [RayPanels.generic A] with a ha
    by_cases sq : a ∈ RayBudget.square
    · by_cases w : a ∈ window γ
      · have none : S ∩ bearing p q ⁻¹' {a} = ∅ := by
          apply eq_empty_of_forall_notMem
          rintro y ⟨ys,h⟩
          exact excluded y ys ((show bearing p q y = a from h) ▸ w)
        simp [number,none]
      have le : number S (bearing p q) a ≤ number (ends sample) (bearing p q) a :=
        ENat.toENNReal_mono (encard_mono (inter_subset_inter_left _ sub))
      simpa [RayBudget.window,sq,small sq w] using le.trans (RayFinite.per_ray sample ha)
    simp [RayBudget.window,sq]
  have ms : MeasurableSet (band γ) := measurableSet_Ioo.prod measurableSet_Ioc
  rwa [lintegral_indicator ms,setLIntegral_const,measure] at cap

theorem union {κ : Type} {E : κ → Set Plane} (U : Finset κ)
    (few : ∀ i ∈ U, E i ⊆ band γ) : volume (⋃ i ∈ U, E i) ≤ ENNReal.ofReal γ :=
  (measure_mono (iUnion₂_subset few)).trans_eq (measure γ)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakBand
