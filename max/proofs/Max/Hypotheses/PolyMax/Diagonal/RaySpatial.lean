import Max.Hypotheses.PolyMax.Diagonal.RayApart
import Max.Hypotheses.PolyMax.Diagonal.RayReached

/-! # The spatial measure of critical positions

On each measurable set its mass is the integral of absolute angular
multiplicity there, restricted to the fixed open square of directions.
Pushing each chart forward separately allows arbitrary measurable
weights of the physical position, independent of the chosen atlas.
-/

namespace Max.Hypotheses.PolyMax.Diagonal.RaySpatial

open RaySurface RayAtlas RayIntegral RayPanels RayArea RayBudget
open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {S T : Set Space} {w : Space → ℝ≥0∞}

def lift (A : Atlas S) (j : ℕ) := (params A j).indicator (A.param j)

theorem restricted (A : Atlas S) (j : ℕ) (mt : MeasurableSet T) :
    lift A j ⁻¹' T ∩ params A j =
      params (trim A inter_subset_left ((show MeasurableSet S from
        A.cover ▸ MeasurableSet.iUnion A.measurable).inter mt)) j := by
  ext y
  constructor
  · rintro ⟨hit,hy⟩
    rw [mem_preimage,lift,indicator_of_mem hy] at hit
    obtain ⟨mem,eq,_⟩ := represented A j y hy
    exact ⟨_,⟨mem,A.sub j mem,hit⟩,eq⟩
  rintro ⟨x,⟨mem,hx⟩,rfl⟩
  have hy : A.proj j x ∈ params A j := mem_image_of_mem _ mem
  refine ⟨?_,hy⟩
  change lift A j (A.proj j x) ∈ T
  rw [lift,indicator_of_mem hy,(A.charts j).inverse x mem]
  exact hx.2

theorem measurable_lift (A : Atlas S) (j : ℕ) : Measurable (lift A j) := by
  intro T mt
  have hm : MeasurableSet (lift A j ⁻¹' T ∩ params A j) := by
    rw [restricted A j mt]
    exact Atlas.image _ _
  by_cases h : (0:Space) ∈ T
  · convert hm.union (A.image j).compl using 1
    ext y
    change lift A j y ∈ T ↔ (lift A j y ∈ T ∧ y ∈ params A j) ∨ y ∉ params A j
    by_cases hy : y ∈ params A j <;> simp [lift,hy,h]
  convert hm using 1
  ext y
  by_cases hy : y ∈ params A j <;> simp [lift,hy,h]

def amount (p : Fin n → Space) (q : Fin n → ℝ) (A : Atlas S) (j : ℕ) (y : Plane) :=
  density (bearing p q ∘ A.param j) y * window (bearing p q (lift A j y))

theorem measurable_amount (p : Fin n → Space) (q : Fin n → ℝ) (A : Atlas S) (j : ℕ) :
    Measurable (amount p q A j) := by
  have hf := RayReached.field_measurable p q
  have hb : Measurable (bearing p q) := by unfold bearing RayAngle.angle; fun_prop
  exact (RayEstimate.measurable_density _).mul
    (RayBudget.measurable.comp (hb.comp (measurable_lift A j)))

def mass (p : Fin n → Space) (q : Fin n → ℝ) (A : Atlas S) : Measure Space :=
  Measure.sum fun j => ((volume.restrict (params A j)).withDensity
    (amount p q A j)).map (lift A j)

theorem apply (A : Atlas S) (sub : S ⊆ Domain p q) (mt : MeasurableSet T) :
    mass p q A T = RayApart.charge p q (S ∩ T) := by
  have ms : MeasurableSet S := A.cover ▸ MeasurableSet.iUnion A.measurable
  let C := trim A inter_subset_left (ms.inter mt)
  rw [mass,Measure.sum_apply _ mt,RayApart.charge,
    angular C (inter_subset_left.trans sub) RayBudget.measurable]
  apply tsum_congr
  intro j
  have ht := (measurable_lift A j) mt
  rw [Measure.map_apply (measurable_lift A j) mt,withDensity_apply _ ht,
    Measure.restrict_restrict ht,restricted A j mt]
  refine setLIntegral_congr_fun (C.image j) fun y hy => ?_
  have hy' : y ∈ params A j := image_mono inter_subset_left hy
  rw [amount,lift,indicator_of_mem hy']
  rfl

theorem independent (A C : Atlas S) (sub : S ⊆ Domain p q) :
    mass p q A = mass p q C := by
  ext T mt
  rw [apply A sub mt,apply C sub mt]

theorem weighted (p : Fin n → Space) (q : Fin n → ℝ) (A : Atlas S) (hw : Measurable w) :
    ∫⁻ x, w x ∂mass p q A = ∑' j, ∫⁻ y in params A j,
      density (bearing p q ∘ A.param j) y * window (bearing p q (A.param j y)) *
        w (A.param j y) := by
  rw [mass,lintegral_sum_measure]
  apply tsum_congr
  intro j
  rw [lintegral_map hw (measurable_lift A j),
    lintegral_withDensity_eq_lintegral_mul _ (g := fun a => w (lift A j a))
      (measurable_amount p q A j)
      (hw.comp (measurable_lift A j))]
  refine setLIntegral_congr_fun (A.image j) fun y hy => ?_
  simp only [Pi.mul_apply,amount,lift,indicator_of_mem hy]

end
end Max.Hypotheses.PolyMax.Diagonal.RaySpatial
