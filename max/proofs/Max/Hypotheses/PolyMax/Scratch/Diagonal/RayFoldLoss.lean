import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldZone
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterLoss

/-! # Removing all paid spatial folds from the reached integral

The unweighted estimate also covers neutral arrays. For nonneutral
arrays use the better cancellation weight at every position outside
both the fold and support regions. The relative costs at fold centres
are the only eligibility tests for the new region. Inside, the full
absolute angular area is paid, including nearly tangent sheets.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldLoss

open Level RayFoldPhysical RayFoldZone RayAtlas RayReached RayIntegral
open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m L b : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {C D : ℝ}

theorem unweighted (hc : Constants C b) (L : ℕ) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (s : Sample p q 0 z) (A : Atlas (ends s)) :
    let V := RaySpatial.mass p q A (zone p q L b)ᶜ
    V ≤ m ∧ (m : ℝ≥0∞) ≤ n + 2 * (price n L b + V) := by
  obtain ⟨up,lo⟩ := RayFinite.actual hp hq 0 s A
  have eq := measure_add_measure_compl (μ := RaySpatial.mass p q A)
    (RayFoldZone.isOpen p q L b).measurableSet
  rw [RaySpatial.apply A (sub s) MeasurableSet.univ,inter_univ,RayApart.charge,
    angular A (sub s) RayBudget.measurable] at eq
  rw [← eq] at up lo
  exact ⟨le_add_self.trans up,lo.trans (add_le_add le_rfl (mul_le_mul_right
    (add_le_add (estimate hc ⟨0,hq 0⟩ (sub s) A L) le_rfl) 2))⟩

def paid (p : Fin n → Space) (q : Fin n → ℝ) (L b : ℕ) (D : ℝ) :=
  zone p q L b ∪ RayClusterZone.zone p q L D

def cost (n L b : ℕ) := RayClusterLoss.price n L + price n L b

def rest (s : Sample p q 0 z) (A : Atlas (ends s)) (L b : ℕ) (D : ℝ) :=
  ∫⁻ x in (paid p q L b D)ᶜ, 1 - RayClusterLoss.best p q x ∂RaySpatial.mass p q A

theorem actual (hc : Constants C b) (hd : RayClusterModel.Constants D) (L : ℕ)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (live : (∑ i, q i) ≠ 0)
    (s : Sample p q 0 z) (A : Atlas (ends s)) :
    rest s A L b D ≤ m ∧ (m : ℝ≥0∞) ≤ n + 2 * (cost n L b + rest s A L b D) := by
  obtain ⟨up,lo⟩ := RayClusterLoss.actual hd L hp hq live s A
  let μ := RaySpatial.mass p q A
  let Z := zone p q L b
  let T := (RayClusterZone.zone p q L D)ᶜ
  let f (x : Space) := 1 - RayClusterLoss.best p q x
  have mz : MeasurableSet Z := (RayFoldZone.isOpen ..).measurableSet
  have eq : (∫⁻ x in Z, f x ∂μ.restrict T) + rest s A L b D = ∫⁻ x in T, f x ∂μ := by
    rw [← lintegral_add_compl (μ := μ.restrict T) f mz,Measure.restrict_restrict mz,
      Measure.restrict_restrict mz.compl]
    simp only [rest,paid,compl_union,Z,T,f,μ]
  have part : (∫⁻ x in Z, f x ∂μ.restrict T) ≤ price n L b := by
    apply le_trans _ (estimate hc ⟨0,hq 0⟩ (sub s) A L)
    rw [Measure.restrict_restrict mz]
    apply le_trans _ (measure_mono (inter_subset_left : Z ∩ T ⊆ Z))
    rw [← lintegral_indicator_one (mz.inter (RayClusterZone.isOpen ..).measurableSet.compl),
      lintegral_indicator (mz.inter (RayClusterZone.isOpen ..).measurableSet.compl)]
    exact lintegral_mono fun _ => tsub_le_self
  rw [← eq] at up lo
  rw [cost,Nat.cast_add,add_assoc]
  exact ⟨le_add_self.trans up,lo.trans (add_le_add le_rfl (mul_le_mul_right
    (add_le_add le_rfl (add_le_add part le_rfl)) 2))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldLoss
