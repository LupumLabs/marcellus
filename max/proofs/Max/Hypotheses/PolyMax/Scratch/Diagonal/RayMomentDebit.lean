import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeLocal
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedArea

/-! # Paying for finitely many extra support patches

Take the best signed first derivative weight outside all the old
regions and a new union of patches. The physical price is two
critical positions per patch. Overlap is allowed and the bound
does not depend on the number of charts or the direction chosen.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentDebit

open Level RayFoldPhysical RayAtlas RayReached RayIntegral RaySignedArea RaySignedFee
open RayExposeFrame RayExposeLocal Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {ι α : Type} [Fintype ι] [Nonempty ι] [Fintype α]
  {n m L b : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {T : Fin n → ι → ℝ} {z : Fin m → Space} {C D : ℝ}
  {U : α → Set Space} {B : Set Space} {M : α → Model}

def remaining (s : Sample p q 0 z) (A : Atlas (ends s)) (T : Fin n → ι → ℝ)
    (L b : ℕ) (D : ℝ) (B : Set Space) :=
  ∫⁻ x in (B ∪ RayFoldLoss.paid p q L b D)ᶜ,
    1 - weight p q T x ∂RaySpatial.mass p q A

theorem split (s : Sample p q 0 z) (A : Atlas (ends s)) (mb : MeasurableSet B)
    (T : Fin n → ι → ℝ) (L b : ℕ) (D : ℝ) :
    remaining s A T L b D B ≤ rest s A T L b D ∧
      rest s A T L b D ≤ RaySpatial.mass p q A B + remaining s A T L b D B := by
  let μ := RaySpatial.mass p q A
  let V := (RayFoldLoss.paid p q L b D)ᶜ
  let f (x : Space) := 1 - weight p q T x
  have eq : (∫⁻ x in B, f x ∂μ.restrict V) + remaining s A T L b D B = rest s A T L b D := by
    rw [rest,← lintegral_add_compl (μ := μ.restrict V) f mb,
      Measure.restrict_restrict mb.compl]
    simp only [remaining,compl_union,V,f,μ]
  rw [← eq]
  refine ⟨le_add_self,add_le_add ?_ le_rfl⟩
  rw [Measure.restrict_restrict mb]
  apply le_trans _ (measure_mono (inter_subset_left : B ∩ V ⊆ B))
  simpa only [setLIntegral_const,one_mul] using
    (lintegral_mono (μ := μ.restrict (B ∩ V)) (f := f)
      (g := fun _ => (1 : ℝ≥0∞)) (fun _ => tsub_le_self))

omit [NeZero n] in
theorem union (s : Sample p q 0 z) (A : Atlas (ends s)) (meas : ∀ i, MeasurableSet (U i))
    (hold : ∀ i, Region p q (U i) (M i)) : RaySpatial.mass p q A (⋃ i, U i) ≤
      Fintype.card α * 2 := by
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype]
  apply (Finset.sum_le_sum (fun i _ => RayExposeLocal.mass (hold i) s A
    (meas i) (Subset.refl _))).trans_eq
  simp

theorem actual (hc : Constants C b) (hd : RayClusterModel.Constants D) (L : ℕ)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (live : (∑ i, q i) ≠ 0)
    (s : Sample p q 0 z) (A : Atlas (ends s)) (pos : ∀ i a, 0 < T i a)
    (meas : ∀ i, MeasurableSet (U i)) (hold : ∀ i, Region p q (U i) (M i)) :
    remaining s A T L b D (⋃ i, U i) ≤ m ∧ (m : ℝ≥0∞) ≤ n + 2 *
      (cost n (Fintype.card ι) L b +
        (Fintype.card α * 2 + remaining s A T L b D (⋃ i, U i))) := by
  obtain ⟨up,lo⟩ := RaySignedArea.actual hc hd L hp hq live s A pos
  obtain ⟨small,big⟩ := split s A (MeasurableSet.iUnion meas) T L b D
  exact ⟨small.trans up,lo.trans (add_le_add le_rfl (mul_le_mul_right
    (add_le_add le_rfl (big.trans (add_le_add (union s A meas hold) le_rfl))) 2))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentDebit
