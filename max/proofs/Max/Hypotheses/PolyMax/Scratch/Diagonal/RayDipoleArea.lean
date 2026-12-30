import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleFee

/-! # Weighted area for signed inner clusters at every angular scale

The intrinsic weight picks the best admissible nearest site and accounts
for its total signed charge, absolute first moment and exterior slope.
The estimate applies to any measurable part of the physical critical
set with its given atlas. On a reached set the complementary weight
gives a residual count with the original two-start factor.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleArea

open Electrostatics (field)
open Level Resolution.SplitScale RaySplit RayDipoleBounds RayDipoleMenu RayDipoleFee
open RayAtlas RayIntegral RayApart
open Set Finset MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {S : Set Space} {z : Fin m → Space} {B : ℝ}

theorem exists_layout (d : x ∈ Domain p q) :
    ∃ i j, Layout p x (p i) (RayLengths.group p i j) := by
  obtain ⟨i,_,h⟩ := exists_mem_eq_inf' univ_nonempty (fun j => dist x (p j))
  change gap p x = dist x (p i) at h
  exact ⟨i,RayLengths.layout (d.1.1 i) (fun j => h ▸ nearest p x j)⟩

theorem admissible (d : x ∈ Domain p q) :
    RayGaugeArea.Admits p q (lengths p q) x (weight p q x) := by
  have entry_ok (i j) (h : Layout p x (p i) (RayLengths.group p i j))
      (w : ℝ≥0∞) (le : w ≤ entry p q (i,j) x) :
      RayGaugeArea.Admits p q (lengths p q) x w := by
    let s := RayLengths.group p i j
    have b : 1 ≤ ratio p q (p i) s x := le_max_left ..
    refine ⟨_,zero_lt_one.trans_le b,?_,fits h (RayDipoleFee.exact d _ _)
      (le_mul_of_one_le_left (norm_nonneg _) b)⟩
    unfold entry atSite at le
    rwa [indicator_of_mem (show x ∈ {y | Layout p y (p i) s} from h)] at le
  obtain ⟨⟨i,j⟩,_,eq⟩ := exists_mem_eq_sup' univ_nonempty (fun a => entry p q a x)
  rw [weight,eq]
  by_cases h : Layout p x (p i) (RayLengths.group p i j)
  · exact entry_ok i j h _ le_rfl
  obtain ⟨u,v,l⟩ := exists_layout d
  apply entry_ok u v l
  rw [entry,atSite,indicator_of_notMem (show x ∉ {y | Layout p y (p i)
    (RayLengths.group p i j)} from h)]
  exact bot_le

theorem estimate (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (sub : S ⊆ Domain p q) (A : Atlas S) :
    ∫⁻ x, weight p q x ∂RaySpatial.mass p q A ≤ price n := by
  rw [← RayDipoleMenu.cast]
  exact RayGaugeArea.estimate hp hq mass sub A (RayDipoleFee.measurable ..) fun _ hx =>
    admissible (sub hx)

theorem count (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (sub : S ⊆ Domain p q) (A : Atlas S)
    (b : 1 ≤ B) (ok : ∀ x ∈ S, ∃ i j, Layout p x (p i) (RayLengths.group p i j) ∧
      Budget p q x (p i) (RayLengths.group p i j) (B * ‖field p q x‖)) :
    charge p q S ≤ ENNReal.ofReal B ^ 2 * price n := by
  have strong : ∫⁻ _x, (ENNReal.ofReal B ^ 2)⁻¹ ∂RaySpatial.mass p q A ≤ price n := by
    apply le_trans _ (estimate hp hq mass sub A)
    apply lintegral_mono_ae
    have ms : MeasurableSet S := A.cover ▸ MeasurableSet.iUnion A.measurable
    have null : RaySpatial.mass p q A Sᶜ = 0 := by
      rw [RaySpatial.apply A sub ms.compl]
      simp [charge,RayPartition.number]
    filter_upwards [ae_iff.mpr null] with x hx
    obtain ⟨i,j,h,g⟩ := ok x hx
    exact (lower (sub hx) h b g).trans (at_le p q i j x)
  rw [lintegral_const,RaySpatial.apply A sub MeasurableSet.univ,inter_univ] at strong
  have pos := zero_lt_one.trans_le b
  exact (ENNReal.inv_mul_le_iff (pow_ne_zero _ (ENNReal.ofReal_pos.mpr pos).ne')
    (by finiteness)).mp strong

theorem actual (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (mass : (∑ i, q i) ≠ 0)
    (s : Sample p q 0 z) (A : Atlas (RayReached.ends s)) :
    let V := ∫⁻ x, 1 - weight p q x ∂RaySpatial.mass p q A
    V ≤ m ∧ (m : ℝ≥0∞) ≤ n + 2 * (price n + V) := by
  obtain ⟨up,lo⟩ := RayFinite.actual hp hq 0 s A
  have eq : (∫⁻ x, weight p q x ∂RaySpatial.mass p q A) +
      (∫⁻ x, 1 - weight p q x ∂RaySpatial.mass p q A) =
      area A (bearing p q) RayBudget.window := by
    rw [← lintegral_add_left (RayDipoleFee.measurable ..)]
    simp_rw [add_tsub_cancel_of_le (upper p q _)]
    rw [lintegral_const,one_mul,RaySpatial.apply A (RayReached.sub s) MeasurableSet.univ,
      inter_univ,charge,angular A (RayReached.sub s) RayBudget.measurable]
  rw [← eq] at up lo
  exact ⟨le_add_self.trans up,lo.trans (add_le_add le_rfl (mul_le_mul_right
    (add_le_add (estimate hp hq mass (RayReached.sub s) A) le_rfl) 2))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleArea
