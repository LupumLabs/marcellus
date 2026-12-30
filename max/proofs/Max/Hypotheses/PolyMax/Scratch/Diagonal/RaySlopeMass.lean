import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySlopeWeight

/-! # One budget for arbitrary disjoint spatial shells

Any countable pairwise disjoint family may use different relative slope
bounds Bᵢ. The sum of its absolute angular counts divided by Bᵢ² costs
one common polynomial. On the reached set the same deduction is available
pointwise with the exact, unrounded ratio of each position.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySlopeMass

open Electrostatics (field)
open Level Resolution.SplitScale RayAtlas RayIntegral RayApart
open RaySlopeWeight RaySlopeArea
open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Countable ι] {n m : ℕ} [NeZero n] {p : Fin n → Space}
  {q : Fin n → ℝ} {S : Set Space} {x : Space} {z : Fin m → Space}

theorem lower (d : x ∈ Domain p q) {B : ℝ} (b : 1 ≤ B)
    (ok : gap p x * Conditioned.slope p q x ≤ B * ‖field p q x‖) :
    (ENNReal.ofReal B ^ 2)⁻¹ ≤ weight p q x := by
  have pos : 0 < ‖field p q x‖ := norm_pos_iff.mpr fun eq => by
    have h := d.2
    rw [eq] at h
    exact lt_irrefl _ h
  rw [weight,ENNReal.inv_le_inv]
  exact pow_le_pow_left₀ (by positivity)
    (ENNReal.ofReal_le_ofReal (max_le b ((div_le_iff₀ pos).mpr ok))) _

theorem disjoint (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (sub : S ⊆ Domain p q) (A : Atlas S)
    (T : ι → Set Space) (inc : ∀ i, T i ⊆ S) (mt : ∀ i, MeasurableSet (T i))
    (apart : Pairwise (Function.onFun Disjoint T))
    (B : ι → ℝ) (b : ∀ i, 1 ≤ B i)
    (ok : ∀ i, ∀ x ∈ T i, gap p x * Conditioned.slope p q x ≤ B i * ‖field p q x‖) :
    ∑' i, (ENNReal.ofReal (B i) ^ 2)⁻¹ * charge p q (T i) ≤ price n := by
  apply le_trans _ (RaySlopeWeight.estimate hp hq mass sub A)
  apply le_trans _ (setLIntegral_le_lintegral (⋃ i, T i) _)
  rw [lintegral_iUnion mt apart]
  apply ENNReal.tsum_le_tsum
  intro i
  have h := RaySpatial.apply A sub (mt i)
  rw [inter_eq_right.mpr (inc i)] at h
  rw [← h,← setLIntegral_const]
  exact setLIntegral_mono' (mt i) fun x hx => lower (sub (inc i hx)) (b i) (ok i x hx)

theorem upper (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    weight p q x ≤ 1 := by
  rw [weight,ENNReal.inv_le_one]
  apply one_le_pow₀
  simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ burden p q x from le_max_left ..)

theorem decompose (sub : S ⊆ Domain p q) (A : Atlas S) :
    charge p q S = (∫⁻ x, weight p q x ∂RaySpatial.mass p q A) +
      ∫⁻ x, 1 - weight p q x ∂RaySpatial.mass p q A := by
  rw [← lintegral_add_left (RaySlopeWeight.measurable ..)]
  simp_rw [add_tsub_cancel_of_le (upper p q _)]
  rw [lintegral_const,one_mul,RaySpatial.apply A sub MeasurableSet.univ,inter_univ]

theorem actual (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (mass : (∑ i, q i) ≠ 0)
    (s : Sample p q 0 z) (A : Atlas (RayReached.ends s)) :
    let R := ∫⁻ x, 1 - weight p q x ∂RaySpatial.mass p q A
    R ≤ m ∧ (m : ℝ≥0∞) ≤ n + 2 * (price n + R) := by
  obtain ⟨up,lo⟩ := RayFinite.actual hp hq 0 s A
  have dec := decompose (RayReached.sub s) A
  rw [charge,angular A (RayReached.sub s) RayBudget.measurable] at dec
  rw [dec] at up lo
  exact ⟨(le_add_self).trans up,lo.trans
    (add_le_add le_rfl (mul_le_mul_right (add_le_add
      (RaySlopeWeight.estimate hp hq mass (RayReached.sub s) A) le_rfl) 2))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySlopeMass
