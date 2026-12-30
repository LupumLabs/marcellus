import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySpatial
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySlopeResidual

/-! # Simultaneous area bound at every slope-to-field ratio

Weight each physical position by the inverse square of its local ratio,
truncated at weight one. The weighted absolute multiplicity of the whole
critical set is bounded by the price of a single ratio menu. In particular
this does not sum a separate constant over infinitely many bias shells.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySlopeWeight

open Electrostatics Resolution.SplitScale RaySlope RaySlopeArea RayAtlas RayIntegral
open RayPanels RayArea RayBudget RaySelect RaySurface
open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n j : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {S : Set Space} {A : Atlas S} {y : Plane}

def burden (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  max 1 (gap p x * Conditioned.slope p q x / ‖field p q x‖)

def weight (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  (ENNReal.ofReal (burden p q x) ^ 2)⁻¹

theorem measurable (p : Fin n → Space) (q : Fin n → ℝ) : Measurable (weight p q) := by
  have hf := RayReached.field_measurable p q
  have hg := (RayLayers.gap_cont p).measurable
  have hs : Measurable (Conditioned.slope p q) := by unfold Conditioned.slope; fun_prop
  unfold weight burden
  fun_prop

theorem size (h : x ∈ Domain p q) :
    gap p x * Conditioned.slope p q x ≤ burden p q x * ‖field p q x‖ := by
  have pos : 0 < ‖field p q x‖ := norm_pos_iff.mpr fun eq => by
    have d := h.2
    rw [eq] at d
    exact (lt_irrefl _ d)
  exact (div_le_iff₀ pos).mp (le_max_right ..)

def constant : ℝ := ((Fintype.card RayCompass.Axis : ℝ) * 16777216)^2

theorem point (hq : ∀ i, q i ≠ 0) (sub : S ⊆ Domain p q) (hy : y ∈ params A j) :
    density (bearing p q ∘ A.param j) y * window (bearing p q (A.param j y)) *
      weight p q (A.param j y) ≤ ENNReal.ofReal constant * ∑ i, fee A (menu p q i) j y := by
  obtain ⟨mem,_,hf⟩ := represented A j y hy
  have d := sub (A.sub j mem)
  let B := burden p q (A.param j y)
  have b : 1 ≤ B := le_max_left ..
  have pos : 0 < B := zero_lt_one.trans_le b
  have h := bound (menu p q) (sq_nonneg _) hy
    (fun inside => selected d hf inside hq b (size d))
  have e : ((Fintype.card RayCompass.Axis : ℝ) * (16777216 * B))^2 =
      constant * B^2 := by rw [constant,← mul_pow,mul_assoc]
  rw [e,ENNReal.ofReal_mul (by unfold constant; positivity),ENNReal.ofReal_pow pos.le] at h
  apply (mul_le_mul_left h _).trans_eq
  rw [weight,mul_right_comm _ _ (_⁻¹),mul_assoc (ENNReal.ofReal constant),
    ENNReal.mul_inv_cancel (pow_ne_zero _ (ENNReal.ofReal_pos.mpr pos).ne') (by finiteness),
    mul_one]

theorem estimate (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (sub : S ⊆ Domain p q) (A : Atlas S) :
    ∫⁻ x, weight p q x ∂RaySpatial.mass p q A ≤ price n := by
  have fee_price := cast_price n (show (0:ℝ) ≤ 1 by norm_num)
  rw [mul_one,ENNReal.ofReal_one,one_pow,one_mul] at fee_price
  rw [RaySpatial.weighted p q A (measurable p q),← fee_price]
  apply le_trans (b := ∑' j, ∫⁻ y in params A j, ENNReal.ofReal constant *
    ∑ i, fee A (menu p q i) j y)
  · exact ENNReal.tsum_le_tsum fun j =>
      setLIntegral_mono' (A.image j) fun _ hy => point hq sub hy
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun _ _ => measurable_fee ..)]
  rw [ENNReal.tsum_mul_left,RayEstimate.exchange]
  apply mul_le_mul_right
  simp_rw [account]
  apply le_trans (Finset.sum_le_sum fun i _ => RayPencil.estimate hp hq mass
    (fun _ hx => (sub hx.1).1) (fun _ hx => hx.2) (restrict A (menu p q i)))
  simp

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySlopeWeight
