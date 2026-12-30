import Max.Hypotheses.PolyMax.Conditioned.WeakSite.Determinant
import Max.Hypotheses.PolyMax.Conditioned.WeakSite.Recovery
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.Function.Jacobian

/-! # A volume estimate for a weak equilibrium

Fix every site except a specified dominant one. A candidate equilibrium
recovers the remaining position uniquely. The recovery map stretches
vectors by at most 4n, and at a weak equilibrium stretches some unit
vector by at most n / 2^L. The area inequality controls the measure of
the possible positions even if several roots recover the same position.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Finset Function MeasureTheory WeakSite

set_option autoImplicit false

variable {n : ℕ}

theorem WeakSite.det_recover {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
    {a x : Space} {L : ℕ} {R : ℝ} (hi : q i ≠ 0)
    (h : WeakAt (update p i a) q i L R x) :
    |(fderiv ℝ (recover p q i) x).det| ≤ 96 * (n : ℝ)^3 / 2^L := by
  obtain ⟨_,root,weak,dom⟩ := h
  let B := fderiv ℝ (recover p q i) x
  let s := slope (update p i a) q x
  let t := |q i| / dist x a ^ 3
  have ne := root.1 i
  rw [update_self] at ne
  have ht : 0 < t := div_pos (abs_pos.mpr hi) (pow_pos (dist_pos.mpr ne) _)
  have hs : s ≤ (n : ℝ) * t := calc
    _ ≤ ∑ _ : Fin n, t := sum_le_sum fun j _ => by
      simpa only [t, update_self] using dom j
    _ = _ := by simp [nsmul_eq_mul]
  have lower (v) : t * ‖B v‖ ≤ ‖jacobian (update p i a) q x v‖ := by
    rw [(recover_deriv hi root).2 v]
    simpa only [t, dist_eq_norm] using derivative_lower (q i) (sub_ne_zero.mpr ne) (B v)
  have bound (v) : ‖B v‖ ≤ (4 * (n : ℝ)) * ‖v‖ := by
    apply le_of_mul_le_mul_left _ ht
    refine ((lower v).trans (jacobian_bound q root.1 v)).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (norm_nonneg v))
      (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
  obtain ⟨v,hv⟩ := (weak_iff root L).mp weak
  have vn : v ≠ 0 := by rintro rfl; simp at hv
  have wp : (2 : ℝ)^L * ‖B v‖ < (n : ℝ) * ‖v‖ := by
    apply lt_of_mul_lt_mul_left _ ht.le
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (lower v) (by positivity : 0 ≤ (2 : ℝ)^L)).trans_lt
      (hv.trans_le ((mul_le_mul_of_nonneg_right hs (norm_nonneg v)).trans_eq (by ring)))
  have short : ‖B (NormedSpace.normalize v)‖ ≤ (n : ℝ) / 2^L := by
    have vp := norm_pos_iff.mpr vn
    rw [NormedSpace.normalize, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
    linarith only [wp]
  exact (det_bound (by positivity) (by positivity) bound (NormedSpace.norm_normalize vn)
    short).trans_eq (by ring)

/-- Volume of the possible positions of site i with a weak equilibrium
in the closed ball and i attaining the largest inverse-cube weight. -/
theorem volume_weakSite (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (L : ℕ) (R : ℝ)
    (hi : q i ≠ 0) :
    volume {a : Space | WeakSite (update p i a) q i L R} ≤
      ENNReal.ofReal (96 * (n : ℝ)^3 / 2^L) * volume (Metric.closedBall (0 : Space) R) := by
  let f := recover p q i
  let S := {x | WeakAt (update p i (f x)) q i L R x}
  have measurable : Measurable (fun x => (update p i (f x),x)) := by
    refine Measurable.prodMk ?_ measurable_id
    apply measurable_pi_lambda
    intro j
    by_cases e : j = i
    · subst j
      simp only [update_self]
      exact measurable_recover p q i
    · simp only [update_of_ne e]
      exact measurable_const
  have ms : MeasurableSet S := measurable (measurableSet_weakAt q i L R)
  have sub : S ⊆ Metric.closedBall (0 : Space) R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.1
  have cover : {a | WeakSite (update p i a) q i L R} ⊆ f '' S := by
    rintro a ⟨x,h⟩
    have e : f x = a := recover_eq hi h.2.1
    refine ⟨x,?_,e⟩
    change WeakAt (update p i (f x)) q i L R x
    rwa [e]
  have diff (x) (hx : x ∈ S) : HasFDerivWithinAt f (fderiv ℝ f x) S x :=
    (recover_deriv hi hx.2.1).1.hasFDerivAt.hasFDerivWithinAt
  calc
    _ ≤ volume (f '' S) := measure_mono cover
    _ ≤ ∫⁻ x in S, ENNReal.ofReal |(fderiv ℝ f x).det| ∂volume :=
      addHaar_image_le_lintegral_abs_det_fderiv volume ms diff
    _ ≤ ∫⁻ _ in S, ENNReal.ofReal (96 * (n : ℝ)^3 / 2^L) ∂volume :=
      setLIntegral_mono' ms fun _ hx => ENNReal.ofReal_le_ofReal (det_recover hi hx)
    _ ≤ _ := by
      rw [setLIntegral_const]
      exact mul_le_mul_of_nonneg_left (measure_mono sub) bot_le

end Max.Hypotheses.PolyMax.Conditioned
