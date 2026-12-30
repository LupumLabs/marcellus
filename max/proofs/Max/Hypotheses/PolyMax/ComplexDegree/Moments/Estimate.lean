import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Scale

/-! # Reflected pole estimates for homogeneous quotients -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset

variable {n : ℕ} {p : Fin n → Space} {M : ℝ} {a : Fin n → ℂ}
  {P : (Fin n → ℂ) → ℂ} {z : Lift.Point n}

private theorem odd_factor {i : Fin n} {r : Fin n → ℂ} (nz : r i ≠ 0)
    {t C V W : ℝ} (ht : 0 ≤ t) (hv : factor r i * t ≤ V)
    (hw : (∏ j ∈ univ.erase i, factor r j) ≤ W)
    (odd : ‖P r - P (Path.flip (switch i) r)‖ ≤ C * ‖r i‖) :
    (‖quotient P r - quotient P (Path.flip (switch i) r)‖ * t)^2 ≤ C^2 * V * W^2 * t := by
  let U := ∏ j ∈ univ.erase i, factor r j
  have hu : 0 ≤ U := prod_nonneg fun j _ => factor_nonneg _ j
  have pos := factor_nonneg r i
  have nv := (mul_nonneg pos ht).trans hv
  have step : ‖r i‖^2 * (factor r i)^2 = factor r i := by
    have pr := norm_pos_iff.mpr nz
    unfold factor
    field_simp
  rw [norm_odd,← mul_prod_erase _ _ (mem_univ i)]
  calc
    _ ≤ (C * ‖r i‖ * (factor r i * U) * t)^2 := by
      apply pow_le_pow_left₀ (by unfold U at hu; positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right odd (mul_nonneg pos hu)) ht
    _ = C^2 * (‖r i‖^2 * (factor r i)^2 * t) * U^2 * t := by ring
    _ ≤ _ := by rw [step]; gcongr

private theorem continuous_slice (a : Fin n → ℂ) (i : Fin n) :
    Continuous (slice a i) := by
  apply continuous_pi
  intro j
  by_cases e : j = i
  · subst j; simp only [slice,Function.update_self]; fun_prop
  simp only [slice,Function.update_of_ne e]
  exact continuous_const

private theorem slice_bounds (i : Fin n) (ha : ∀ j, a j ≠ 0) {t : ℂ}
    {r : Fin n → ℂ} {L : ℝ}
    (le : ∀ j, ‖slice a i t j‖ * factor r j ≤ L) :
    factor r i * ‖t‖ ≤ L / ‖a i‖ ∧
      (∏ j ∈ univ.erase i, factor r j) ≤ ∏ j ∈ univ.erase i, L / ‖a j‖ := by
  constructor
  · rw [le_div_iff₀ (norm_pos_iff.mpr (ha i)),mul_comm _ ‖a i‖,
      mul_comm (factor r i),← mul_assoc]
    simpa only [slice,Function.update_self,norm_mul] using le i
  refine prod_le_prod (fun j _ => factor_nonneg r j) fun j hj => ?_
  rw [le_div_iff₀ (norm_pos_iff.mpr (ha j)),mul_comm]
  simpa only [slice,Function.update_of_ne (mem_erase.mp hj).1] using le j

/-- Every homogeneous numerator of degree twice the number of sites
is allowed. The reflection in one label removes its potential pole. -/
theorem Form.test (h : Form P) (m : Fractional.Geometry p M) : Test p (evaluate P) where
  analytic _ _ hz := h.analytic_eval hz
  comparable := h.comparable m
  estimate a ha i := by
    obtain ⟨C,hC,control⟩ := h.control
    let L (t : ℂ) := M^200 * ‖slice a i t‖
    let V (t : ℂ) := L t / ‖a i‖
    let W (t : ℂ) := ∏ j ∈ univ.erase i, L t / ‖a j‖
    have cs := continuous_slice a i
    have cl : Continuous L := by unfold L; fun_prop
    have cv : Continuous V := by unfold V; fun_prop
    have cw : Continuous W := by unfold W; fun_prop
    refine ⟨fun t => C * V t * W t,fun t => C^2 * V t * W t ^2,by fun_prop,by fun_prop,
      fun t ht => ?_⟩
    have lt : 0 ≤ L t := mul_nonneg (by positivity) (norm_nonneg _)
    have vt : 0 ≤ V t := div_nonneg lt (norm_nonneg _)
    have wt : 0 ≤ W t := prod_nonneg fun _ _ => div_nonneg lt (norm_nonneg _)
    refine ⟨mul_nonneg (mul_nonneg hC vt) wt,
      mul_nonneg (mul_nonneg (sq_nonneg C) vt) (sq_nonneg _),fun z hz => ?_⟩
    have live (j) : slice a i t j ≠ 0 := by
      by_cases e : j = i
      · subst j; simp [slice,ha,ht]
      simp [slice,e,ha]
    obtain ⟨r,sm,nz,le,eq,flip⟩ := normalized m h live hz
    obtain ⟨hv,hw⟩ := slice_bounds i ha le
    obtain ⟨value,odd⟩ := control r sm
    rw [eq,flip,norm_mul,norm_mul]
    refine ⟨?_,odd_factor (nz i) (norm_nonneg t) hv hw (odd i)⟩
    rw [norm_quotient,← mul_prod_erase _ _ (mem_univ i)]
    have pos := factor_nonneg r i
    have nonneg := prod_nonneg (s := univ.erase i) (fun j _ => factor_nonneg r j)
    calc
      _ = ‖P r‖ * (factor r i * ‖t‖) * ∏ j ∈ univ.erase i, factor r j := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul value hv (mul_nonneg pos (norm_nonneg _)) hC) hw nonneg
        (mul_nonneg hC vt)

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
