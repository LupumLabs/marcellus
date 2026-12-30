import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldSignal
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTaylor

/-! # One broad projection on the critical comparison ball

Use the signed unit kernel direction close to a reference kernel.
The choice is pointwise and uses no continuity of singular vectors.
One fixed coordinate of every chosen direction stays above a quarter
in absolute value.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldAxis

open Electrostatics Conditioned Resolution Resolution.SplitScale Resolution.BranchCuspImplicit
open RayFoldSignal RayNormal Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {c e a x : Space} {C : ℝ} {k : Fin 3}

theorem largest (unit : ‖e‖ = 1) : ∃ k, 1 ≤ 2*|e k| := by
  obtain ⟨j,_,big⟩ := exists_max_image univ (fun j => |e j|) univ_nonempty
  have bound (i : Fin 3) : e i ^ 2 ≤ |e j|^2 := by
    rw [← sq_abs (e i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (big i (mem_univ _)) 2
  have u := RayLines.cycle e j
  rw [unit] at u
  refine ⟨j,le_of_sq_le_sq ?_ (by positivity)⟩
  linarith only [u,bound j,bound (j+1),bound (j+2),sq_nonneg (|e j|)]

theorem gain (off : ∀ i, c ≠ p i) (axis : Axis p q c e)
    (unit : ‖a‖ = 1) (positive : 0 ≤ ⟪a,e⟫) :
    ‖J p q c‖ * ‖a-e‖ ≤ 2 * ‖J p q c a‖ := by
  have upper := real_inner_le_norm a e
  rw [unit,axis.1,one_mul] at upper
  have le : ‖a-e‖^2 ≤ 4 * (‖a‖^2 - ⟪a,e⟫^2) := by
    rw [norm_sub_sq_real,unit,axis.1,one_pow]
    nlinarith only [upper,mul_nonneg positive (sub_nonneg.mpr upper)]
  apply le_of_sq_le_sq _ (by positivity)
  have sym := symmetric_fderiv_field off q
  have tr := trace_fderiv_field off q
  rw [J,mul_pow,mul_pow,RayKernel.law sym tr axis.1 axis.2,
    RayKernel.norm_eq sym tr axis.1 axis.2]
  exact (mul_le_mul_of_nonneg_left le (sq_nonneg _)).trans_eq (by ring)

variable [NeZero n]

theorem broad (h : Signal p q c L C e) (pick : 1 ≤ 2*|e k|)
    (near : ‖a-e‖ ≤ angle p q c e) : 1 ≤ 4*|a k| := by
  have d := (PiLp.norm_apply_le (a-e) k).trans near
  rw [PiLp.sub_apply,Real.norm_eq_abs,abs_sub_comm] at d
  linarith only [abs_sub_abs_le_abs_sub (e k) (a k),d,small h,pick]

theorem tilt (live : ∃ i, q i ≠ 0) (off : ∀ i, c ≠ p i) (h : Signal p q c L C e)
    (near : dist c x ≤ reach p c L) (crit : Discriminant.critical p q x) :
    ∃ a, Axis p q x a ∧ ‖a-e‖ ≤ angle p q c e := by
  have sp := slope_pos live off
  have jp : 0 < ‖J p q c‖ :=
    pos_of_mul_pos_right (pos_of_mul_pos_right (sp.trans_le (width h))
      (by positivity : (0:ℝ) ≤ 2^L)) (pos h).le
  have bound (a) (axis : Axis p q x a) (positive : 0 ≤ ⟪a,e⟫) :
      ‖a-e‖ ≤ angle p q c e := by
    have low := (J p q x - J p q c).le_opNorm a
    rw [_root_.sub_apply,show J p q x a = 0 from axis.2,zero_sub,norm_neg,axis.1,
      mul_one] at low
    apply le_of_mul_le_mul_left _ jp
    apply (gain off h.axis axis.1 positive).trans
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^L by positivity)
    have change : 2^L * ‖J p q x - J p q c‖ ≤ slope p q c / 4 :=
      RayTaylor.slope_change live off near
    linarith only [mul_le_mul_of_nonneg_left low (show (0:ℝ) ≤ 2^L by positivity),
      width h,change,sp]
  obtain ⟨a,axis⟩ := exists_axis crit
  rcases le_total 0 ⟪a,e⟫ with po|neg
  · exact ⟨a,axis,bound _ axis po⟩
  have flip : Axis p q x (-a) := ⟨(norm_neg _).trans axis.1,by rw [map_neg,axis.2,neg_zero]⟩
  exact ⟨-a,flip,bound _ flip (by rw [inner_neg_left]; exact neg_nonneg.mpr neg)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldAxis
