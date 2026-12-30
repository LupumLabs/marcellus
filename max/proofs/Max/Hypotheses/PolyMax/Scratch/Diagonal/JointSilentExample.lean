import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAxial
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSilent

/-! # A regular positive start silent on every admissible chart

At the origin the two distances are one and two, the strengths one
and four and the affine denominators three and six. The two defects
coincide, and the signed coefficients cancel in each coordinate.
No choice among the admissible cones avoids this loss.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSilentExample

open Electrostatics JointAxial JointSilent RaySeriesFrame RayRationalFrame

set_option autoImplicit false
noncomputable section

theorem forced {f : Chart 2} (fit : Fits (p 2) f 0) :
    f.1 = 0 ∧ height (p 2) f 0 = 1 := by
  have a : f.1 = 0 := by
    have h := fit.near 0
    by_contra bad
    rw [show f.1 = 1 by omega,right (by norm_num),left] at h
    norm_num at h
  have lo := fit.accept 0
  have hi := fit.lower
  rw [a,left] at hi
  rw [a,zero_sub,PiLp.neg_apply,abs_neg,show p 2 0 0 = 1 from rfl,abs_one] at lo
  exact ⟨a,le_antisymm hi lo⟩

theorem cancellation {f : Chart 2} (fit : Fits (p 2) f 0) : Silent (p 2) (q 2) f 0 := by
  obtain ⟨a,b⟩ := forced fit
  intro r
  rw [moment,RaySeriesPower.term,Fin.sum_univ_two]
  simp only [factor,defect,lengthAt,a,b,dist_self,zero_add,left,right (by norm_num : (0:ℝ)<2),
    apart (by norm_num : (0:ℝ)<2),zero_sub,PiLp.neg_apply]
  change 1 * -e r.1 / _ * _ + (2:ℝ)^2 * -((-(2:ℝ)) • e) r.1 / _ * _ = 0
  rw [PiLp.smul_apply,smul_eq_mul]
  norm_num
  ring

theorem refusal : Nondegenerate (p 2) (q 2) 0 ∧
    (∃ f, Fits (p 2) f 0) ∧ ∀ f, Fits (p 2) f 0 → Silent (p 2) (q 2) f 0 := by
  have h := root (by norm_num : (0:ℝ) < 2)
  exact ⟨h,select h.1.1,fun _ => cancellation⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSilentExample
