import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSingular

/-! # The physical segment through the origin

The length of the broken line from A through zero to B equals
the chord length exactly when some convex combination vanishes.
When the chord is nonzero, the zero time is unique.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTrace

open Electrostatics Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {A B : Space} {t : ℝ}

def travel (A B : Space) (t : ℝ) := A + t • (B-A)
def time (A B : Space) := ‖A‖ / (‖A‖ + ‖B‖)

theorem range (A B : Space) : time A B ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold time; positivity,div_le_one_of_le₀
    (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)⟩

theorem lengths (ht : t ∈ Icc (0:ℝ) 1) (zero : travel A B t = 0) :
    ‖A‖ = t * ‖B-A‖ ∧ ‖B‖ = (1-t)*‖B-A‖ := by
  have e : A = -(t • (B-A)) := eq_neg_of_add_eq_zero_left zero
  have f : B = (1-t) • (B-A) := by
    rw [sub_smul,one_smul,show t • (B-A) = -A from eq_neg_of_add_eq_zero_right zero]
    abel
  exact ⟨(congrArg norm e).trans (by rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]),
    (congrArg norm f).trans (by rw [norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2)])⟩

theorem equality (ht : t ∈ Icc (0:ℝ) 1) (zero : travel A B t = 0) :
    ‖B-A‖ = ‖A‖+‖B‖ := by
  obtain ⟨a,b⟩ := lengths ht zero
  linarith

theorem unique (ht : t ∈ Icc (0:ℝ) 1) (zero : travel A B t = 0) (live : B-A ≠ 0) :
    time A B = t := by
  rw [time,← equality ht zero,(lengths ht zero).1,mul_div_cancel_right₀ _
    (norm_ne_zero_iff.mpr live)]

theorem converse (h : ‖A‖ + ‖B‖ ≤ ‖B-A‖) : travel A B (time A B) = 0 := by
  have eq : ‖B-A‖ = ‖A‖+‖B‖ := (norm_sub_le B A).trans_eq (add_comm ..) |>.antisymm h
  by_cases e : ‖A‖ + ‖B‖ = 0
  · have z := norm_eq_zero.mp (show ‖A‖ = 0 by linarith [norm_nonneg A,norm_nonneg B])
    have w := norm_eq_zero.mp (show ‖B‖ = 0 by linarith [norm_nonneg A,norm_nonneg B])
    simp [travel,z,w]
  have inner : ⟪B,A⟫ = -(‖A‖ * ‖B‖) := by
    have s := norm_sub_sq_real B A
    rw [eq] at s
    linarith
  have cancel : ‖A‖ • B + ‖B‖ • A = 0 := by
    rw [← norm_eq_zero,← sq_eq_zero_iff,norm_add_sq_real,real_inner_smul_left,
      real_inner_smul_right,inner,norm_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (norm_nonneg _)]
    ring
  apply (smul_eq_zero.mp (show (‖A‖ + ‖B‖) • travel A B (time A B) = 0 from ?_)).resolve_left e
  rw [travel,smul_add,smul_smul,time,mul_div_cancel₀ _ e,smul_sub,add_smul]
  rw [← cancel]
  abel

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTrace
