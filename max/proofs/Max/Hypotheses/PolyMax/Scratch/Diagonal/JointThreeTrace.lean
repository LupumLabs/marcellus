import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeProducts

/-! # Use an unweighted variance on all three real labels

The matrix of pointwise multiplication by b X has real
eigenvalues even if the physical weights change sign.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeTrace

open Matrix JointThreeBasis JointThreeProducts
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
  {r W X Y b : Fin 3 → K} {ρ A B C D u v w : K}

def mult (ρ A B C u v : K) : Matrix (Fin 3) (Fin 3) K :=
  !![0,u,v; ρ,A,B; 0,B/2,C/2]

omit [CharZero K] in
theorem representation (t : Table W X Y b ρ A B C D u v w) :
    diagonal (b*X) * frame W X Y = frame W X Y * mult ρ A B C u v := by
  ext i j
  rw [diagonal_mul]
  fin_cases j <;> simp [mult,frame,Matrix.mul_apply,Fin.sum_univ_three]
  · linear_combination X i * t.scale i
  · have h := t.first i
    unfold prod at h
    linear_combination h
  have h := t.mixed i
  unfold prod at h
  linear_combination h

omit [CharZero K] in
theorem traces (L F P : Matrix (Fin 3) (Fin 3) K)
    (unit : IsUnit F) (comm : L * F = F * P) : L.trace = P.trace := by
  have u := F.isUnit_iff_isUnit_det.mp unit
  calc
    _ = (L * F * F⁻¹).trace := by rw [mul_assoc,mul_nonsing_inv _ u,mul_one]
    _ = _ := by rw [comm,trace_mul_cycle,nonsing_inv_mul _ u,one_mul]

theorem sum (h : Axes r W X Y) (t : Table W X Y b ρ A B C D u v w) :
    ∑ i, (b*X) i = A+C/2 ∧ ∑ i, ((b*X) i)^2 = 2*(u*ρ)+A^2+B^2+C^2/4 := by
  have eq := representation t
  have t₁ := traces _ _ _ h.independent eq
  have t₂ := traces (diagonal (b*X) * diagonal (b*X)) _ _ h.independent
    (show _ = frame W X Y * (mult ρ A B C u v * mult ρ A B C u v) by
      rw [mul_assoc,eq,← mul_assoc,eq,mul_assoc])
  rw [trace_diagonal] at t₁
  rw [diagonal_mul_diagonal,trace_diagonal] at t₂
  simp only [← sq] at t₂
  rw [sq (mult ρ A B C u v)] at t₂
  refine ⟨t₁.trans ?_,t₂.trans ?_⟩
  · simp [mult,Matrix.trace,Fin.sum_univ_three]
  simp [mult,Matrix.trace,Fin.sum_univ_three]
  ring

omit [CharZero K] in
theorem variance [LinearOrder K] [IsStrictOrderedRing K] (h : Axes r W X Y)
    (t : Table W X Y b ρ A B C D u v w) :
    (A+C/2)^2 ≤ 3*(2*(u*ρ)+A^2+B^2+C^2/4) := by
  obtain ⟨l,k⟩ := sum h t
  rw [← l,← k,Fin.sum_univ_three,Fin.sum_univ_three]
  let z := b*X
  linarith only [sq_nonneg (z 0-z 1),sq_nonneg (z 0-z 2),sq_nonneg (z 1-z 2)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeTrace
