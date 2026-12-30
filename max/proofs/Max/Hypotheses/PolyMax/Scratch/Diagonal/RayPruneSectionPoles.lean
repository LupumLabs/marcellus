import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionRational

/-! # Signed inverse squares on a pole-free annulus

The common denominator has two factors per axial source. Evaluating
the numerator at one unshared active pole proves it is nonzero,
including when all leading terms cancel. No separation among the
inner poles or among the outer poles is required.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionPoles

open Polynomial Finset RayPruneSectionHoles RayPruneSectionProjective
open RayPruneSectionDenominator RayPruneSectionRational

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {a b : ι → ℂ}
  {r R : ℝ} {d : ℕ} {j : ι}

def num (s : Finset ι) (a b : ι → ℂ) := ∑ i ∈ s, C (b i) * den (s.erase i) a

def term (s : Finset ι) (a b : ι → ℂ) (z : ℂ) :=
  ∑ i ∈ s, b i / (z-a i)^2

theorem degree (s : Finset ι) (a b : ι → ℂ) : (num s a b).natDegree ≤ 2*s.card := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ s.erase i, 2 := sum_le_sum (fun j _ => by simp [natDegree_pow])
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_comm]; exact Nat.mul_le_mul_left _ (card_erase_le ..)

theorem not_zero (mem : j ∈ s) (active : b j ≠ 0)
    (alone : ∀ i ∈ s, a i = a j → i = j) : num s a b ≠ 0 := by
  intro zero
  have eq : (num s a b).eval (a j) = 0 := by rw [zero,eval_zero]
  rw [num,eval_finsetSum,sum_eq_single_of_mem j mem] at eq
  · rw [eval_mul,eval_C,evaluation] at eq
    apply (mul_ne_zero active _ eq)
    rw [prod_ne_zero_iff]
    intro i hi
    obtain ⟨ne,mem'⟩ := mem_erase.mp hi
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun e => ne (alone i mem' e.symm)))
  intro i _ ne
  rw [eval_mul,evaluation,prod_eq_zero (mem_erase.mpr ⟨ne.symm,mem⟩) (by simp),mul_zero]

theorem value (h : Separate s a r R) (b : ι → ℂ) {z : ℂ} (hz : z ∈ ringSet r R) :
    quotient (num s a b) s a z = term s a b z := by
  rw [quotient,div_eq_iff (avoids h hz),num,eval_finsetSum,term,sum_mul]
  apply sum_congr rfl
  intro i hi
  have ne : z-a i ≠ 0 :=
    norm_pos_iff.mp (by linarith only [h.pos,hz.1,separation h hz hi])
  rw [eval_mul,eval_C,evaluation,evaluation,← mul_prod_erase _ _ hi,
    ← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 ne)]

theorem test (h : Separate s a r R) (mem : j ∈ s) (active : b j ≠ 0)
    (alone : ∀ i ∈ s, a i = a j → i = j) (budget : 8*s.card ≤ d) :
    Moderate (quotient (num s a b) s a) r R d :=
  moderate h (degree ..) (not_zero mem active alone) (by omega)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionPoles
