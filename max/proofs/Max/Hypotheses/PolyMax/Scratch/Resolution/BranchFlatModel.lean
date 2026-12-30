import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatNormal

/-! # A physical quadratic model with zero full derivative

On each coordinate axis, the four displacements from sources to the
origin are 1, −1, 2, −2 with respective charges 1, −1, −4, 4. The
first two moments cancel exactly while the third survives. The twelve
sites are distinct. The normalized quadratic is a nonzero multiple of
the gradient of the harmonic part of x³+y³+z³.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatModel

open Electrostatics Conditioned NormedSpace Finset SplitScale BranchSpectrum
open BranchFlatField BranchFlatKernel BranchFlatNormal
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def label : Fin 3 × Fin 4 ≃ Fin 12 := finProdFinEquiv

def basis (j : Fin 3) : Space := EuclideanSpace.single j 1

def offset : Fin 4 → ℝ := ![1,-1,2,-2]

def strength : Fin 4 → ℝ := ![1,-1,-4,4]

def p (i : Fin 12) := -(offset (label.symm i).2 • basis (label.symm i).1)

def q (i : Fin 12) := strength (label.symm i).2

theorem unit (j : Fin 3) : ‖basis j‖ = 1 := by simp [basis]

theorem offset_ne (k : Fin 4) : offset k ≠ 0 := by fin_cases k <;> norm_num [offset]

theorem active (i : Fin 12) : q i ≠ 0 := by
  unfold q
  generalize (label.symm i).2 = k
  fin_cases k <;> norm_num [strength]

theorem displacement (j : Fin 3) (k : Fin 4) :
    0 - p (label (j,k)) = offset k • basis j := by simp [p]

theorem distance (j : Fin 3) (k : Fin 4) : dist 0 (p (label (j,k))) = |offset k| := by
  rw [dist_eq_norm,displacement,norm_smul,Real.norm_eq_abs,unit,mul_one]

theorem off (i : Fin 12) : 0 ≠ p i := by
  obtain ⟨⟨j,k⟩,rfl⟩ := label.surjective i
  rw [← dist_pos,distance]
  exact abs_pos.mpr (offset_ne k)

theorem distinct : Function.Injective p := by
  rintro i l eq
  obtain ⟨⟨j,k⟩,rfl⟩ := label.surjective i
  obtain ⟨⟨s,t⟩,rfl⟩ := label.surjective l
  have val := congrArg (fun x : Space => (0-x) j) eq
  simp only [displacement,basis,PiLp.smul_apply,smul_eq_mul,PiLp.single_apply,
    if_true,mul_one] at val
  by_cases same : j = s
  · subst s
    rw [if_pos rfl,mul_one] at val
    have h : k = t := by
      fin_cases k <;> fin_cases t <;> norm_num [offset] at val <;> rfl
    rw [h]
  rw [if_neg same,mul_zero] at val
  exact (offset_ne k val).elim

theorem gap_one : gap p 0 = 1 := by
  refine le_antisymm ((nearest p 0 (label (0,0))).trans_eq (by rw [distance]; norm_num [offset])) ?_
  apply le_inf'
  intro i _
  obtain ⟨⟨j,k⟩,rfl⟩ := label.surjective i
  rw [distance]
  fin_cases k <;> norm_num [offset]

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

theorem slope_nine : slope p q 0 = 9 := by
  rw [Conditioned.slope,← label.sum_comp,Fintype.sum_prod_type]
  norm_num [distance,q,Fin.sum_univ_four,strength,offset]

theorem root : Equilibrium p q 0 := by
  refine ⟨off,?_⟩
  rw [field,← label.sum_comp,Fintype.sum_prod_type]
  apply sum_eq_zero
  intro j _
  simp only [weight,distance,displacement]
  norm_num [q,Fin.sum_univ_four,strength,offset,smul_smul]

theorem derivative : fderiv ℝ (field p q) 0 = 0 := by
  ext v
  rw [fderiv_field off,jacobian_apply,← label.sum_comp,Fintype.sum_prod_type]
  have cancel (j : Fin 3) :
      (∑ k, ((q (label (j,k)) / dist 0 (p (label (j,k)))^3) • v -
        (3*q (label (j,k)) / dist 0 (p (label (j,k)))^5 *
          ⟪0-p (label (j,k)),v⟫) • (0-p (label (j,k))))) = 0 := by
    simp only [distance,displacement]
    norm_num [q,Fin.sum_univ_four,strength,offset,
      real_inner_smul_left,smul_smul]
  simp only [cancel,sum_const_zero,zero_apply]

theorem flat (L : ℕ) : Flat p q 0 L := by
  rw [Flat,derivative,norm_zero,slope_nine]
  norm_num

private theorem odd (u w : Space) : quad (-u) w = -quad u w := by
  rw [quad,quad,inner_neg_left]
  module

private theorem axis (w : Space) (j : Fin 3) :
    (∑ k, (q (label (j,k)) / dist 0 (p (label (j,k)))^4) •
      quad (normalize (0-p (label (j,k)))) w) = (3/2:ℝ) • quad (basis j) w := by
  have eq (k : Fin 4) : normalize (0-p (label (j,k))) = (|offset k|⁻¹ * offset k) • basis j := by
    rw [NormedSpace.normalize,← dist_eq_norm,distance,displacement,smul_smul]
  simp only [eq,distance]
  norm_num [q,Fin.sum_univ_four,strength,offset,odd]
  module

theorem coefficient (w : Space) :
    term p q 0 w = (3/2:ℝ) • ∑ j, quad (basis j) w := by
  rw [term,← label.sum_comp,Fintype.sum_prod_type,smul_sum]
  exact sum_congr rfl fun j _ => axis w j

theorem formula (w : Space) (j : Fin 3) :
    leading p q 0 w j =
      (5*w j^2 - 2*(∑ k, w k)*w j - ∑ k, w k^2) / 4 := by
  rw [leading,gap_one,slope_nine,coefficient,PiLp.smul_apply,PiLp.smul_apply,
    WithLp.ofLp_sum,Finset.sum_apply]
  simp only [quad,basis,EuclideanSpace.inner_single_left,conj_trivial,one_mul,
    PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,PiLp.single_apply,
    EuclideanSpace.real_norm_sq_eq]
  simp only [mul_ite,mul_one,mul_zero,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,
    ← sum_mul,← mul_sum]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatModel
