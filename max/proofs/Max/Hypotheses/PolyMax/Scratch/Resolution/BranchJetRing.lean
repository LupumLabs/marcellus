import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatModel
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartLine

/-! # An equatorial ring with a hidden axial parameter

The four sites ±e₀, ±e₁ have opposite-pair charges 1 and ε−1.
The central derivative is diag(2ε−6,6−4ε,2ε), while the entire
physical axial field equals 2εt/(1+t²)^(3/2) in the e₂ direction.
The two transverse directions retain gain five as ε decreases to zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRing

open Electrostatics Conditioned SplitScale BranchCone BranchEigen
open BranchFlatModel (basis unit)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def p : Fin 4 → Space := ![basis 0,-basis 0,basis 1,-basis 1]
def q (ε : ℝ) : Fin 4 → ℝ := ![1,1,ε-1,ε-1]
def e := basis 2
def R (t : ℝ) := Real.sqrt (1+t^2)

variable {ε : ℝ}

theorem distinct : Function.Injective p := by
  intro i j h
  have a := congrArg (fun x : Space => x 0 + 2*x 1) h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [p,basis] at a

theorem active (hi : ε ≤ 1/4) (i : Fin 4) : q ε i ≠ 0 := by
  fin_cases i <;> norm_num [q] <;> linarith

theorem total (ε : ℝ) : ∑ i, q ε i = 2*ε := by
  simp [q,Fin.sum_univ_four]
  ring

theorem unit_e : ‖e‖ = 1 := unit 2

theorem coord (v : Space) : ⟪e,v⟫ = v 2 := by
  simp [e,basis,EuclideanSpace.inner_single_left]

theorem unit_p (i : Fin 4) : ‖p i‖ = 1 := by fin_cases i <;> simp [p,unit]
theorem ortho (i : Fin 4) : ⟪e,p i⟫ = 0 := by rw [coord]; fin_cases i <;> simp [p,basis]

theorem distance (t : ℝ) (i : Fin 4) : dist (t • e) (p i) = R t := by
  rw [dist_eq_norm,R,← Real.sqrt_sq (norm_nonneg (t • e - p i)),norm_sub_sq_real,
    norm_smul,Real.norm_eq_abs,unit_e,unit_p,real_inner_smul_left,ortho]
  simp [sq_abs,add_comm]

theorem positive (t : ℝ) : 0 < R t := by unfold R; positivity

theorem away (t : ℝ) (i : Fin 4) : t • e ≠ p i :=
  dist_pos.mp ((positive t).trans_eq (distance t i).symm)

theorem off (i : Fin 4) : 0 ≠ p i := by simpa using away 0 i

theorem one (i : Fin 4) : dist 0 (p i) = 1 := by rw [dist_zero_left,unit_p]

theorem clearance : gap p 0 = 1 := by simp [gap,one]

theorem axial (ε t : ℝ) : field p (q ε) (t • e) = (2*ε*t / R t^3) • e := by
  simp only [field,Electrostatics.weight,distance]
  simp [Fin.sum_univ_four,q,p]
  module

theorem root (ε : ℝ) : Equilibrium p (q ε) 0 := by
  refine ⟨off,?_⟩
  simpa using axial ε 0

theorem scale (hi : ε ≤ 1/4) : slope p (q ε) 0 = 4-2*ε := by
  simp [Conditioned.slope,one,Fin.sum_univ_four,q,abs_of_nonpos (show ε-1 ≤ 0 by linarith)]
  ring

def diag (ε : ℝ) : Fin 3 → ℝ := ![2*ε-6,6-4*ε,2*ε]

theorem derivative (ε : ℝ) (v : Space) (i : Fin 3) :
    fderiv ℝ (field p (q ε)) 0 v i = diag ε i * v i := by
  rw [fderiv_field off,jacobian_apply]
  simp only [one]
  fin_cases i <;>
    simp [Fin.sum_univ_four,p,q,diag,basis,EuclideanSpace.inner_single_left] <;> ring

theorem axis (ε : ℝ) : Axis p (q ε) 0 e := by
  refine ⟨unit_e,2*ε,?_⟩
  ext i
  rw [derivative]
  fin_cases i <;> simp [diag,e,basis]

theorem gain (lo : 0 ≤ ε) (hi : ε ≤ 1/4) (v : Space) (h : ⟪e,v⟫ = 0) :
    5 * ‖v‖ ≤ ‖fderiv ℝ (field p (q ε)) 0 v‖ := by
  rw [coord] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three,derivative,Real.norm_eq_abs,sq_abs,mul_pow,h,mul_zero,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
  rw [mul_add]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change (5:ℝ)^2 ≤ (2*ε-6)^2
    nlinarith
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change (5:ℝ)^2 ≤ (6-4*ε)^2
  nlinarith

theorem strong (lo : 0 ≤ ε) (hi : ε ≤ 1/4) : Transverse p (q ε) 0 e 0 := by
  intro v h
  rw [pow_zero,one_mul,scale hi]
  exact (mul_le_mul_of_nonneg_right (by linarith : 4-2*ε ≤ 5) (norm_nonneg _)).trans
    (gain lo hi v h)

theorem regular (lo : 0 < ε) (hi : ε ≤ 1/4) : Nondegenerate p (q ε) 0 := by
  refine ⟨root ε,?_⟩
  have nz (i : Fin 3) : diag ε i ≠ 0 := by fin_cases i <;> simp [diag] <;> linarith
  refine ⟨?_,fun v => ⟨WithLp.toLp 2 fun i => v i / diag ε i,?_⟩⟩
  · intro u v h
    ext i
    have eq := congrArg (fun x : Space => x i) h
    rw [derivative,derivative] at eq
    exact mul_left_cancel₀ (nz i) eq
  ext i
  rw [derivative]
  exact mul_div_cancel₀ _ (nz i)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRing
