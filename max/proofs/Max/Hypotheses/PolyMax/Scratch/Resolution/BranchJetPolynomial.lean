import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetChart
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormMass

/-! # Multiplication bounds on a sheared chart

For a homogeneous polynomial of degree k, substitution of the chart
has cost at most 3ᵏ times its coefficient size. Removing the axial
variable changes that operator by at most η6ᵏ times the same size.
The estimates hold on every finite sample, even with arbitrarily close
or repeated observations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetPolynomial

open MvPolynomial Finset BranchFormShear BranchJetFrame BranchFlatCost
open BranchFormMass (size)

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {w : ι → Space} {k : ℕ} {P : Form}
variable {η A : ℝ}

private theorem degree {d : Fin 3 →₀ ℕ}
    (hom : P.IsHomogeneous k) (mem : d ∈ P.support) :
    d 0 + d 1 + d 2 = k := by
  rw [← Fin.sum_univ_three,← Finsupp.degree_eq_sum,Finsupp.degree_eq_weight_one]
  exact hom (mem_support_iff.mp mem)

theorem evaluate {v : ι → Three} (hom : P.IsHomogeneous k)
    (h : ∀ j, Cost w (fun i => v i j) A) :
    Cost w (fun i => eval (v i) P) (size P * A^k) := by
  simp only [eval_eq',size,sum_mul]
  apply BranchJetRank.finite
  intro d mem
  have b := (((h 0).pow (d 0)).mul ((h 1).pow (d 1))).mul ((h 2).pow (d 2))
  rw [← pow_add,← pow_add,degree hom mem] at b
  simpa only [Fin.prod_univ_three] using b.scale (coeff d P)

private theorem change_power {f g : ι → ℝ}
    (a : Cost w f 3) (b : Cost w g 3) (near : Cost w (fun i => f i - g i) η) (j : ℕ) :
    Cost w (fun i => f i ^ j - g i ^ j) (η*6^j) := by
  have pos := near.pos
  induction j with
  | zero => simpa using (constant 0 w).mono (show |(0:ℝ)| ≤ η by rwa [abs_zero])
  | succ j ih =>
    refine (((ih.mul a).add ((b.pow j).mul near)).mono ?_).congr fun i => ?_
    · rw [pow_succ]
      have le := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (3:ℝ) ≤ 6) j
      linarith only [mul_le_mul_of_nonneg_right le pos,show 0 ≤ η*6^j by positivity]
    ring

theorem axial (hom : P.IsHomogeneous k) (F : Frame) (lo : 0 ≤ η) (hi : η ≤ 1)
    (w : ι → Space) :
    Cost w (fun i => eval (tilt F η (w i)) P - eval (plane F (w i)) P)
      (size P * (η*6^k)) := by
  simp only [eval_eq',← sum_sub_distrib,← mul_sub,size,sum_mul]
  apply BranchJetRank.finite
  intro d mem
  have row (j) := (movement F lo hi w j).mono (by norm_num : (3:ℝ) ≤ 6)
  have core := change_power (movement F lo hi w 2)
    ((planar F w 2).mono (by norm_num)) (error F lo w 2) (d 2)
  have estimate := ((((row 0).pow (d 0)).mul ((row 1).pow (d 1))).mul core).scale (coeff d P)
  refine (estimate.mono ?_).congr fun i => ?_
  · rw [← degree hom mem,pow_add,pow_add]
    exact le_of_eq (by ring)
  rw [Fin.prod_univ_three,Fin.prod_univ_three]
  simp only [tilt,if_neg (by decide : (0:Fin 3) ≠ 2),if_neg (by decide : (1:Fin 3) ≠ 2),
    add_zero]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetPolynomial
