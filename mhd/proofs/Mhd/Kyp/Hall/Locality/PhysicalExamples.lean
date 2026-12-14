import Mhd.Kyp.Hall.Locality.PhysicalAffine
import Mhd.Kyp.Hall.Locality.SampledRadius
import Mhd.Kyp.Hall.Locality.PhysicalExamplesBounds
import Mhd.Kyp.Hall.Locality.SixteenSamples

/-!
# Equal scalar degrees, different physical radii

Both grids have scalar degree three. A linear velocity entry works at
six. At eight the velocity test rules out radius four, and the cubic
scalar certificate gives radius five.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
noncomputable section

open Polynomial Real Sampled Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments
open Mhd.Kyp.Hall.Locality.Sixteen (nodes nodes_cos quadratic_optimum cubic_optimum least_degree)
attribute [local simp] Matrix.cons_val_two

private theorem nodes_six : node 6 = ![(1:ℝ)/2,-1/2,-1] := by
  funext i
  change Fin 3 at i
  fin_cases i
  · exact (congrArg cos (show angle 6 _ = π/3 by norm_num [angle]; ring)).trans cos_pi_div_three
  · change cos _ = -1/2
    rw [show angle 6 _ = π-π/3 by norm_num [angle]; ring,cos_pi_sub,cos_pi_div_three]
    ring
  exact (congrArg cos (show angle 6 _ = π by norm_num [angle]; ring)).trans cos_pi

theorem degree_six : scalarDegree 6 = 3 := by
  refine le_antisymm (Nat.sInf_le (s := {d | Passes 6 d}) (full_degree 6)) ?_
  let w : Fin 3 → ℝ := ![2,-2,1]
  have hw : Moments 2 (node 6) w := by
    rw [nodes_six]
    change Moments (ι := Fin 3) 2 ![(1:ℝ)/2,-1/2,-1] w
    intro i
    fin_cases i <;> norm_num [w,Fin.sum_univ_three]
  by_contra h
  have he := (passes_iff _ _).mp (passes_min 6) w (hw.weaken (by omega))
  change 6 < mass w at he
  norm_num [mass,w,Fin.sum_univ_three] at he

/-- Interpolate 4y(p-u) = 27/25 and split the two mixed residuals equally. -/
def six : Design 4 := by
  let u : ℝ[X] := Polynomial.C (13/10) - Polynomial.C (26/25)*X
  let p : ℝ[X] := Polynomial.C (301/100) - Polynomial.C (98/25)*X + Polynomial.C (36/25)*X^2
  have hu : u.natDegree ≤ 1 := (natDegree_sub_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hp : p.natDegree ≤ 2 := (natDegree_add_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))))
    (natDegree_C_mul_X_pow_le _ _))
  have hw : (p-Polynomial.C (11/12)*(X*u)).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (max_le hp ((natDegree_C_mul_le _ _).trans
      (natDegree_mul_le.trans (by rw [natDegree_X]; omega))))
  have hv : (Polynomial.C (-5/6)*u).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans hu
  exact ⟨u,p,p-Polynomial.C (11/12)*(X*u),Polynomial.C (-5/6)*u,
    Or.inr (by omega),by omega,by omega,Or.inr (by omega)⟩

theorem six_passes (i : Fin (6/2)) : six.Passes (gap (m := 6) i) := by
  rw [gap,nodes_six]
  change Fin 3 at i
  fin_cases i <;> norm_num [Design.Passes,Test,six]

theorem fits_six : Fits 6 4 := ⟨six,six_passes⟩

private theorem nodes_eight : node 8 = nodes := by
  funext i
  rw [nodes_cos]
  norm_num [node,angle]

theorem degree_eight : scalarDegree 8 = 3 := by
  have he (d) : Passes 8 d ↔
      ∃ a : Coeff d, value a 1 = 1 ∧ ∀ i, |value a (nodes i)| < 1/6 := by
    rw [Passes,PassesAt,nodes_eight]
  exact le_antisymm (Nat.sInf_le (s := {d | Passes 8 d}) ((he 3).mpr least_degree.1))
    (least_degree.2 _ ((he _).mp (passes_min 8)))

theorem not_fits_eight : ¬ Fits 8 4 := by
  intro h
  have hh : PassesAt 8 2 (2/7) := h.velocity
  rw [PassesAt,nodes_eight] at hh
  obtain ⟨a,ha,hb⟩ := hh
  have he := (quadratic_optimum (2/7)).mp ⟨a,ha,fun i => (hb i).le⟩
  linarith only [he,Mhd.Kyp.Hall.Locality.Sixteen.r_bounds.1]

theorem fits_eight : Fits 8 5 := by
  obtain ⟨a,ha⟩ := (cubic_optimum (1/7)).mpr le_rfl
  exact fits_of_seventh (d := 2) (a := a) (by rw [nodes_eight]; exact ha)

theorem radii_six :
    scalarDegree 6 = 3 ∧ weakRadius 6 = 4 ∧ strictRadius 6 = 4 := by
  have hb := radius_bracket (m := 6) (by decide)
  have hu : strictRadius 6 ≤ 4 :=
    Nat.sInf_le (s := {R | (localStrictRates 6 R).Nonempty}) (fits_six.strict (by decide))
  have hd := degree_six
  omega

theorem radii_eight :
    scalarDegree 8 = 3 ∧ weakRadius 8 = 5 ∧ strictRadius 8 = 5 := by
  obtain ⟨hw,_,hb,hle,_⟩ := radius_bracket (m := 8) (by decide)
  have hu : strictRadius 8 ≤ 5 :=
    Nat.sInf_le (s := {R | (localStrictRates 8 R).Nonempty}) (fits_eight.strict (by decide))
  have hn : weakRadius 8 ≠ 4 := by
    intro h
    rw [h] at hw
    exact not_fits_eight ((weak_iff (by decide)).mp hw)
  have hd := degree_eight
  omega

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
