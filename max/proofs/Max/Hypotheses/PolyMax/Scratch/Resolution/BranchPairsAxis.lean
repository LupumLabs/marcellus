import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsData
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsScale
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixAxis

/-! # Exact physical field on the normal to the pairs

The radius factor is positive throughout the family. On the entire
axis the fixed plane directions cancel in pairs. The residual signed
sum has exactly the normalization used in the scalar tests.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsAxis

open Electrostatics BranchArcSystem BranchPairsMoments BranchPairsDirections BranchPairsData
open BranchPairsScale BranchPairsSource
open BranchPairsTaylor (atom)
open BranchSixAxis (term)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {u : Idx m → Space} {t : ℝ}

theorem distance (tp : 0 ≤ t) (i : Idx m) (z : ℝ) {a : Space}
    (unit : ‖a‖ = 1) (plane : ⟪Z,a⟫ = 0) :
    dist (z • Z) (radius t i • a) =
      radius t i * Real.sqrt (1+z^2) * Real.sqrt (1+node i*arg t z) := by
  have rp := positive tp i
  have np : 0 ≤ node i := by unfold node; positivity
  have ap : 0 ≤ arg t z := by unfold arg; positivity
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [dist_eq_norm,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,plane,
    norm_smul,norm_smul,unit,BranchSixData.norm_Z,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos rp,mul_one,mul_one,sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  unfold radius arg
  rw [inv_pow,Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem pair (good : Good u) (tp : 0 ≤ t) (h z : ℝ) (i : Idx m) :
    term z (q t h (label i 0)) (p u t (label i 0)) +
      term z (q t h (label i 1)) (p u t (label i 1)) =
      (2*z*atom 1 (z^2)*(source (t*h^2) i * atom (node i) (arg t z))) • Z := by
  have rp := positive tp i
  have np : 0 ≤ node i := by unfold node; positivity
  have ap : 0 ≤ arg t z := by unfold arg; positivity
  rw [fst,snd,charge,charge,term,term,distance tp i z (good.unit i) (good.plane i),
    ← smul_neg,distance tp i z (by rw [norm_neg,good.unit]) (by rw [inner_neg_right,
    good.plane,neg_zero])]
  have eq : radius t i ^ 3 * source (t*h^2) i /
      (radius t i * Real.sqrt (1+z^2) * Real.sqrt (1+node i*arg t z))^3 =
      atom 1 (z^2)*(source (t*h^2) i * atom (node i) (arg t z)) := by
    unfold atom
    rw [one_mul]
    field_simp
  rw [eq]
  module

theorem actual (good : Good u) (tp : 0 ≤ t) (h z : ℝ) :
    field (p u t) (q t h) (z • Z) = axial m t h z • Z := by
  change (∑ k, term z (q t h k) (p u t k)) = _
  rw [BranchPairsData.sum,axial,BranchPairsSource.value,Finset.mul_sum,Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => pair good tp h z i

theorem off (good : Good u) (tp : 0 ≤ t) (z : ℝ) (k : Fin (N m)) : z • Z ≠ p u t k := by
  obtain ⟨i,j,rfl⟩ := labels k
  have dp := distance tp i z (good.unit i) (good.plane i)
  have dn := distance tp i z (a := -u i) (by rw [norm_neg,good.unit])
    (by rw [inner_neg_right,good.plane,neg_zero])
  have rp := positive tp i
  have np : 0 ≤ node i := by unfold node; positivity
  have ap : 0 ≤ arg t z := by unfold arg; positivity
  apply dist_pos.mp
  rw [smul_neg] at dn
  fin_cases j <;> simp [fst,snd,dp,dn] <;> positivity

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsAxis
