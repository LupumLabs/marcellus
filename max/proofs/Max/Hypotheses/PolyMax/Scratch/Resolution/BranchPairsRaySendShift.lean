import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendMoment

/-! # Single-label signed variation

Projecting the full vector equation onto the strip normal gives the
signed inverse-cube moment exactly. The transferred kernel is that
of the receiver minus that of the sender, at the same observation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendShift

open Electrostatics BranchCircleInverse BranchPairsMoments BranchPairsData
open SignSpread SignSpread.Graph Diagonal Filter Topology Metric Set
open BranchPairsRaySendPath
open BranchArcSystem BranchPairsDirections BranchPairsChart BranchPairsRayJet
open scoped RealInnerProductSpace ContDiff
open BranchPairsRaySendMoment

set_option autoImplicit false
noncomputable section


variable {m : ℕ} {u : Idx m → Space} {t h : ℝ}

def slot (k : Fin (N m)) : Idx m :=
  (finProdFinEquiv.symm k : Idx m × Fin 2).1

def jump (u : Idx m → Space) (t : ℝ) (i j : Fin (N m)) (w : ℝ × Space) :=
  q t w.1 i * ((dist w.2 (p u t j)^3)⁻¹ - (dist w.2 (p u t i)^3)⁻¹)

theorem change (u : Idx m → Space) (t h : ℝ) (i j : Fin (N m)) (s : ℝ) (y : Space) :
    mass (p u t) (mix (q t h) i j s) y =
      amount u t (h,y) + s * jump u t i j (h,y) := by
  simp [mix,merge,edge,RaySignedPlan.add,mass,amount,jump,div_eq_mul_inv,mul_sub,add_mul,
    sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,ite_mul]
  ring

theorem projection (good : Good u) (t : ℝ) (Q : Fin (N m) → ℝ) (y : Space) :
    ⟪Z,field (p u t) Q y⟫ = axial y * mass (p u t) Q y := by
  rw [mass,Finset.mul_sum,field,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : ⟪Z,p u t i⟫ = 0 := by
    obtain ⟨b,k,rfl⟩ := labels i
    fin_cases k <;> simp [fst,snd,real_inner_smul_right,good.plane]
  rw [real_inner_smul_right,inner_sub_right,eq,sub_zero,mul_comm]
  rfl

theorem on_axis (good : Good u) (tp : 0 ≤ t) (h z : ℝ) :
    z * amount u t (h,z • Z) = BranchPairsScale.axial m t h z := by
  have e := projection good t (q t h) (z • Z)
  rw [BranchPairsAxis.actual good tp h z,axial,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,BranchSixData.norm_Z,one_pow,mul_one,mul_one] at e
  exact e.symm

theorem center (good : Good u) (tp : 0 < t) (k : Fin (N m)) :
    dist (0:Space) (p u t k) = radius t (slot k) := by
  obtain ⟨i,j,rfl⟩ := labels k
  have e : slot (label i j) = i := by simp [label,slot]
  rw [e,dist_zero_left]
  fin_cases j <;> simp [fst,snd,good.unit,norm_smul,abs_of_pos (BranchPairsData.positive tp.le i)]

theorem active (good : Good u) (tp : 0 < t) {i j : Fin (N m)} (ne : slot i ≠ slot j) :
    jump u t i j 0 ≠ 0 := by
  have qi : q t 0 i ≠ 0 := by
    obtain ⟨a,k,rfl⟩ := labels i
    rw [charge,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_ne_zero (pow_ne_zero _ (BranchPairsData.positive tp.le _).ne')
      (BranchPairsSource.active _)
  rw [jump,Prod.fst_zero,Prod.snd_zero,center good tp i,center good tp j]
  apply mul_ne_zero qi
  apply sub_ne_zero.mpr
  intro eq
  have e := (Odd.strictMono_pow (by decide : Odd 3)).injective (inv_injective eq)
  have pos (k : Fin (N m)) : 0 ≤ 1 + node (slot k)*t := by unfold node; positivity
  rw [radius,radius,inv_inj,Real.sqrt_inj (pos j) (pos i),add_right_inj] at e
  exact ne ((BranchPairsMoments.inj m) (mul_right_cancel₀ tp.ne' e.symm))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendShift
