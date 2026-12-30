import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeCofactor

/-! # An observed transfer inside the triple forces a signed margin

The normal annihilates both ends of the dipole. No comparison
between the two charges is required.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeVisible

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open JointThreeKernel JointThreeAngle JointThreeSource JointThreeTest JointThreeBalance
open JointThreeNormal JointThreeBend
open JointThreeProjection JointThreeError JointThreeGap
open JointMixedRegularTest (tol)
open SignSpread.EventModel JointMixedSliceMap JointOrderSpread JointSignalVolume
open JointWeakDeleteMerge (merge)
open JointOrderScale (Visible)
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}
  {ι : Fin 3 ↪ Fin n}

variable [NeZero n] {L W : ℕ} {B : Space →L[ℝ] Space}
  {k l : Axis} {i j : Fin n} {m : ℕ}

open JointThreeCofactor

theorem vanishes (sp : 0 < slope p q x)
    (hi : ⟪ray p x i,N⟫ = 0) (hj : ⟪ray p x j,N⟫ = 0) :
    ⟪N,JointOrderCharge.vector p q i j x⟫ = 0 := by
  have dir (l : Fin n) : JointMixedDipoleBound.dir x (p l) = ray p x l := by
    rw [ray,NormedSpace.normalize,JointMixedDipoleBound.dir,JointMixedDipoleBound.invR,
      dist_eq_norm]
  have eq := congrArg (fun z => ⟪z,N⟫) (JointOrderCharge.normalized p q i j x)
  simp only [real_inner_smul_left,JointMixedDipoleBound.change,inner_sub_left,dir,hi,hj,
    mul_zero,sub_zero] at eq
  rw [real_inner_comm]
  exact (mul_eq_zero.mp eq.symm).resolve_left sp.ne'

theorem high (h : Model ι p q Q x δ) (hi : i ∈ Set.range ι) (hj : j ∈ Set.range ι)
    (vis : Visible p q (merge q i j) k m x) :
    tol m ≤ 72*(|total ι p q Q x|+7*δ) := by
  obtain ⟨u,rfl⟩ := hi
  obtain ⟨v,rfl⟩ := hj
  have low : ({u,v} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (Finset.card_insert_le ..) (by simp)
  obtain ⟨a,_,out⟩ := Finset.exists_mem_notMem_of_card_lt_card low
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at out
  obtain ⟨N,hN,z⟩ := normal ι p x a
  exact readout h hN z (JointOrderCharge.size ..)
    (vanishes h.sp (z u (Ne.symm out.1)) (z v (Ne.symm out.2)))
    ((JointOrderSides.response h.root.1 h.sp ..).mp vis)

theorem margin (h : Model ι p q Q x (tol W)) (hi : i ∈ Set.range ι)
    (hj : j ∈ Set.range ι) (vis : Visible p q (merge q i j) k m x) (prec : m+10 ≤ W) :
    tol (m+8) ≤ |total ι p q Q x| := by
  have le := high h hi hj vis
  have err := JointOrderPivot.mono prec
  have pos := JointMixedRegularTest.pos m
  have eq8 : tol (m+8) = tol m / 256 := by rw [tol,tol,pow_add,mul_inv]; norm_num; ring
  have eq10 : tol (m+10) = tol m / 1024 := by rw [tol,tol,pow_add,mul_inv]; norm_num; ring
  linarith only [le,err,pos,eq8,eq10]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeVisible
