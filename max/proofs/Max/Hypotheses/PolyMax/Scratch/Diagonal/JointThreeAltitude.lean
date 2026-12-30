import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeVisible

/-! # An altitude test for the signed slope

Test the largest slope contributor against the line of
the two remaining sites. The offset of that line from the
root and the original gap are explicit in the hypothesis.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeAltitude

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

def Separated (ι : Fin 3 ↪ Fin n) (p : Fin n → Space) (x : Space) (m : ℕ) :=
  ∀ a, ∃ (v : Space) (c : ℝ), ‖v‖ = 1 ∧ (∀ b, b ≠ a → ⟪x-p (ι b),v⟫ = c) ∧
    max (gap p x) |c| ≤ 2^m * |⟪x-p (ι a),v⟫ - c|

theorem large (h : Model ι p q Q x δ) (small : δ ≤ 1/2) :
    ∃ a, 1 ≤ 6 * |coeff ι p q Q x a| := by
  have aff := JointMixedLinear.slope_affine p Q (Q-q) x (-1)
  rw [neg_one_smul,← sub_eq_add_neg,sub_sub_cancel,abs_neg,abs_one,one_mul] at aff
  have low : 1/2 ≤ slope p Q x / slope p q x := by
    rw [le_div_iff₀ h.sp]
    linarith only [aff,h.tail,mul_le_mul_of_nonneg_right small h.sp.le]
  have eq : (∑ i, |coeff ι p q Q x i|) = slope p Q x / slope p q x := by
    rw [Conditioned.slope,Finset.sum_div]
    refine Fintype.sum_of_injective ι ι.injective _ _ ?_ ?_
    · intro i hi
      simp [h.support _ hi]
    intro i
    simp [coeff,weight,abs_div,abs_of_nonneg dist_nonneg,abs_of_pos h.sp]
  obtain ⟨a,_,top⟩ := Finset.exists_max_image Finset.univ
    (fun i => |coeff ι p q Q x i|) Finset.univ_nonempty
  have hi := Finset.sum_le_card_nsmul _ _ _ top
  rw [eq,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
  push_cast at hi
  exact ⟨a,by linarith only [low,hi]⟩

theorem project (h : Model ι p q Q x δ) {a : Fin 3} (hv : ‖v‖ = 1) {c : ℝ}
    (plane : ∀ b, b ≠ a → ⟪x-p (ι b),v⟫ = c) :
    |coeff ι p q Q x a| * |⟪x-p (ι a),v⟫-c| ≤ δ*gap p x + |total ι p q Q x| * |c| := by
  have le := balance h hv
  have id (i) : ⟪ray p x i,v⟫ * dist x (p i) = ⟪x-p i,v⟫ := by
    have hd := dist_pos.mpr (h.root.1 i)
    rw [ray,NormedSpace.normalize,real_inner_smul_left,← dist_eq_norm]
    field_simp
  simp_rw [id] at le
  have eq : (∑ i, coeff ι p q Q x i * ⟪x-p (ι i),v⟫) - total ι p q Q x*c =
      coeff ι p q Q x a * (⟪x-p (ι a),v⟫-c) := by
    rw [total,Finset.sum_mul,← Finset.sum_sub_distrib,Fintype.sum_eq_single a
      (fun i hi => by rw [plane i hi,sub_self]),mul_sub]
  rw [← abs_mul,← eq,← abs_mul]
  exact (abs_sub ..).trans (add_le_add_left le _)

theorem mass (h : Model ι p q Q x (tol W)) (fine : m+4 ≤ W)
    (sep : Separated ι p x m) : tol (m+4) ≤ |total ι p q Q x| := by
  have small := JointOrderPivot.mono fine
  have eq : tol (m+4) = tol m/16 := by rw [tol,tol,pow_add,mul_inv]; norm_num; ring
  have hi : tol m ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  obtain ⟨a,hA⟩ := large h (by linarith only [small,eq,hi])
  obtain ⟨v,c,hv,plane,separate⟩ := sep a
  have work := project h hv plane
  let u := |⟪x-p (ι a),v⟫-c|
  have pos : 0 < u := pos_of_mul_pos_right
    ((gap_pos h.root.1).trans_le ((le_max_left ..).trans separate)) (by positivity)
  have b : 1 ≤ 6*(tol W+|total ι p q Q x|)*2^m := by
    apply le_of_mul_le_mul_right _ pos
    have f := mul_le_mul_of_nonneg_left ((le_max_left ..).trans separate) h.nonneg
    have g := mul_le_mul_of_nonneg_left ((le_max_right ..).trans separate)
      (abs_nonneg (total ι p q Q x))
    unfold u
    linarith only [f,g,work,mul_le_mul_of_nonneg_right hA pos.le]
  have l : tol m ≤ 6*(tol W+|total ι p q Q x|) :=
    (inv_le_iff_one_le_mul₀ (by positivity : (0:ℝ) < 2^m)).mpr b
  linarith only [l,eq,small,JointMixedRegularTest.pos m]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeAltitude
