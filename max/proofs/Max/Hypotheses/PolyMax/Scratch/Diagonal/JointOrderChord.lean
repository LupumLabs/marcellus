import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderTarget

/-! # The actual root chord tests the signed dipole

For a symmetric trace-free derivative, twice the adjugate is twice
the square minus the squared Frobenius norm times the identity.
A chord between actual roots is an approximate kernel direction.
This converts the three coordinate signs to one angular test.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderChord

open Electrostatics Conditioned SignSpread EventModel JointWeakDeletePairs
open JointMixedLinear JointMixedSliceMap JointOrderSpread Resolution.SplitScale
open scoped RealInnerProductSpace Matrix
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y u v : Space} {A : Mat}

private theorem apply_J (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (v : Space) (k : Axis) :
    fderiv ℝ (field p q) x v k = ∑ i, J p q x k i * v i := by
  have eq : J p q x = EventPhysical.coeff p q x := by
    ext a b
    exact (EventPhysical.entries off _ a b).symm
  have e := congrFun (FoldCramer.entry p q x v) k
  rw [eq]
  exact e.symm

private theorem identity (tr : A.trace = 0) (sym : ∀ i j, A i j = A j i) (u v : Space) :
    2 * (∑ k, u k * read A k v) + energy A * ⟪u,v⟫ =
      2 * ∑ k, (∑ i, A k i * u i) * (∑ i, A k i * v i) := by
  rw [Matrix.trace_fin_three] at tr
  have eq : A 2 2 = -(A 0 0 + A 1 1) := by linarith
  simp only [energy,Fin.sum_univ_three,read_eq,replace,Matrix.det_fin_three,
    Matrix.updateCol_apply,PiLp.inner_apply,Real.inner_apply]
  norm_num [Axis,Fin.ext_iff]
  rw [sym 1 0,sym 2 0,sym 2 1,eq]
  ring

theorem adjugate (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (u v : Space) :
    2 * (∑ k, u k * read (J p q x) k v) + energy (J p q x) * ⟪u,v⟫ =
      2 * ⟪fderiv ℝ (field p q) x u, fderiv ℝ (field p q) x v⟫ := by
  rw [identity (trace_free off q) (symmetric p q x),PiLp.inner_apply]
  simp only [Real.inner_apply,apply_J off]

def orientation (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : ℝ :=
  if 0 < jac p q x then 1 else -1

theorem unit (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : |orientation p q x| = 1 := by
  unfold orientation
  split <;> simp

theorem opposite (h : JointMixedMate.plus p q x ≠ JointMixedMate.plus p q y) :
    orientation p q x = -orientation p q y := by
  unfold JointMixedMate.plus at h
  unfold orientation
  split_ifs <;> simp_all

theorem nonnegative (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    0 ≤ energy (J p q x) :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

variable [NeZero n]

theorem along (rx : Equilibrium p q x) (ry : Equilibrium p q y)
    : ‖fderiv ℝ (field p q) x (x-y)‖ ≤
      slope p q x * dist x y * (512 * (dist x y / gap p x)) := by
  by_cases close : dist x y ≤ gap p x / 2
  case neg =>
    rw [fderiv_field rx.1]
    refine (WeakSite.jacobian_bound q rx.1 _).trans ?_
    rw [← dist_eq_norm,mul_comm 4]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (slope_nonneg ..) dist_nonneg)
    have low : 1/2 ≤ dist x y / gap p x := (le_div_iff₀ (gap_pos rx.1)).mpr (by linarith)
    linarith
  have e := field_remainder (q := q) (gap_pos rx.1) (nearest _ _) close
  rw [rx.2,ry.2,sub_self,zero_sub,norm_neg] at e
  rw [← neg_sub y x,map_neg,norm_neg]
  exact e

theorem estimate (rx : Equilibrium p q x) (ry : Equilibrium p q y)
    (hv : ‖v‖ ≤ 1) :
    |⟪fderiv ℝ (field p q) x (x-y),fderiv ℝ (field p q) x v⟫| ≤
      2048 * (dist x y / gap p x) * slope p q x^2 * dist x y := by
  have dp := dist_nonneg (x := x) (y := y)
  have gp := gap_pos rx.1
  have sp := slope_nonneg p q x
  have lo : ‖fderiv ℝ (field p q) x v‖ ≤ 4 * slope p q x := by
    rw [fderiv_field rx.1]
    refine (WeakSite.jacobian_bound q rx.1 _).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right sp hv) (by norm_num)
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (along rx ry) lo
    (norm_nonneg _) (by positivity)).trans_eq (by ring))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderChord
