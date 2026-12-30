import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveQuartic

/-! # Measured third derivative and the signed residual

At scale k > 0, failure of the third derivative test at k−1 improves
the signed-moment bound on the remainder after the quadratic terms by
a factor 2^k. A chart of radius at most gap / 2^(k+20) already controls
the fourth-order error. At k = 0 the direct source bound suffices.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveCubic

open Electrostatics Conditioned SplitScale BranchCuspImplicit HeightMomentFrame
open BranchQuarticNormal BranchQuarticOrder BranchQuarticField BranchFlatMoment
open BranchFlatCost BranchFlatField Finset
open BranchBinarySlice (basis)

open scoped RealInnerProductSpace BranchCuspTensor

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {R : ℝ}
  {ι : Type} [Fintype ι] {v : ι → Space}

theorem move (U : Frame) (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (u v w : Space) :
    T (U ∘ p) q (U x) (U u) (U v) (U w) = U (T p q x u v w) := by
  have away : ∀ i, U x ≠ (U ∘ p) i := fun i => U.injective.ne (off i)
  have weights : raw (U ∘ p) q (U x) = raw p q x := by
    funext i
    simp only [raw,Function.comp_apply,U.isometry.dist_eq]
  apply ext_inner_left ℝ
  intro a
  obtain ⟨z,rfl⟩ := U.surjective a
  rw [U.inner_map_map,physical away,physical off,directions_eq,weights,BranchQuarticLine.move]

private theorem single (A : BranchCuspTensor.Trilinear) {v : Space} (one : ‖v‖ = 1) :
    ‖A v‖ ≤ ‖A‖ := by
  have h := @ContinuousLinearMap.unit_le_opNorm ℝ ℝ Space BranchCuspTensor.Bilinear _ _ _ _ _ _
    (RingHom.id ℝ) _ A v one.le
  exact h

theorem bound (U : Frame) (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) :
    ‖T (U ∘ p) q (U x)‖ ≤ ‖T p q x‖ := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun u hu => ?_
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun v hv => ?_
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun w hw => ?_
  obtain ⟨a,rfl⟩ := U.surjective u
  obtain ⟨b,rfl⟩ := U.surjective v
  obtain ⟨c,rfl⟩ := U.surjective w
  rw [move U off,U.norm_map]
  rw [U.norm_map] at hu hv hw
  apply ((T p q x a b).le_opNorm c).trans
  rw [hw,mul_one]
  apply ((T p q x a).le_opNorm b).trans
  rw [hv,mul_one]
  exact single (T p q x) hu

theorem trilinear (v : ι → Space) (A : BranchCuspTensor.Trilinear) (j : Fin 3) :
    Cost v (fun i => A (v i) (v i) (v i) j) (27*‖A‖) := by
  have eq (w : Space) : ∑ k, w k • basis k = w := by
    ext l
    simp [WithLp.ofLp_sum,Finset.sum_apply,basis,Pi.single_apply]
  have h (k : Fin 3) : Cost v (fun i => v i k * A (basis k) (v i) (v i) j) (9*‖A‖) := by
    apply ((coord v k).mul (bilinear v (A (basis k)) j)).mono
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left
      (single A (BranchHarmonicCubic.unit k)) (by norm_num)
  refine ((total h).mono ?_).congr ?_
  · simp
    linarith
  intro i
  conv_rhs => lhs; lhs; lhs; rw [← eq (v i),map_sum]
  simp only [_root_.sum_apply,map_smul,smul_apply,WithLp.ofLp_sum,
    Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]

variable [NeZero n]

def Weak (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (k : ℕ) : Prop :=
  k = 0 ∨ ¬Large p q x (k-1)

theorem Weak.rotate (h : Weak p q x k) (off : ∀ i, x ≠ p i) (U : Frame) :
    Weak (U ∘ p) q (U x) k := by
  rcases h with zero|bad
  · exact .inl zero
  right
  intro high
  rw [Large,slope_eq,gap_eq] at high
  exact bad (high.trans (mul_le_mul_of_nonneg_left (bound U off q) (by positivity)))

theorem cost (v : ι → Space) (off : ∀ i, x ≠ p i) (small : ¬Large p q x k) (j : Fin 3) :
    Cost v (fun i => third p q x (v i) j) (5*slope p q x / (gap p x^2 * 2^k)) := by
  have gp := gap_pos off
  have h : (2:ℝ)^k * gap p x^2 * ‖T p q x‖ < slope p q x := lt_of_not_ge small
  refine (((trilinear v (T p q x) j).scale (1/6)).mono ?_).congr ?_
  · rw [le_div_iff₀ (by positivity),abs_of_pos (by norm_num : (0:ℝ) < 1/6)]
    linarith only [h,show 0 ≤ (2:ℝ)^k * gap p x^2 * ‖T p q x‖ by positivity]
  intro i
  rw [taylor off,PiLp.smul_apply,smul_eq_mul]
  ring

theorem residual (box : UnitBox v) (off : ∀ i, x ≠ p i) (weak : Weak p q x k)
    (rp : 0 < R) (tiny : 2^(k+20)*R ≤ gap p x) (j : Fin 3) :
    Cost v (fun i => field p q (x + R • v i) j - field p q x j -
      R*fderiv ℝ (field p q) x (v i) j - R^2*term p q x (v i) j)
      (65536*R^3 / (gap p x)^2 * slope p q x / 2^k) := by
  have near : 32*R ≤ gap p x := (mul_le_mul_of_nonneg_right
    ((by norm_num : (32:ℝ) ≤ 2^20).trans (pow_le_pow_right₀ (by norm_num)
      (show 20 ≤ k+20 by omega))) rp.le).trans tiny
  by_cases zero : k = 0
  · simpa [zero] using BranchFlatField.expansion box off rp near q j
  have rem := BranchQuarticField.expansion box off rp near q j
  have part := (cost v off (weak.resolve_left zero) j).scale (R^3)
  refine ((rem.add part).mono ?_).congr (fun _ => sub_add_cancel ..)
  have gp := gap_pos off
  have sp : 0 ≤ slope p q x := by unfold Conditioned.slope; positivity
  have eq : k = (k-1)+1 := by omega
  rw [abs_of_pos (pow_pos rp _),eq]
  rw [eq] at tiny
  rw [pow_add _ (k-1+1) 20,pow_succ _ (k-1)] at tiny
  rw [Nat.add_sub_cancel,pow_succ _ (k-1)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right tiny sp,mul_nonneg gp.le sp]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveCubic
