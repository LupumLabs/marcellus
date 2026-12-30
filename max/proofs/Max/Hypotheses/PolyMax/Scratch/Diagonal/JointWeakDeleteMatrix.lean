import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFlight

/-! # A preconditioned ball for the entire transfer

The matrix acts on the actual field change. Checking the two physical
Jacobians with this same matrix suffices by convexity in the strengths.
The local argument uses differentiability only on the cleared ball.
The whole test is independent of any prescribed relative gain floor.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMatrix

open Electrostatics Conditioned Metric JointWeakDeleteFlight
open JointWeakDeleteRoute JointWeakDeleteSpine JointWeakDeleteTrace

set_option autoImplicit false
noncomputable section

abbrev Map := Space →L[ℝ] Space

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ}
  {x y : Space} {R : ℝ} {A : Map}

def Close (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (R : ℝ) (A : Map) :=
  ∀ y, dist x y ≤ R → ∀ v, ‖v - A (fderiv ℝ (field p q) y v)‖ ≤ 1 / 2 * ‖v‖

structure Base (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (R : ℝ) (A : Map) : Prop where
  pos : 0 < R
  clear : ∀ y, dist x y ≤ R → ∀ k, y ≠ p k
  close : Close p q x R A

def Fits (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) (R : ℝ) (A : Map) :=
  2 * ‖A (field p Q x - field p q x)‖ < R ∧ Close p Q x R A

theorem invertible (h : Close p Q x R A) (hy : dist x y ≤ R) :
    Function.Bijective (fderiv ℝ (field p Q) y) := by
  have inj : Function.Injective (fderiv ℝ (field p Q) y) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v zero
    have le := h y hy v
    rw [zero,map_zero,sub_zero] at le
    exact norm_le_zero_iff.mp (by linarith only [le])
  exact ⟨inj,(LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (field p Q) y).toLinearMap)).mp inj⟩

theorem lipschitz (clear : ∀ y, dist x y ≤ R → ∀ k, y ≠ p k) (h : Close p Q x R A)
    (hy : dist x y ≤ R) (hz : field p Q y = 0) :
    dist x y ≤ 2 * ‖A (field p Q x)‖ := by
  let B := closedBall x R
  let T := fun z => z - A (field p Q z)
  let M := fun z => ContinuousLinearMap.id ℝ Space - A.comp (fderiv ℝ (field p Q) z)
  have bound (z) (mem : z ∈ B) : dist x z ≤ R := (dist_comm ..).trans_le (mem_closedBall.mp mem)
  have der (z) (mem : z ∈ B) : HasFDerivWithinAt T (M z) B z :=
    ((hasFDerivAt_id z).fun_sub (A.hasFDerivAt.comp z
      (analyticAt_field (clear z (bound z mem)) Q).differentiableAt.hasFDerivAt)).hasFDerivWithinAt
  have op (z) (mem : z ∈ B) : ‖M z‖ ≤ (1/2:ℝ) :=
    (M z).opNorm_le_bound (by norm_num) (h z (bound z mem))
  have lip : dist (T x) (T y) ≤ 1/2 * dist x y := by
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_closedBall x R).norm_image_sub_le_of_norm_hasFDerivWithin_le der op
      (mem_closedBall.mpr ((dist_comm ..).trans_le hy))
      (mem_closedBall_self (dist_nonneg.trans hy))
  have step : dist x (T x) = ‖A (field p Q x)‖ := by rw [dist_eq_norm]; simp [T]
  rw [show T y = y by simp [T,hz]] at lip
  linarith only [step,lip,dist_triangle x (T x) y]

theorem combine {P : Fin n → ℝ}
    (clear : ∀ y, dist x y ≤ R → ∀ k, y ≠ p k)
    (h : Close p Q x R A) (g : Close p P x R A) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b = 1) : Close p (load Q P b) x R A := by
  intro z hz v
  have eq : v - A (fderiv ℝ (field p (load Q P b)) z v) =
      a • (v - A (fderiv ℝ (field p Q) z v)) +
      b • (v - A (fderiv ℝ (field p P) z v)) := by
    have ab : 1-b = a := by linarith only [e]
    rw [JointWeakDeleteScaling.derivative (clear z hz),ab,add_apply,smul_apply,smul_apply,
      map_add,map_smul,map_smul,smul_sub,smul_sub]
    have sum : a • v + b • v = v := by rw [← add_smul,e,one_smul]
    abel_nf
    linear_combination (norm := module) -sum
  rw [eq]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h z hz v) ha)
    (mul_le_mul_of_nonneg_left (g z hz v) hb)).trans_eq (by rw [← add_mul,e,one_mul])

theorem guarded (root : Equilibrium p q x) (base : Base p q x R A)
    (h : Fits p q Q x R A) : Guarded p q Q x R := by
  refine ⟨base.pos,base.clear,?_⟩
  intro t z near zero
  have close := combine base.clear base.close h.2 (sub_nonneg.mpr t.2.2) t.2.1
    (sub_add_cancel 1 t.val)
  refine ⟨(lipschitz base.clear close near zero).trans_lt ?_,invertible close near⟩
  rw [field_load,travel,root.2,zero_add,map_smul,norm_smul,Real.norm_of_nonneg t.2.1]
  have step := h.1
  rw [root.2] at step
  exact (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) t.2.2) (by norm_num : (0:ℝ) ≤ 2)).trans_lt step

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMatrix
