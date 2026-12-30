import Max.Hypotheses.PolyMax.Projective.Diagonal
import Max.Hypotheses.PolyMax.ComplexDegree.Power
import Max.Hypotheses.PolyMax.LocalDegree.Stability

/-! # A regular endpoint for a product of powers -/

namespace Max.Hypotheses.PolyMax.Projective.Split

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Metric
open scoped Classical

variable {n b : ℕ} {d w c : Fin n → ℝ} {r : Fin b → ℝ}
  {y z a : Fin b → ℂ} {l : Fin b → ℕ} {ε δ : ℝ}

open Polynomial

def model (z a : Fin b → ℂ) (l : Fin b → ℕ) (ε : ℝ) (y : Fin b → ℂ) (i : Fin b) :=
  a i * ((z i - y i)^l i - (ε : ℂ)^l i)

theorem model_smooth (z a : Fin b → ℂ) (l : Fin b → ℕ) :
    ContDiff ℝ 2 (fun p : ℝ × (Fin b → ℂ) => model z a l p.1 p.2) := by
  apply contDiff_pi.mpr
  intro i
  unfold model
  have h : ContDiff ℝ 2 (fun p : ℝ × (Fin b → ℂ) => (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  exact contDiff_const.mul ((by fun_prop : ContDiff ℝ 2
    (fun p : ℝ × (Fin b → ℂ) => (z i - p.2 i)^l i)).sub (h.pow _))

private theorem model_jacobian (z a y : Fin b → ℂ) (l : Fin b → ℕ) (ε : ℝ) :
    fderiv ℝ (model z a l ε) y =
      diagonal (fun i => a i * (l i * (z i - y i)^(l i - 1) * (-1 : ℂ))) := by
  apply HasFDerivAt.fderiv
  refine hasFDerivAt_pi.mpr fun i => ?_
  have h : HasDerivAt (fun u : ℂ => a i * ((z i - u)^l i - (ε : ℂ)^l i))
      (a i * (l i * (z i - y i)^(l i - 1) * (-1 : ℂ))) (y i) :=
    ((((hasDerivAt_id' (y i)).const_sub (z i)).pow (l i)).sub_const _).const_mul _
  have g := (h.hasFDerivAt.restrictScalars ℝ).comp y (hasFDerivAt_apply (𝕜 := ℝ) i y)
  exact g

private theorem eq_iff (nz : ∀ i, a i ≠ 0) :
    model z a l ε y = 0 ↔ ∀ i, (z i - y i)^l i = (ε : ℂ)^l i := by
  simp [funext_iff,model,nz,sub_eq_zero]

private theorem model_pos (pos : ∀ i, 0 < l i) (nz : ∀ i, a i ≠ 0)
    (he : 0 < ε) (root : model z a l ε y = 0) :
    0 < (fderiv ℝ (model z a l ε) y).det := by
  rw [model_jacobian,diagonal_det]
  refine prod_pos fun i _ => pow_pos (norm_pos_iff.mpr ?_) _
  have h : z i - y i ≠ 0 := by
    intro eq
    have e := (eq_iff nz).mp root i
    rw [eq,zero_pow (pos i).ne'] at e
    exact (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr he.ne')) e.symm
  exact mul_ne_zero (nz i) (mul_ne_zero
    (mul_ne_zero (Nat.cast_ne_zero.mpr (pos i).ne') (pow_ne_zero _ h)) (by simp))

/-- All the simple solutions lie inside the chosen ball, including for an empty list. -/
theorem model_count (z : Fin b → ℂ) (pos : ∀ i, 0 < l i) (nz : ∀ i, a i ≠ 0)
    (he : 0 < ε) (lt : ε < δ) :
    ∃ S, LocalDegree.Positive (model z a l ε) (ball z δ) S ∧ S.card = ∏ i, l i := by
  let U := Fintype.piFinset fun i => nthRootsFinset (l i) ((ε : ℂ)^l i)
  let f := fun v : Fin b → ℂ => z - v
  have inj : Function.Injective f := sub_right_injective
  have nzε : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  have mem (v) : v ∈ U ↔ ∀ i, (v i)^l i = (ε : ℂ)^l i := by
    simp only [U,Fintype.mem_piFinset,mem_nthRootsFinset (pos _)]
  have roots (y) : y ∈ U.image f ↔ model z a l ε y = 0 := by
    rw [eq_iff nz]
    constructor
    · rintro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      intro i
      simpa [f] using (mem v).mp hv i
    intro h
    exact mem_image.mpr ⟨z-y,(mem _).mpr h,sub_sub_cancel z y⟩
  refine ⟨U.image f,⟨fun y => ?_,fun y hy => model_pos pos nz he ((roots _).mp hy)⟩,?_⟩
  · rw [roots,iff_comm,and_iff_right_iff_imp]
    intro h
    rw [mem_ball,dist_comm,dist_eq_norm]
    apply lt_of_le_of_lt _ lt
    rw [pi_norm_le_iff_of_nonneg he.le]
    intro i
    have e := congrArg norm ((eq_iff nz).mp h i)
    rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he] at e
    exact ((pow_left_inj₀ (norm_nonneg _) he.le (pos i).ne').mp e).le
  rw [Finset.card_image_of_injective _ inj]
  unfold U
  rw [Fintype.card_piFinset]
  exact prod_congr rfl fun i _ => ComplexDegree.card_roots (pos i) (pow_ne_zero _ nzε)

end
end Max.Hypotheses.PolyMax.Projective.Split
