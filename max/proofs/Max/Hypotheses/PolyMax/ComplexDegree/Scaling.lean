import Max.Hypotheses.PolyMax.ComplexDegree.Generic.Full

/-! # Changing units without losing the full complex fiber -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Lift

variable {n : ℕ} {p : Fin n → Space} {a : Fin n → ℂ}

theorem General.smul (gp : General p) {s : ℝ} (hs : s ≠ 0) : General (s • p) := by
  constructor
  · let e := (LinearEquiv.smulOfNeZero ℝ Space s hs).toAffineEquiv
    exact fun _ h => (gp.affine _ h).map' e.toAffineMap e.injective
  have d (i j) : sep (s • p) i j = ‖s‖^2 * sep p i j := by
    rw [sep,Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,mul_pow,sep]
  intro i j k ij ik jk
  rw [d,d,d,← mul_add]
  exact fun h => gp.oblique i j k ij ik jk (mul_left_cancel₀
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hs)) h)

private def rows (n : ℕ) (t : ℂ) : Point n →L[ℂ] Point n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => Sum.elim (t • (x ∘ Sum.inl)) (x ∘ Sum.inr)
    map_add' := by intro x y; funext j; cases j <;> simp [mul_add]
    map_smul' := by intro c x; funext j; cases j <;> simp [mul_left_comm]
  }

private theorem rows_injective {t : ℂ} (ht : t ≠ 0) : Function.Injective (rows n t) := by
  intro x y eq
  funext j
  cases j with
  | inl j => exact mul_left_cancel₀ ht (congrFun eq (.inl j))
  | inr i => exact congrFun eq (.inr i)

private theorem rescale (p : Fin n → Space) (a : Fin n → ℂ) (t : ℂ) :
    system p (t • a) = rows n t ∘ system p a := by
  funext x j
  cases j with
  | inr i => rfl
  | inl j =>
    change _ = t * system p a x (.inl j)
    simp only [system,Sum.elim_inl,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem rescale_iff {t : ℂ} (ht : t ≠ 0) (z : Point n) :
    system p (t • a) z = 0 ↔ system p a z = 0 := by
  rw [rescale,Function.comp_apply]
  exact ⟨fun e => rows_injective ht (e.trans (map_zero _).symm),
    fun e => (congrArg (rows n t) e).trans (map_zero _)⟩

/-- Only the three force rows change. The inverse-distance equations
and the solution points are identical. -/
theorem Full.smul (h : Full p a) {t : ℂ} (ht : t ≠ 0) : Full p (t • a) := by
  have inj : Function.Injective (rows n t) := rows_injective ht
  have eq := rescale p a t
  obtain ⟨S,size,mem,ok⟩ := h
  rw [Full,eq]
  refine ⟨S,size,fun z => (mem z).trans ?_,fun z hz => ?_⟩
  · exact ⟨fun e => (congrArg (rows n t) e).trans (map_zero _),
      fun e => inj (e.trans (map_zero _).symm)⟩
  have sol := ok z hz
  refine ⟨(congrArg (rows n t) sol.root).trans (map_zero _),?_⟩
  rw [((rows n t).hasFDerivAt.comp z
    (analytic_system p a z).differentiableAt.hasFDerivAt).fderiv]
  exact inj.comp sol.regular

end
end Max.Hypotheses.PolyMax.ComplexDegree
