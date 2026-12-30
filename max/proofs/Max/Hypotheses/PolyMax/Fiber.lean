import Max.Hypotheses.PolyMax.Regions
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # Regular fibers of a rational map

Only the counted preimages need nonvanishing denominators and invertible
derivatives. Singular components elsewhere do not affect the estimate.
-/

namespace Max.Hypotheses.PolyMax

open MvPolynomial Topology Filter

set_option autoImplicit false
noncomputable section

variable {σ ι : Type*} [Fintype σ] [Fintype ι] {D : ℕ}

/-- The fiber bound used to integrate Jacobian minors of rational coordinates. -/
theorem rational_fiber_bound (hd : 0 < D)
    (p q : σ → MvPolynomial σ ℝ) (dp : ∀ j, (p j).totalDegree ≤ D)
    (dq : ∀ j, (q j).totalDegree ≤ D) {x : ι → σ → ℝ} (inj : Function.Injective x)
    (away : ∀ i j, eval (x i) (q j) ≠ 0)
    (t : σ → ℝ) (f : (σ → ℝ) → σ → ℝ)
    (repr : ∀ z j, eval z (q j) ≠ 0 → f z j = eval z (p j) / eval z (q j))
    (hit : ∀ i, f (x i) = t)
    (regular : ∀ i, ∃ A : (σ → ℝ) ≃L[ℝ] (σ → ℝ),
      HasStrictFDerivAt f (A : (σ → ℝ) →L[ℝ] (σ → ℝ)) (x i)) :
    Fintype.card ι ≤ (2 * D) ^ Fintype.card σ := by
  let g (j : σ) := p j - C (t j) * q j
  let P := ∑ j, g j ^ 2
  have deg : P.totalDegree ≤ 2 * D := by
    refine totalDegree_finsetSum_le fun j _ => (totalDegree_pow ..).trans ?_
    apply Nat.mul_le_mul_left
    exact (totalDegree_sub ..).trans (max_le (dp j)
      ((totalDegree_mul ..).trans (by simpa only [totalDegree_C, zero_add] using dq j)))
  have nn (z : σ → ℝ) : 0 ≤ eval z P := by
    simp only [P, map_sum, map_pow]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have eq (z : σ → ℝ) (h : ∀ j, eval z (q j) ≠ 0) : eval z P = 0 ↔ f z = t := by
    simp only [P, map_sum, map_pow]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _), funext_iff]
    simp [g, repr z _ (h _), div_eq_iff (h _), sub_eq_zero]
  refine isolated_zero_bound (by positivity) deg nn inj
    (fun i => (eq _ (away i)).mpr (hit i)) ?_
  intro i
  obtain ⟨A, ha⟩ := regular i
  have near : ∀ᶠ z in 𝓝 (x i), ∀ j, eval z (q j) ≠ 0 :=
    eventually_all.mpr fun j => ((q j).continuous_eval.tendsto _).eventually_ne (away i j)
  filter_upwards [near, ha.eventually_left_inverse] with z hz inv zero
  have same : f z = f (x i) := ((eq _ hz).mp zero).trans (hit i).symm
  exact inv.symm.trans (by rw [same, ha.localInverse_apply_image])

end
end Max.Hypotheses.PolyMax
