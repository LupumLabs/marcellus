import Max.Fracture.CollectiveFracture
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Lower bounds for an affine segment of prescribed displacements on the current springs. -/

namespace Max.CollectiveFracture.LoadInterval

open scoped BigOperators

set_option autoImplicit false

variable {V E : Type*} (A : Instance V E)

/-- Move each prescribed displacement by its fraction of the registered increment. -/
def shifted (d : V → ℚ) (t : ℚ) : Instance V E :=
  { A with anchor := fun v => (A.anchor v).map (fun a => a + t * d v) }

private theorem elastic_interpolation (t : ℝ) (edges : Finset E) (u h : V → ℝ) :
    (1 - t) * A.elastic edges (fun v => u v - t * h v) +
      t * A.elastic edges (fun v => u v + (1 - t) * h v) =
      A.elastic edges u + t * (1 - t) * A.elastic edges h := by
  unfold Instance.elastic Instance.drop
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

private theorem corrected_bound {t x y z corr upper c lo hi : ℝ} (t0 : 0 ≤ t) (t1 : 0 ≤ 1 - t)
    (a : lo ≤ x + c) (b : hi ≤ y + c) (q : (1 - t) * x + t * y = z + t * (1 - t) * corr)
    (r : corr ≤ upper) :
    (1 - t) * lo + t * hi - t * (1 - t) * upper ≤ z + c := by
  have blend := add_le_add (mul_le_mul_of_nonneg_left a t1) (mul_le_mul_of_nonneg_left b t0)
  have loss := mul_le_mul_of_nonneg_left r (mul_nonneg t0 t1)
  linarith only [blend, q, loss]

private theorem endpoint_feasible (d : V → ℚ) (h : V → ℝ)
    (extend : ∀ v a, A.anchor v = some a → h v = (d v : ℝ)) (t : ℚ) (u : V → ℝ)
    (hu : (shifted A d t).Feasible u) :
    A.Feasible (fun v => u v - (t : ℝ) * h v) ∧
      (shifted A d 1).Feasible (fun v => u v + (1 - (t : ℝ)) * h v) := by
  have pin (v : V) (a : ℚ) (ha : A.anchor v = some a) :
      u v = (a : ℝ) + (t : ℝ) * h v := by
    have prescribed := hu v (a + t * d v) (by simp [shifted, ha])
    simpa [extend v a ha] using prescribed
  constructor
  · intro v a ha
    change u v - (t : ℝ) * h v = (a : ℝ)
    rw [pin v a ha]
    ring
  · intro v x hx
    cases ha : A.anchor v with
    | none => simp [shifted, ha] at hx
    | some a =>
      simp [shifted, ha] at hx
      subst x
      change u v + (1 - (t : ℝ)) * h v = ((a + d v : ℚ) : ℝ)
      rw [pin v a ha, extend v a ha]
      push_cast
      ring

variable [DecidableEq E]

private theorem energy_shifted (d : V → ℚ) (q : ℚ) (crack : Finset E) (w : V → ℝ) :
    (shifted A d q).energy crack w = A.energy crack w := rfl

private theorem retained_le (crack : Finset E) (h : V → ℝ) :
    A.elastic (A.current \ crack) h ≤ A.elastic A.current h := by
  unfold Instance.elastic
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
  intro e _ _
  have hk : (0 : ℝ) < A.stiffness e := by exact_mod_cast A.stiffness_pos e
  exact div_nonneg (mul_nonneg (le_of_lt hk) (sq_nonneg _)) (by norm_num)

/-- Endpoint lower bounds and an intact elastic upper bound for an extension of the anchor
increment certify every intermediate load in the same fracture context. -/
theorem correctedSecant {ctx : Context E} (d : V → ℚ) (h : V → ℝ)
    (extend : ∀ v a, A.anchor v = some a → h v = (d v : ℝ)) {t : ℚ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {L₀ L₁ U : ℝ} (hupp : A.elastic A.current h ≤ U)
    (h₀ : A.LowerBound ctx L₀) (h₁ : (shifted A d 1).LowerBound ctx L₁) :
    (shifted A d t).LowerBound ctx
      ((1 - (t : ℝ)) * L₀ + (t : ℝ) * L₁ - (t : ℝ) * (1 - (t : ℝ)) * U) := by
  intro crack u hc hu
  have tnon : 0 ≤ (t : ℝ) := by exact_mod_cast ht₀
  have omnon : 0 ≤ 1 - (t : ℝ) := by exact_mod_cast sub_nonneg.mpr ht₁
  obtain ⟨f₀, f₁⟩ := endpoint_feasible A d h extend t u hu
  have a := h₀ crack (fun v => u v - (t : ℝ) * h v) hc f₀
  have b := h₁ crack (fun v => u v + (1 - (t : ℝ)) * h v) hc f₁
  rw [energy_shifted] at b ⊢
  unfold Instance.energy at a b ⊢
  exact corrected_bound tnon omnon a b (elastic_interpolation A (t : ℝ) (A.current \ crack) u h)
    (le_trans (retained_le A crack h) hupp)

end Max.CollectiveFracture.LoadInterval
