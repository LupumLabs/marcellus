import Max.Hypotheses.PolyMax.Bidegree.Divided.Basic
import Max.Hypotheses.PolyMax.Bidegree.Pair
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Divided differences for one row in the bidegree filtration

The product rule uses the first factor at the left endpoint and the
second factor at the right endpoint. It also gives the usual Leibniz
rule on the diagonal.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

open scoped Pointwise

set_option autoImplicit false
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {d e : Degree} {f g : Form α β}

private def Ready (d : Degree) (f : Form α β) : Prop :=
  f ∈ level α β d ∧ ∃ A : Point α β → Point α β → α ⊕ β → ℝ,
    (∀ u v, ∑ j, A u v j * (coord j u - coord j v) = f u - f v) ∧
    (∀ z j, A z z j = fderiv ℝ f z (direction j)) ∧
    ∀ j, PairBound (varDegree j) d (fun u v => A u v j)

private theorem Ready.const (c : ℝ) : Ready d (fun _ : Point α β => c) := by
  refine ⟨constant c d, 0, fun _ _ => by simp, fun _ _ => by simp, fun _ => .zero⟩

private theorem Ready.add (hf : Ready d f) (hg : Ready d g) : Ready d (f + g) := by
  obtain ⟨lf, A, af, df, bf⟩ := hf
  obtain ⟨lg, B, ag, dg, bg⟩ := hg
  refine ⟨(level α β d).add_mem lf lg, A + B, ?_, ?_, fun j => (bf j).add (bg j)⟩
  · intro u v
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, af, ag]
    ring
  · intro z j
    rw [fderiv_add ((smooth lf).differentiable one_ne_zero z)
      ((smooth lg).differentiable one_ne_zero z)]
    simp only [Pi.add_apply, add_apply, df, dg]

private theorem Ready.mul (hf : Ready d f) (hg : Ready e g) : Ready (d + e) (f * g) := by
  obtain ⟨lf, A, af, df, bf⟩ := hf
  obtain ⟨lg, B, ag, dg, bg⟩ := hg
  refine ⟨Bidegree.mul lf lg, fun u v j => f u * B u v j + A u v j * g v, ?_, ?_, ?_⟩
  · intro u v
    simp only [add_mul, Finset.sum_add_distrib, Pi.mul_apply]
    rw [show (∑ j, f u * B u v j * (coord j u - coord j v)) =
          f u * (g u - g v) by rw [← ag, Finset.mul_sum]; simp only [mul_assoc],
        show (∑ j, A u v j * g v * (coord j u - coord j v)) =
          (f u - f v) * g v by rw [← af, Finset.sum_mul]; simp only [mul_right_comm]]
    ring
  · intro z j
    rw [fderiv_mul ((smooth lf).differentiable one_ne_zero z)
      ((smooth lg).differentiable one_ne_zero z)]
    simp only [add_apply, smul_apply, smul_eq_mul, df, dg, mul_comm]
  · intro j
    have hf : PairBound 0 d (fun u _ => f u) := by
      simpa only [Pi.one_apply, mul_one] using
        (PairBound.pure (cost := 0) (total := d) lf (one 0) (by simp))
    have hg : PairBound 0 e (fun _ v => g v) := by
      simpa only [Pi.one_apply, one_mul] using
        (PairBound.pure (cost := 0) (total := e) (one 0) lg (by simp))
    have a := hf.mul (bg j)
    have b := (bf j).mul hg
    rw [zero_add] at a
    rw [add_zero] at b
    exact a.add b

private theorem Ready.coordinate (i : α ⊕ β) : Ready (varDegree i) (coord i) := by
  refine ⟨coord_mem i, fun _ _ => Pi.single i 1, ?_, ?_, ?_⟩
  · intro u v
    simp [Pi.single_apply]
  · intro z j
    have diff : fderiv ℝ (coord i) z (direction j) = coord i (direction j) := by
      cases i with
      | inl k =>
        have h := (hasFDerivAt_apply (𝕜 := ℝ) k z.1).comp z hasFDerivAt_fst
        exact congrArg (fun T : Point α β →L[ℝ] ℝ => T (direction j)) h.fderiv
      | inr k =>
        have h := (hasFDerivAt_apply (𝕜 := ℝ) k z.2).comp z hasFDerivAt_snd
        exact congrArg (fun T : Point α β →L[ℝ] ℝ => T (direction j)) h.fderiv
    rw [diff, coord_direction]
    simp [Pi.single_apply, eq_comm]
  · intro j
    by_cases h : j = i
    · subst j
      simpa only [Pi.single_eq_same, Pi.one_apply, one_mul] using
        (PairBound.pure (α := α) (β := β) (cost := varDegree i) (total := varDegree i)
          (one 0) (one 0) (by simp))
    · simp only [Pi.single_eq_of_ne h]
      exact .zero

/-- Divided differences with a fixed budget are closed under linear combinations. -/
private def admissible (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (d : Degree) : Submodule ℝ (Form α β) where
  carrier := {f | Ready d f}
  zero_mem' := Ready.const 0
  add_mem' := fun hf hg => Ready.add hf hg
  smul_mem' := by
    intro c f hf
    have h := (Ready.const (α := α) (β := β) (d := 0) c).mul hf
    rw [zero_add] at h
    exact h

private theorem admissible_left : level α β (1, 0) ≤ admissible α β (1, 0) := by
  rw [l1]
  refine sup_le (Submodule.one_le.mpr (Ready.const 1)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  exact Ready.coordinate (.inl i)

private theorem admissible_right : level α β (0, 1) ≤ admissible α β (0, 1) := by
  rw [r1]
  refine sup_le (Submodule.one_le.mpr (Ready.const 1)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  exact Ready.coordinate (.inr i)

private theorem admissible_add (hd : level α β d ≤ admissible α β d)
    (he : level α β e ≤ admissible α β e) : level α β (d + e) ≤ admissible α β (d + e) := by
  rw [add]
  exact Submodule.mul_le.mpr fun _ hf _ hg => Ready.mul (hd hf) (he hg)

private theorem admissible_all (d : Degree) : level α β d ≤ admissible α β d := by
  obtain ⟨a, b⟩ := d
  induction a with
  | succ a ih => exact admissible_add (d := (a, b)) (e := (1, 0)) ih admissible_left
  | zero =>
    induction b with
    | succ b ih => exact admissible_add (d := (0, b)) (e := (0, 1)) ih admissible_right
    | zero =>
      rw [zero]
      exact Submodule.one_le.mpr (Ready.const 1)

/-- A scalar divided-difference identity with the sharp coordinate cost. -/
theorem divided_row (hf : f ∈ level α β d) :
    ∃ A : Point α β → Point α β → α ⊕ β → ℝ,
      (∀ u v, ∑ j, A u v j * (coord j u - coord j v) = f u - f v) ∧
      (∀ z j, A z z j = fderiv ℝ f z (direction j)) ∧
      ∀ j, PairBound (varDegree j) d (fun u v => A u v j) :=
  (show Ready d f from admissible_all d hf).2

end
end Max.Hypotheses.PolyMax.Bidegree
