import Navier.Semantics.FreeSurfaceWeakCompactness
import Navier.Semantics.FreeSurfaceTimeRegularization

set_option autoImplicit false

namespace Navier.Semantics.FreeSurfaceWeakCompactnessRegressions

open Filter Set Topology MeasureTheory
open FreeSurfaceWeakCompactness FreeSurfaceStateSpace FreeSurfaceTimeRegularization

theorem zero_radius {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : ℕ → E) (bounded : ∀ n, ‖u n‖ ≤ 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ℓ : StrongDual ℝ E,
      Tendsto (fun n => ℓ (u (φ n))) atTop (𝓝 (ℓ 0)) := by
  obtain ⟨x, φ, _, norm_x, increasing, converges⟩ := exists_weak_subsequence u 0 bounded
  have zero : x = 0 := norm_eq_zero.mp (le_antisymm norm_x (norm_nonneg _))
  exact ⟨φ, increasing, zero ▸ converges⟩

theorem constant_sequence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : E) :
    ∃ (x : E) (φ : ℕ → ℕ), x = c ∧ x ∈ sequenceSpan (fun _ => c) ∧
      StrictMono φ ∧ ∀ ℓ : StrongDual ℝ E,
        Tendsto (fun _ : ℕ => ℓ c) atTop (𝓝 (ℓ x)) := by
  obtain ⟨x, φ, inSpan, _, increasing, converges⟩ :=
    exists_weak_subsequence (fun _ => c) ‖c‖ (fun _ => le_rfl)
  have pairing : inner ℝ (x - c) c = inner ℝ (x - c) x :=
    tendsto_nhds_unique tendsto_const_nhds (by
      simpa only [InnerProductSpace.toDual_apply_apply] using
        converges (InnerProductSpace.toDual ℝ E (x - c)))
  have self_zero : inner ℝ (x - c) (x - c) = 0 := by
    rw [inner_sub_right, ← pairing, sub_self]
  have norm_zero : ‖x - c‖ = 0 := by
    rw [real_inner_self_eq_norm_sq] at self_zero
    nlinarith [norm_nonneg (x - c)]
  exact ⟨x, φ, sub_eq_zero.mp (norm_eq_zero.mp norm_zero), inSpan, increasing, converges⟩

theorem signed_proper_span_ambient_tests :
    let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n =>
      if n % 2 = 0 then PiLp.single 2 0 1 else -PiLp.single 2 0 1
    sequenceSpan u ≠ ⊤ ∧
      ∃ (x : EuclideanSpace ℝ (Fin 2)) (φ : ℕ → ℕ), x 1 = 0 ∧ ‖x‖ ≤ 1 ∧
        StrictMono φ ∧ ∀ ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)),
          Tendsto (fun n => ℓ (u (φ n))) atTop (𝓝 (ℓ x)) := by
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n =>
    if n % 2 = 0 then PiLp.single 2 0 1 else -PiLp.single 2 0 1
  change sequenceSpan u ≠ ⊤ ∧ _
  let q : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  have axis (n : ℕ) : q (u n) = 0 := by
    dsimp [u]
    split_ifs <;> simp [q]
  have span_le : sequenceSpan u ≤ q.ker := by
    apply Submodule.topologicalClosure_minimal _ _ q.isClosed_ker
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    exact axis n
  have proper : sequenceSpan u ≠ ⊤ := by
    intro total
    have mem : (PiLp.single 2 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ∈ sequenceSpan u := by
      rw [total]
      trivial
    have zero : q (PiLp.single 2 1 (1 : ℝ)) = 0 := span_le mem
    norm_num [q] at zero
  have bounded (n : ℕ) : ‖u n‖ ≤ 1 := by
    dsimp [u]
    split_ifs <;> simp
  obtain ⟨x, φ, inSpan, norm_x, increasing, converges⟩ :=
    exists_weak_subsequence u 1 bounded
  exact ⟨proper, x, φ, span_le inSpan, norm_x, increasing, converges⟩

theorem temporal_L2_fixed_test (p : FreeSurfaceHilbert.Point) (a b : ℝ)
    (u : ℕ → Lp (W p) 2 (timeMeasure a b)) (C : ℝ)
    (bounded : ∀ n, ‖u n‖ ≤ C) :
    ∃ (x : Lp (W p) 2 (timeMeasure a b)) (φ : ℕ → ℕ),
      x ∈ sequenceSpan u ∧ ‖x‖ ≤ C ∧ StrictMono φ ∧
        ∀ test : Lp (W p) 2 (timeMeasure a b),
          Tendsto (fun n => ∫ t, inner ℝ (test t) (u (φ n) t) ∂timeMeasure a b)
            atTop (𝓝 (∫ t, inner ℝ (test t) (x t) ∂timeMeasure a b)) := by
  obtain ⟨x, φ, inSpan, norm_x, increasing, converges⟩ := exists_weak_subsequence u C bounded
  refine ⟨x, φ, inSpan, norm_x, increasing, ?_⟩
  intro test
  simpa only [innerSL_apply_apply, L2.inner_def] using converges (innerSL ℝ test)

end Navier.Semantics.FreeSurfaceWeakCompactnessRegressions
