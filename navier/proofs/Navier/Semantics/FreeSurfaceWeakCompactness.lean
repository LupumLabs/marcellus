import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

set_option autoImplicit false

namespace Navier.Semantics.FreeSurfaceWeakCompactness

open Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def sequenceSpan (u : ℕ → E) : Submodule ℝ E :=
  (Submodule.span ℝ (Set.range u)).topologicalClosure

theorem exists_weak_subsequence [CompleteSpace E] (u : ℕ → E) (C : ℝ)
    (bounded : ∀ n, ‖u n‖ ≤ C) :
    ∃ (x : E) (φ : ℕ → ℕ), x ∈ sequenceSpan u ∧ ‖x‖ ≤ C ∧ StrictMono φ ∧
      ∀ ℓ : StrongDual ℝ E,
        Tendsto (fun n => ℓ (u (φ n))) atTop (𝓝 (ℓ x)) := by
  let K := sequenceSpan u
  have separable : TopologicalSpace.IsSeparable (K : Set E) := by
    change TopologicalSpace.IsSeparable (closure (Submodule.span ℝ (range u) : Set E))
    exact ((Set.countable_range u).isSeparable.span (R := ℝ)).closure
  letI : TopologicalSpace.SeparableSpace K := separable.separableSpace
  letI : CompleteSpace K := Submodule.topologicalClosure.completeSpace _
  let v : ℕ → K := fun n =>
    ⟨u n, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))⟩
  let z : ℕ → WeakDual ℝ K := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ K (v n))
  have inBall : ∀ n, z n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C := by
    intro n
    change dist (InnerProductSpace.toDual ℝ K (v n)) 0 ≤ C
    simpa only [dist_zero_right, LinearIsometryEquiv.norm_map, Submodule.coe_norm] using
      bounded n
  obtain ⟨f, inBall_f, φ, increasing, converges⟩ :=
    (WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := K) 0 C) inBall
  let w : K := (InnerProductSpace.toDual ℝ K).symm (WeakDual.toStrongDual f)
  have norm_w : ‖w‖ ≤ C := by
    have bound_f : ‖WeakDual.toStrongDual f‖ ≤ C := by
      simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right] using inBall_f
    simpa only [w, LinearIsometryEquiv.norm_map] using bound_f
  refine ⟨(w : E), φ, w.property, norm_w, increasing, ?_⟩
  intro ℓ
  let restricted : StrongDual ℝ K := ℓ.comp K.subtypeL
  let y : K := (InnerProductSpace.toDual ℝ K).symm restricted
  have eval_seq (n : ℕ) : z (φ n) y = ℓ (u (φ n)) := by
    change inner ℝ (v (φ n)) y = restricted (v (φ n))
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have eval_limit : f y = ℓ (w : E) := by
    change WeakDual.toStrongDual f y = restricted w
    calc
      WeakDual.toStrongDual f y = inner ℝ w y :=
        (InnerProductSpace.toDual_symm_apply).symm
      _ = inner ℝ y w := real_inner_comm _ _
      _ = restricted w := InnerProductSpace.toDual_symm_apply
  have evaluated := ((WeakDual.eval_continuous y).tendsto f).comp converges
  change Tendsto (fun n => z (φ n) y) atTop (𝓝 (f y)) at evaluated
  simpa only [eval_seq, eval_limit] using evaluated

end Navier.Semantics.FreeSurfaceWeakCompactness
