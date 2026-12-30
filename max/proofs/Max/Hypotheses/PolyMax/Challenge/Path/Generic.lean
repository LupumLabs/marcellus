import Max.Hypotheses.PolyMax.Challenge.Folds.Generic
import Max.Hypotheses.PolyMax.Challenge.Path.Intermediate

/-! # Paths with at most one singular equilibrium per parameter -/

namespace Max.Hypotheses.PolyMax.Challenge.Path

open Electrostatics Set Filter Topology MeasureTheory Gluing Folds

set_option autoImplicit false
noncomputable section

variable {n k m : ℕ}

/-- Perturb the whole segment by a single translation in parameter
space. The strengths are constant along the resulting path. -/
theorem generic_path (A : Sample n k) :
    ∃ l ≤ n-1, ∃ c > (0:ℝ), ∃ path : ℝ → P n,
      ContDiff ℝ 2 path ∧ (∃ q, Straight path q) ∧
      AtCount (path 0) k ∧ AtCount (path c) l ∧
      ∀ t ∈ Icc 0 c, Good (path t) ∧ Simple path t ∧
        (∀ i, 0 < A.q i * (path t).2 i) ∧
        0 < (∑ i, A.q i) * (∑ i, (path t).2 i) := by
  obtain ⟨l,small,c,pos,f,sm,straight,near⟩ := corridor A
  letI := volume_haar n
  have dense := Measure.dense_of_ae (μ := volume) (ae_simple f sm)
  obtain ⟨a,generic,first,last,through⟩ :=
    ((mem_closure_iff_frequently.mp (dense 0)).and_eventually near).exists
  refine ⟨l,small,c,pos,fun t => a+f t,contDiff_const.add sm,⟨_,straight.shift a⟩,
    first,last,fun t ht => ?_⟩
  obtain ⟨ok,sign,mass⟩ := through t ht
  exact ⟨ok,generic _ ok,sign,mass⟩

end
end Max.Hypotheses.PolyMax.Challenge.Path
