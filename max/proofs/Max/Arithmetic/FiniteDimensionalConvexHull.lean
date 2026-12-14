import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Compact convex hulls in finite dimension -/

namespace Max

open Set
open scoped BigOperators Pointwise

set_option autoImplicit false

/-- Carathéodory's bound gives a compact parameter space for the whole hull. -/
theorem isCompact_convexHull_of_nonempty {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (compact : IsCompact s) (nonempty : s.Nonempty) :
    IsCompact (convexHull ℝ s) := by
  classical
  let N := Module.finrank ℝ E + 1
  let parameters : Set ((Fin N → ℝ) × (Fin N → E)) :=
    stdSimplex ℝ (Fin N) ×ˢ Set.pi univ (fun _ => s)
  let combine (p : (Fin N → ℝ) × (Fin N → E)) : E := ∑ i, p.1 i • p.2 i
  have same : convexHull ℝ s = combine '' parameters := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, _, z, w, supported, independent, positive, total, equals⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      obtain ⟨base, hBase⟩ := nonempty
      have card : Fintype.card ι ≤ N := independent.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb card)
      let weights := Function.extend e w 0
      let nodes := Function.extend e z (fun _ => base)
      have wOn (i : ι) : weights (e i) = w i := e.injective.extend_apply w 0 i
      have zOn (i : ι) : nodes (e i) = z i := e.injective.extend_apply z (fun _ => base) i
      have wOff (j : Fin N) (outside : j ∉ Set.range e) : weights j = 0 :=
        Function.extend_apply' w (fun _ => 0) j outside
      have wTotal : ∑ j, weights j = 1 := by
        rw [← Fintype.sum_of_injective e e.injective w weights wOff (fun i => (wOn i).symm), total]
      refine ⟨(weights, nodes), ⟨⟨?_, wTotal⟩, ?_⟩, ?_⟩
      · intro j
        change 0 ≤ weights j
        by_cases h : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := h
          rw [wOn]
          exact (positive i).le
        · rw [wOff j h]
      · intro j _
        change nodes j ∈ s
        by_cases h : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := h
          rw [zOn]
          exact supported (Set.mem_range_self i)
        · rw [show nodes j = base from Function.extend_apply' z (fun _ => base) j h]
          exact hBase
      · change ∑ j, weights j • nodes j = x
        rw [← Fintype.sum_of_injective e e.injective (fun i => w i • z i)
          (fun j => weights j • nodes j) (fun j hj => by simp [wOff j hj])
          (fun i => by rw [wOn, zOn]), equals]
    · rintro ⟨⟨weights, nodes⟩, ⟨⟨nonnegative, total⟩, supported⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype weights nodes nonnegative total
        (fun i => supported i (mem_univ i)) rfl
  rw [same]
  have parametersCompact : IsCompact parameters :=
    (isCompact_stdSimplex ℝ (Fin N)).prod (isCompact_univ_pi fun _ => compact)
  exact parametersCompact.image (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd))

end Max
