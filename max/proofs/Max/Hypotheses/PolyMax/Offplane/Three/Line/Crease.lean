import Max.Hypotheses.PolyMax.Offplane.Three.Line
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Injectivity along a line where a map agrees with a regular map

Let F agree, at the points of the closure of K near y, with a map G that has an invertible
strict derivative at y, and let n ≠ 0. `Line.injOn_crease`: the position of F along the line
through P across n is injective, near y, on the points of the closure of K that F sends into
that line.

Proof. By the inverse function theorem G is injective on a neighbourhood of y. Two such points
near y with equal position have equal images under F by `Line.ext`, hence under G, so they
are equal.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Line

open Set Filter Topology

set_option autoImplicit false

/-- Let F agree, at the points of the closure of K near y, with a map G that has an
invertible strict derivative at y, and let n ≠ 0. Then the position of F along the line
through P across n is injective, near y, on the points of the closure of K that F sends into
that line. -/
theorem injOn_crease {K : Set (ℝ × ℝ)} {F G : ℝ × ℝ → ℝ × ℝ} {n P y : ℝ × ℝ}
    {G' : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    (hG : HasStrictFDerivAt G (G' : ℝ × ℝ →L[ℝ] ℝ × ℝ) y)
    (agree : ∀ᶠ z in 𝓝 y, z ∈ closure K → F z = G z) (hn : n ≠ 0) :
    ∃ W ∈ 𝓝[fibre K F n P] y, InjOn (fun z => dot (turn n) (F z)) W := by
  set φ := hG.toOpenPartialHomeomorph G
  obtain ⟨A,hA,agA⟩ := Filter.eventually_iff_exists_mem.mp agree
  refine ⟨φ.source ∩ A ∩ fibre K F n P, inter_mem (mem_nhdsWithin_of_mem_nhds
    (inter_mem (φ.open_source.mem_nhds hG.mem_toOpenPartialHomeomorph_source) hA))
    self_mem_nhdsWithin,?_⟩
  rintro a ⟨⟨aφ,aA⟩,aK,aL⟩ b ⟨⟨bφ,bA⟩,bK,bL⟩ e
  have Fab : F a = F b := ext hn (aL.trans bL.symm) e
  rw [agA a aA aK,agA b bA bK] at Fab
  exact φ.injOn aφ bφ Fab

end Max.Hypotheses.PolyMax.Offplane.Line
