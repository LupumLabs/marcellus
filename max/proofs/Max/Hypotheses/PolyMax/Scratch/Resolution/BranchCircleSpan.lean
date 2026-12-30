import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleIsolated
import Max.Hypotheses.PolyMax.Challenge.Outside
import Max.Hypotheses.PolyMax.WeightGeneric.Span
import Mathlib.Geometry.Euclidean.Circumcenter

/-! # Isolated roots over cospherical sites lie in their affine span

In particular no equilibrium off the site plane of a concyclic
configuration is isolated in three dimensions. Site coincidences,
zero charges, singular roots and a lower-dimensional span are allowed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSpan

open Electrostatics EuclideanGeometry AffineSubspace Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

theorem on_span (circ : Cospherical (range p)) (iso : x ∈ isolatedLocus p q) :
    x ∈ affineSpan ℝ (range p) := by
  by_cases h : n = 0
  · subst n
    apply Axial.isolated_on_span _ iso
    simpa using collinear_empty ℝ Space
  letI : NeZero n := ⟨h⟩
  let E := affineSpan ℝ (range p)
  have site (i) : p i ∈ E := mem_affineSpan ℝ (mem_range_self i)
  letI : Nonempty E := ⟨p 0,site 0⟩
  have sub : range p ⊆ E := range_subset_iff.mpr site
  obtain ⟨c,hc,R,dist⟩ := (cospherical_iff_exists_mem_of_finiteDimensional sub).mp circ
  change x ∈ E
  rw [← vsub_right_mem_direction_iff_mem hc x,vsub_eq_sub,
    ← Submodule.orthogonal_orthogonal E.direction,Submodule.mem_orthogonal]
  intro v hv
  by_cases zero : v = 0
  · rw [zero,inner_zero_left]
  have live := norm_ne_zero_iff.mpr zero
  have ring : BranchCircleSites.Ring p c (‖v‖⁻¹ • v) R := by
    constructor
    · simp [norm_smul,inv_mul_cancel₀ live]
    · intro i
      have d : p i-c ∈ E.direction := vsub_mem_direction (site i) hc
      rw [real_inner_smul_left,(Submodule.mem_orthogonal' _ _).mp hv _ d,mul_zero]
    intro i
    rw [← dist_eq_norm]
    exact dist _ (mem_range_self i)
  have eq := BranchCircleIsolated.plane ring iso
  rw [real_inner_smul_left] at eq
  exact (mul_eq_zero.mp eq).resolve_left (inv_ne_zero live)

theorem outside (circ : Cospherical (range p)) (q : Fin n → ℝ) :
    Disjoint (Challenge.outside q p) (isolatedLocus p q) := by
  rw [Challenge.outside_eq,disjoint_left]
  exact fun _ out iso => out.2 (on_span circ iso)

theorem regular (circ : Cospherical (range p))
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    Challenge.outside q p = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have root : Equilibrium p q x := Challenge.mem_iff.mp hx.1
  exact disjoint_left.mp (outside circ q) hx
    ⟨root,(reg x root).isolated.mono fun _ h t => h t.2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSpan
