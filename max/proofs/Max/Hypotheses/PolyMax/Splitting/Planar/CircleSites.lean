import Max.Hypotheses.PolyMax.Splitting.Planar.CircleSites.Hit
import Max.Hypotheses.PolyMax.Splitting.Planar.CircleSites.Limit
import Max.Hypotheses.PolyMax.Splitting.Planar.RankOne.Derivative
import Max.Hypotheses.PolyMax.Splitting.Planar.Implicit

/-! # In-plane pairs at singular equilibria of concyclic sites

If the spatial derivative vanishes, the normal eigenvalue vanishes.
The circle identity then forces the potential to be zero. The first
term of the field takes values in the plane off the circle, and obeys
a rotation identity on it. In both cases almost every strength
direction gives a regular planar hit and hence a pair. No isolation
assumption or sign restriction is needed.
-/

namespace Max.Hypotheses.PolyMax.Strength

open Electrostatics Filter Topology Set MeasureTheory AffineSubspace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q e : Fin n → ℝ} {x : Space}


open EuclideanGeometry PlaneTarget Intrinsic CircleSites

private theorem ae_planar_hit (hx : Equilibrium p q x) (mem : x ∈ affineSpan ℝ (range p))
    (dim : Module.finrank ℝ (vectorSpan ℝ (range p)) = 2) (circ : Concyclic (range p))
    (zero : fderiv ℝ (field p q) x = 0)
    {k : ℕ} {H : Space → Space} (a : Principal (field p q) x H k) :
    ∀ᵐ b : vectorSpan ℝ (range p), b ≠ 0 → PlanarHit (vectorSpan ℝ (range p)) H b := by
  let E := vectorSpan ℝ (range p)
  obtain ⟨m,unit,plane⟩ := normal E (by rw [show Module.finrank ℝ E = 2 from dim]; simp [Space])
  have perp (y : Space) : y ∈ E ↔ ⟪m,y⟫ = 0 := by
    rw [plane,Submodule.mem_orthogonal_singleton_iff_inner_right]
  have away (i) := (perp _).mp (RankOne.displacement mem i)
  obtain ⟨d,B,orth,r⟩ := relation circ unit away
  have sum : ∑ i, weight p q x i = 0 :=
    by_contra fun h => fderiv_ne_of_weight_sum hx.1 mem dim h zero
  have potential : Kelvin.potential p q x = 0 := by
    rw [r.potential,sum,hx.2,inner_zero_right,mul_zero,mul_zero,zero_add]
  rcases r.leading away a hx.1 potential with horizontal | ⟨rfl,rot⟩
  · have hm : m ≠ 0 := by rintro rfl; simp at unit
    exact polar a dim (fun y => (perp _).mpr (horizontal _)) plane unit
      (normal_zero a horizontal) (fun y hy =>
        nonzero_in_plane a horizontal hm hy ((perp _).mp y.property))
  · obtain ⟨i⟩ := RankOne.nonempty mem
    exact rot.hits a plane unit (r.ne i (hx.1 i)) orth

/-- A rank-zero root of a signed concyclic configuration produces an
in-plane pair for almost every direction of variation of the strengths.
The two points are distinct and may use the same or opposite signs. -/
theorem ae_paired_in_plane_circle (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0)
    (hx : Equilibrium p q x) (mem : x ∈ affineSpan ℝ (range p))
    (dim : Module.finrank ℝ (vectorSpan ℝ (range p)) = 2) (circ : Concyclic (range p))
    (zero : fderiv ℝ (field p q) x = 0) :
    ∀ᵐ e ∂volume, ∀ U ∈ 𝓝 x, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      OneSite.Opposite.Pair (fun h z => Equilibrium p (q + h) z ∧
        z ∈ affineSpan ℝ (range p)) U e t := by
  obtain ⟨H,k,_,a⟩ := exists_coulomb_principal hp hq hx
  let E := vectorSpan ℝ (range p)
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [show Module.finrank ℝ E = 2 from dim]; decide)
  have sub (e : Fin n → ℝ) : strengthMap p x e ∈ E := by
    simpa using! (field_mem mem e E.zero_mem)
  let L := (strengthMap p x).codRestrict E sub
  have onto : Function.Surjective L := by
    obtain ⟨i⟩ := RankOne.nonempty mem
    intro b
    obtain ⟨e,he⟩ := direction_le_range i hx.1 b.property
    exact ⟨e,Subtype.ext he⟩
  have good := ae_planar_hit hx mem dim circ zero a
  filter_upwards [ae_of_surjective_linear volume L onto
    (ae_neg ((volume.ae_ne (0 : E)).and good))] with e he U hU
  have ne : field p e x ≠ 0 := fun eq => he.1 (Subtype.ext (neg_eq_zero.mpr eq))
  exact paired_of_planar_in_plane hx.1 hU ne a mem (he.2 he.1)

end
end Max.Hypotheses.PolyMax.Strength
