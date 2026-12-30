import Max.Hypotheses.PolyMax.Splitting.SingularAxis
import Max.Hypotheses.PolyMax.Splitting.SingularChart
import Max.Hypotheses.PolyMax.Splitting.SingularPower

/-! # A transverse power section at a singular direction

Project along the prescribed line onto the plane perpendicular to the
singular direction. The new leading field already has values in that
plane, so the choice of projection does not change its planar derivative.
-/

namespace Max.Hypotheses.PolyMax

open Filter Topology Asymptotics
open scoped RealInnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {f H K : Space → Space} {x v b : Space} {k l : ℕ}

namespace Singular

private theorem projected_power (h : Principal f x H k) (a : Principal H v K l)
    {E : ℂ →ₗᵢ[ℝ] Space} {P : Space →L[ℝ] ℂ}
    (left : ∀ y, ⟪y,v⟫ = 0 → E (P y) = y) (z : ℂ) :
    conj (P (K (E z))) = conj (P (K (E 1))) * z ^ l := by
  let W (u : ℂ) := P (K (E u))
  let T (u : ℂ) := (P.comp (fderiv ℝ K (E u))).comp E.toContinuousLinearMap
  have der (u) : HasFDerivAt W (T u) u :=
    P.hasFDerivAt.comp u ((a.analytic _).differentiableAt.hasFDerivAt.comp u
      E.toContinuousLinearMap.hasFDerivAt)
  have id (u y) : E (P (fderiv ℝ K (E u) y)) = fderiv ℝ K (E u) y :=
    left _ (by rw [a.symm, h.axis a, inner_zero_right])
  have symm (u s t) : ⟪T u s,t⟫ = ⟪s,T u t⟫ := by
    rw [← E.inner_map_map, ← E.inner_map_map s]
    change ⟪E (P (fderiv ℝ K (E u) (E s))),E t⟫ =
      ⟪E s,E (P (fderiv ℝ K (E u) (E t)))⟫
    rw [id,id,a.symm]
  have tr (u) : LinearMap.trace ℝ ℂ (T u).toLinearMap = 0 := by
    let F := (P.comp (fderiv ℝ K (E u))).toLinearMap
    have eq : E.toLinearMap.comp F = (fderiv ℝ K (E u)).toLinearMap := LinearMap.ext (id u)
    change LinearMap.trace ℝ ℂ (F.comp E.toLinearMap) = 0
    rw [LinearMap.trace_comp_comm',eq,a.trace]
  have euler (u) : T u u = (l : ℝ) • W u := by
    change P (fderiv ℝ K (E u) (E u)) = _
    rw [a.euler,map_smul]
  exact power a.pos der symm tr euler z

private theorem amplitude_ne (h : Principal f x H k) (a : Principal H v K l)
    {E : ℂ →ₗᵢ[ℝ] Space} {P : Space →L[ℝ] ℂ} {C : (ℝ × ℂ) ≃L[ℝ] Space}
    (eq : ∀ t z, C (t,z) = t • v + E z)
    (left : ∀ y, ⟪y,v⟫ = 0 → E (P y) = y) :
    conj (P (K (E 1))) ≠ 0 := by
  obtain ⟨y,hy⟩ := a.nontrivial
  obtain ⟨⟨t,z⟩,rfl⟩ := C.surjective y
  rw [eq,h.axis_add a] at hy
  intro he
  have e := projected_power h a left z
  rw [he,zero_mul] at e
  have hz : P (K (E z)) = 0 := by simpa using e
  apply hy
  exact (left _ (h.horizontal a _)).symm.trans (by rw [hz,map_zero])

end Singular

/-- A singular direction supplies a power section for every transverse target. -/
theorem singular_section (h : Principal f x H k) (hv : v ≠ 0)
    (a : Principal H v K l) (hb : inner ℝ b v ≠ 0) : Nonempty (PowerSection H b) := by
  obtain ⟨E,orth⟩ := Singular.plane hv
  obtain ⟨C,eq⟩ := Singular.chart orth (inner_self_ne_zero.mpr hv)
  obtain ⟨P,ker,left⟩ := Singular.projection orth hb
  let c := conj (P (K (E 1)))
  have hc : c ≠ 0 := Singular.amplitude_ne h a eq left
  let Q : Space →L[ℝ] ℂ := c⁻¹ • (Complex.conjCLE.toContinuousLinearMap.comp P)
  have val (y) : Q y = c⁻¹ * conj (P y) := rfl
  have qker (y) : Q y = 0 ↔ ∃ t : ℝ, y = t • b := by
    rw [val,← ker]
    simp [hc]
  have leading (z) : Q (K (E z)) = z ^ l := by
    rw [val,Singular.projected_power h a left]
    exact inv_mul_cancel_left₀ hc _
  refine ⟨⟨C,Q,qker,l,a.pos,?_⟩⟩
  have te : Tendsto E (𝓝 0) (𝓝 0) := by simpa using E.continuous.tendsto 0
  have err := (Q.isBigO_comp _ _).trans_isLittleO (a.error.comp_tendsto te)
  simpa only [Function.comp_def, E.norm_map, map_sub, leading, eq, one_smul] using err

end
end Max.Hypotheses.PolyMax
