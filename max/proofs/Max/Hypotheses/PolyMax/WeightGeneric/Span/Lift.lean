import Max.Hypotheses.PolyMax.WeightGeneric.Span.Slice

/-! # Lifting regularity from the fixed normal slice

At a zero of vanishing total inverse-cube weight the derivative is a
sum of rank-one forms in the displacements. The isometry used to fold
the point into the slice carries every vector in the kernel to a vector
whose projection into the slice lies in the intrinsic kernel.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics AffineSubspace MeasureTheory Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : ι → V} {q : ι → ℝ} {x : V}

namespace Intrinsic

variable {E : Submodule ℝ V} {a : ι → E} {y : E}

omit [Fintype ι] in
private theorem distances (U : V ≃ₗᵢ[ℝ] V)
    (d : ∀ i, (↑(y - a i) : V) = U (x - p i)) (i : ι) :
    dist y (a i) = dist x (p i) := by
  rw [dist_eq_norm,Submodule.coe_norm,d,U.norm_map,dist_eq_norm]

private theorem folded (U : V ≃ₗᵢ[ℝ] V) (d : ∀ i, (↑(y - a i) : V) = U (x - p i))
    (hx : Equilibrium p q x) : Equilibrium a q y := by
  refine ⟨fun i => dist_ne_zero.mp ((distances U d i).trans_ne (dist_ne_zero.mpr (hx.1 i))),?_⟩
  apply E.subtype_injective
  have eq := congrArg U hx.2
  simp only [field, weight, map_sum, map_smul, map_zero, Submodule.subtype_apply, d,
    distances U d] at eq ⊢
  exact eq

private theorem formula (total : (∑ i, weight p q x i) = 0) (v : V) :
    jacobian p q x v = -∑ i, (3 * q i / dist x (p i)^5 * ⟪x - p i,v⟫) • (x - p i) := by
  unfold weight at total
  rw [jacobian_apply,Finset.sum_sub_distrib,← Finset.sum_smul,total,zero_smul,zero_sub]

private theorem normal [FiniteDimensional ℝ V] (U : V ≃ₗᵢ[ℝ] V) (d : ∀ i, (↑(y - a i) : V) = U (x - p i))
    (total : (∑ i, weight p q x i) = 0) (reg : Nondegenerate a q y)
    {v : V} (null : jacobian p q x v = 0) : ∀ i, ⟪x - p i,v⟫ = 0 := by
  obtain ⟨u,hu,w,hw,eq⟩ := E.exists_add_mem_mem_orthogonal (U v)
  let b : E := ⟨u,hu⟩
  have inner (i) : ⟪y - a i,b⟫ = ⟪x - p i,v⟫ := by
    rw [← U.inner_map_map,← d,eq,inner_add_right,
      (E.mem_orthogonal _).mp hw _ (y - a i).property,add_zero]
    rfl
  have mass0 : (∑ i, weight a q y i) = 0 := by
    simpa only [weight,distances U d] using total
  have hb : b = 0 := by
    apply reg.2.1
    rw [map_zero,fderiv_field reg.1.1,formula mass0]
    apply E.subtype_injective
    rw [formula total] at null
    have h := congrArg U null
    simp only [map_neg,map_sum,map_smul,map_zero,Submodule.subtype_apply,
      inner,d,distances U d] at h ⊢
    exact h
  intro i
  rw [← inner,hb,inner_zero_right]

theorem equal_distances (hx : Equilibrium p q x) (total : (∑ i, weight p q x i) = 0)
    {z : V} (same : ∀ i, dist z (p i) = dist x (p i)) : Equilibrium p q z := by
  have hw : weight p q z = weight p q x := by funext i; rw [weight,weight,same]
  refine ⟨fun i => dist_ne_zero.mp ((same i).trans_ne (dist_ne_zero.mpr (hx.1 i))),?_⟩
  rw [field_eq,hw,total,zero_smul]
  simpa only [field_eq,total,zero_smul] using hx.2

/-- Away from the affine span, a regular slice cuts the distance fiber
transversally. The two assertions give the local fiber and its tangent. -/
theorem lift [FiniteDimensional ℝ V] {g : V → E} (cont : Continuous g)
    (turn : ∀ z, ∃ U : V ≃ₗᵢ[ℝ] V, ∀ i, (↑(g z - a i) : V) = U (z - p i))
    (reg : ∀ z, Equilibrium a q z → Nondegenerate a q z)
    (hx : Equilibrium p q x) (total : (∑ i, weight p q x i) = 0) :
    (∀ᶠ z in 𝓝 x, Equilibrium p q z ↔ ∀ i, dist z (p i) = dist x (p i)) ∧
    ∀ v, fderiv ℝ (field p q) x v = 0 ↔ ∀ i, ⟪x - p i,v⟫ = 0 := by
  obtain ⟨U,d⟩ := turn x
  have good := reg _ (folded U d hx)
  constructor
  · filter_upwards [(cont.tendsto x).eventually good.isolated] with z near
    refine ⟨fun hz i => ?_, equal_distances hx total⟩
    obtain ⟨S,f⟩ := turn z
    rw [← distances S f,near (folded S f hz).2,distances U d]
  · intro v
    rw [fderiv_field hx.1]
    refine ⟨normal U d total good, fun h => ?_⟩
    simp [formula total,h]

end Intrinsic

end
end Max.Hypotheses.PolyMax
