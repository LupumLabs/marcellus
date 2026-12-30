import Max.Hypotheses.Electrostatics.CoulombDerivative
import Max.Hypotheses.PolyMax.JetOrder
import Max.Hypotheses.PolyMax.Splitting.Leading
import Max.Hypotheses.PolyMax.Splitting.LeadingOrder

/-! # Principal fields at Coulomb equilibria

Away from the sites, each source has symmetric derivative and the radial
correction cancels the trace of the scalar part in dimension three.
The null-direction moment bound controls the degree of the principal field.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Filter Topology

set_option autoImplicit false

section Physical

variable {ι : Type*} [Fintype ι] {p : ι → Space} {x : Space}

theorem analyticAt_field (away : ∀ i, x ≠ p i) (q : ι → ℝ) :
    AnalyticAt ℝ (field p q) x := by
  apply ContDiffAt.analyticAt
  apply ContDiffAt.sum
  intro i _
  exact (contDiffAt_const.div ((contDiffAt_id.dist ℝ contDiffAt_const (away i)).pow 3)
    (pow_ne_zero 3 (dist_ne_zero.mpr (away i)))).smul (contDiffAt_id.sub contDiffAt_const)

theorem symmetric_fderiv_field (away : ∀ i, x ≠ p i) (q : ι → ℝ) (u v : Space) :
    inner ℝ (fderiv ℝ (field p q) x u) v = inner ℝ u (fderiv ℝ (field p q) x v) := by
  rw [fderiv_field away, jacobian_apply, jacobian_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm (x - p i) u]
  ring

theorem trace_fderiv_field (away : ∀ i, x ≠ p i) (q : ι → ℝ) :
    LinearMap.trace ℝ Space (fderiv ℝ (field p q) x).toLinearMap = 0 := by
  rw [fderiv_field away, jacobian, ContinuousLinearMap.toLinearMap_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  change LinearMap.trace ℝ Space (weight p q x i • LinearMap.id -
    (3 * q i / dist x (p i) ^ 5) • (innerSL ℝ (x - p i)).toLinearMap.smulRight (x - p i)) = 0
  rw [map_sub, map_smul, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight]
  simp only [weight, Space, finrank_euclideanSpace_fin, Nat.cast_ofNat, smul_eq_mul,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_self_eq_norm_sq, ← dist_eq_norm]
  field_simp [dist_ne_zero.mpr (away i)]
  ring

end Physical

/-- Every equilibrium, isolated or otherwise, has a principal field of
strictly smaller degree than the number of sites. -/
theorem exists_coulomb_principal {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
    (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0) (hx : Equilibrium p q x) :
    ∃ H k, k < n ∧ Principal (field p q) x H k := by
  obtain ⟨j, hj, jet, _⟩ := exists_coulomb_jet_ne_zero hp hq hx.1
  have hne : ∃ᶠ y in 𝓝 x, field p q y ≠ 0 := by
    by_contra! hz
    have eq : field p q =ᶠ[𝓝 x] 0 := hz
    apply jet
    rw [(eq.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
  have away : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
    eventually_all.mpr fun i => isOpen_ne.mem_nhds (hx.1 i)
  have an := analyticAt_field hx.1 q
  obtain ⟨H, k, h⟩ := exists_principal an hx.2 hne
    (away.mono fun _ hy => symmetric_fderiv_field hy q)
    (away.mono fun _ hy => trace_fderiv_field hy q)
  exact ⟨H, k, lt_of_le_of_lt (h.order_le_of_jet an hx.2 jet) hj, h⟩

end Max.Hypotheses.PolyMax
