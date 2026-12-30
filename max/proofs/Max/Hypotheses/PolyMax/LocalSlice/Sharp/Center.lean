import Max.Hypotheses.PolyMax.LocalSlice.Sharp.Transfer
import Max.Hypotheses.PolyMax.Splitting.Coulomb
import Max.Hypotheses.PolyMax.Splitting.SingularAxis

/-! # Exact order and isolation at the limiting configuration -/

namespace Max.Hypotheses.PolyMax.LocalSlice.Sharp

open Realization Electrostatics HarmonicJet Filter Topology Polynomial
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {k n : ℕ} {β : ℝ}

private theorem limit_unique {f : Space → Space} {y a b : Space} {j : ℕ}
    (ha : Tendsto (fun t : ℝ => (t ^ j)⁻¹ • f (t • y)) (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto (fun t : ℝ => (t ^ k)⁻¹ • f (t • y)) (𝓝[>] 0) (𝓝 b))
    (nz : a ≠ 0) : k ≤ j := by
  by_contra! lt
  have hz : Tendsto (fun t : ℝ => t^(k-j)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (Nat.sub_ne_zero_of_lt lt)] using
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).pow (k-j)
  have hs := hz.smul hb
  rw [zero_smul] at hs
  apply nz
  apply tendsto_nhds_unique_of_eventuallyEq ha hs
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [smul_smul, pow_sub₀ _ ht.ne' lt.le]
  field_simp

theorem isolated {f H : Space → Space} (h : Principal f 0 H k)
    (nz : ∀ y, y ≠ 0 → H y ≠ 0) : ∀ᶠ x in 𝓝 0, f x = 0 → x = 0 := by
  have cont : Continuous H := continuous_iff_continuousAt.mpr fun y => (h.analytic y).continuousAt
  obtain ⟨u,hu,least⟩ := (isCompact_sphere (0 : Space) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) cont.norm.continuousOn
  have nu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have pos := norm_pos_iff.mpr (nz u (norm_ne_zero_iff.mp (by simp [nu])))
  filter_upwards [h.error.bound (half_pos pos)] with y rem eq
  by_contra ny
  have yn := norm_pos_iff.mpr ny
  let v := ‖y‖⁻¹ • y
  have vn : ‖v‖ = 1 := by simp [v, norm_smul, yn.ne']
  have low : ‖H u‖ ≤ ‖H v‖ := least (mem_sphere_zero_iff_norm.mpr vn)
  have scale : ‖y‖^k • H v = H y := by
    rw [← h.hom, smul_inv_smul₀ yn.ne' y]
  rw [zero_add, eq, zero_sub, norm_neg, ← scale, norm_smul,
    Real.norm_of_nonneg (pow_nonneg yn.le k), mul_comm] at rem
  linarith [le_of_mul_le_mul_right rem (pow_pos yn k)]

namespace Rule

variable (R : Rule k n β)

theorem equilibrium (hk : 0 < k) : Equilibrium R.p (R.w k) 0 := by
  refine ⟨R.off, ?_⟩
  apply ext_inner_left ℝ
  intro u
  have h := R.low k le_rfl u 1 (by omega)
  simpa [field, weight, inner_sum, real_inner_smul_right, R.unit, ← Finset.sum_neg_distrib]
    using congrArg Neg.neg h

def leading (β : ℝ) (k : ℕ) (y : Space) := -pack (model β (X^k) (pack.symm y))

theorem ray (y : Space) :
    Tendsto (fun t : ℝ => (t^k)⁻¹ • field R.p (R.w k) (t • y)) (𝓝[>] 0)
      (𝓝 (leading β k y)) := by
  let x := pack.symm y
  have joint : Tendsto (fun t => (t,x)) (𝓝[>] (0 : ℝ)) (𝓝 (0,x)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have lim := (pack.continuous.continuousAt.tendsto.comp
    ((R.grad_smooth (X^k) x).continuousAt.tendsto.comp joint)).neg
  change Tendsto (fun s => -pack (R.grad (X^k) s x)) _ (𝓝 (-pack (R.grad (X^k) 0 x))) at lim
  rw [R.grad_zero (by simp : (X^k : ℝ[X]).natDegree = k)] at lim
  apply lim.congr'
  filter_upwards [joint.eventually (R.compare (X^k) x), self_mem_nhdsWithin] with s hc hs
  have ne := (show 0 < s from hs).ne'
  have eq := hc ne
  rw [R.charge_monomial, point, show pack x = y from pack.apply_symm_apply y] at eq
  rw [eq, neg_smul, smul_neg, inv_smul_smul₀ (pow_ne_zero _ ne)]

theorem principal (hk : 0 < k) (hn : 0 < n)
    (nz : ∀ x, model β (X^k) x = 0 → x = 0) :
    Principal (field R.p (R.w k)) 0 (leading β k) k ∧
      (∀ y, y ≠ 0 → leading β k y ≠ 0) ∧ (0 : Space) ∈ isolatedLocus R.p (R.w k) := by
  have ne (y : Space) (hy : y ≠ 0) : leading β k y ≠ 0 := by
    intro he
    exact hy (pack.symm.map_eq_zero_iff.mp (nz _ (pack.map_eq_zero_iff.mp (neg_eq_zero.mp he))))
  have eq := R.equilibrium hk
  obtain ⟨H,j,_,h⟩ := exists_coulomb_principal R.inj ⟨⟨0, hn⟩, R.nonzero _⟩ eq
  have rayH (y : Space) : Tendsto (fun t : ℝ => (t^j)⁻¹ • field R.p (R.w k) (t • y))
      (𝓝[>] 0) (𝓝 (H y)) := by simpa only [zero_add] using h.rescale y
  obtain ⟨u,hu⟩ := h.nontrivial
  obtain ⟨v,hv⟩ := exists_ne (0 : Space)
  have e : j = k := le_antisymm (limit_unique (R.ray v) (rayH v) (ne v hv))
    (limit_unique (rayH u) (R.ray u) hu)
  subst j
  have same : H = leading β k := funext fun y => tendsto_nhds_unique (rayH y) (R.ray y)
  subst H
  exact ⟨h, ne, eq, (isolated h ne).mono fun _ hg hh => hg hh.2⟩

end Rule
end
end Max.Hypotheses.PolyMax.LocalSlice.Sharp
