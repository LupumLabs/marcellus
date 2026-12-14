import Max.Hypotheses.Electrostatics.MomentResponse
import Max.Hypotheses.Electrostatics.ParameterRegularity
import Max.Hypotheses.Electrostatics.PositiveLocalization

/-! # Regular equilibria in exact moment fibers -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial

set_option autoImplicit false
noncomputable section
open Filter Topology Module

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {n : ℕ} {x : V}

private def family (p : ι → V) (q : ι → ℝ) (n : ℕ) (h : variations p n) :=
  field p (q + h.val)

private theorem smooth (h : variations p n) (away : ∀ i, x ≠ p i) :
    ContDiffAt ℝ 1 (Function.uncurry (family p q n)) (h, x) := by
  let r := fun z : variations p n × V => (q + z.1.val, z.2)
  have hr : ContDiff ℝ 1 r :=
    (contDiff_const.add ((variations p n).subtypeL.contDiff.comp contDiff_fst)).prodMk contDiff_snd
  have hc := (contDiffAt_uncurry_field (q := q + h.val) away).comp (f := r) (h, x) hr.contDiffAt
  exact hc

private theorem total (h k : variations p n) (v : V) (away : ∀ i, x ≠ p i) :
    fderiv ℝ (Function.uncurry (family p q n)) (h, x) (k, v) =
      field p k.val x + jacobian p (q + h.val) x v := by
  let D := fderiv ℝ (Function.uncurry (family p q n)) (h, x)
  have hd := ((smooth (q := q) h away).differentiableAt one_ne_zero).hasFDerivAt
  have dx : D (0, v) = jacobian p (q + h.val) x v := by
    have hi := (hasFDerivAt_const (𝕜 := ℝ) h x).prodMk (hasFDerivAt_id x)
    have he := hd.comp x hi
    exact DFunLike.congr_fun (he.unique (hasStrictFDerivAt_field (q := q + h.val) away).hasFDerivAt) v
  have dh : D (k, 0) = field p k.val x := by
    have hi := (hasFDerivAt_id h).prodMk (hasFDerivAt_const (𝕜 := ℝ) x h)
    let T := (LinearMap.snd ℝ ℝ V).comp (response p x)
    let L := (T.domRestrict (variations p n)).toContinuousLinearMap
    have eq : (fun a : variations p n => family p q n a x) = fun a => T q + L a :=
      funext fun a => map_add T q a.val
    have hl : HasFDerivAt (fun a => family p q n a x) L h := by
      rw [eq]
      exact L.hasFDerivAt.const_add _
    have he := hd.comp h hi
    exact DFunLike.congr_fun (he.unique hl) k
  exact (congrArg D (show (k, v) = (k, 0) + (0, v) by simp)).trans
    ((map_add D _ _).trans (congrArg₂ (· + ·) dh dx))

variable [FiniteDimensional ℝ V]

/-- Simultaneous regularity at all noncentral equilibria, without changing
any prescribed moment. No sign condition is needed. -/
theorem Unisolvent.regular_off_center (grid : Unisolvent p (2 * n + 3))
    (unit : ∀ i, ‖p i‖ = 1) (dim : 1 < finrank ℝ V) (q : ι → ℝ) :
    ∃ᶠ h : variations p n in 𝓝 0, ∀ x, x ≠ 0 → Equilibrium p (q + h.val) x →
      Nondegenerate p (q + h.val) x := by
  let S := fun _ : variations p n => {x | x ≠ 0 ∧ ∀ i, x ≠ p i}
  have reg := ParameterRegularity.frequently_regular (S := S) (F := family p q n)
    (fun h _ hx _ => smooth h hx.2) (by
      intro h x hx _ y
      obtain ⟨k, hk, hy, _⟩ := grid.field_surjective unit dim hx.1 hx.2 y
      refine ⟨(⟨k, hk⟩, 0), ?_⟩
      rw [total h _ _ hx.2, map_zero, add_zero]
      exact hy) 0
  exact reg.mono fun _ hr x hx he => ⟨he, hr x ⟨hx, he.1⟩ he.2⟩

omit [FiniteDimensional ℝ V] in
/-- Spatial motion contributes the weight sum times v plus a field
variation. At a zero we can subtract a multiple of q to fix its mass. -/
theorem joint_response (he : Equilibrium p q x) (mass : ∑ i, q i = 1)
    (nz : ∑ i, weight p q x i ≠ 0) (y : V) :
    ∃ k ∈ variations p 0, ∃ v, field p k x + jacobian p q x v = y := by
  let v := (∑ i, weight p q x i)⁻¹ • y
  let r := fun i => 3 * q i / dist x (p i) ^ 5 * inner ℝ (x - p i) v * dist x (p i) ^ 3
  let k := r - (∑ i, r i) • q
  have hk : ∑ i, k i = 0 := by
    simp [k, Finset.sum_sub_distrib, ← Finset.mul_sum, mass]
  refine ⟨k, ?_, v, ?_⟩
  · intro f hf
    rw [space, pow_zero] at hf
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hf
    change ∑ i, k i * c = 0
    rw [← Finset.sum_mul, hk, zero_mul]
  let T := (LinearMap.snd ℝ ℝ V).comp (response p x)
  have hr : field p k x = field p r x := by
    change T (r - _ • q) = T r
    rw [map_sub, map_smul, show T q = 0 from he.2, smul_zero, sub_zero]
  rw [hr, jacobian_apply, field, ← Finset.sum_add_distrib]
  calc
    _ = ∑ i, weight p q x i • v := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [weight, r, mul_div_cancel_right₀ _ (pow_ne_zero 3 (dist_ne_zero.mpr (he.1 i))),
        add_sub_cancel]
    _ = y := by rw [← Finset.sum_smul, smul_inv_smul₀ nz]

/-- In the unit mass slice, the only possible obstruction to
transversality is a vanishing sum of inverse-cube weights. -/
theorem regular_unit_mass (p : ι → V) (mass : ∑ i, q i = 1) :
    ∃ᶠ r in 𝓝 q, ∑ i, r i = 1 ∧
      ∀ x, Equilibrium p r x → ∑ i, weight p r x i ≠ 0 → Nondegenerate p r x := by
  let S := fun h : variations p 0 =>
    {x | (∀ i, x ≠ p i) ∧ ∑ i, weight p (q + h.val) x i ≠ 0}
  have sum (h : variations p 0) : ∑ i, (q + h.val) i = 1 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, mass, mass_zero h.property, add_zero]
  have reg := ParameterRegularity.frequently_regular (S := S) (F := family p q 0)
    (fun h _ hx _ => smooth h hx.1) (by
      intro h x hx hz y
      obtain ⟨k, hk, v, hy⟩ := joint_response ⟨hx.1, hz⟩ (sum h) hx.2 y
      exact ⟨(⟨k, hk⟩, v), (total h ⟨k, hk⟩ v hx.1).trans hy⟩) 0
  have near : Tendsto (fun h : variations p 0 => q + h.val) (𝓝 0) (𝓝 q) := by
    have hc : Continuous (fun h : variations p 0 => q + h.val) :=
      continuous_const.add continuous_subtype_val
    simpa using hc.tendsto 0
  exact near.frequently (reg.mono fun h hr => ⟨sum h, fun x he nz =>
    ⟨he, hr x ⟨he.1, nz⟩ he.2⟩⟩)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial
