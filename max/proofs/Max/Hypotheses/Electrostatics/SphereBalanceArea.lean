import Max.Hypotheses.Electrostatics.SphereBalance
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Max.Hypotheses.Electrostatics.Coulomb

/-! # Balancing the square grid for normalized spherical area -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial

set_option autoImplicit false
noncomputable section

open MeasureTheory Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ}

theorem continuous_of_mem {f : V → ℝ} (hf : f ∈ space V n) : Continuous f := by
  refine Submodule.pow_induction_on_left' (affine V)
    (C := fun _ g _ => Continuous g) ?_ ?_ ?_ hf
  · intro r
    exact continuous_const
  · exact fun _ _ _ _ _ ha hb => ha.add hb
  · intro g hg _ _ _ hy
    obtain ⟨d, l, h⟩ := mem_affine.mp hg
    rw [show g = fun x => d + l x from funext h]
    exact (continuous_const.add l.continuous_of_finiteDimensional).mul hy

private def onSphere (f : restrictions V n) (x : Metric.sphere (0 : V) 1) : ℝ :=
  f.val ⟨x.val, by simp⟩

private theorem continuous_onSphere (f : restrictions V n) : Continuous (onSphere f) := by
  obtain ⟨_, g, hg, rfl⟩ := f
  exact (continuous_of_mem hg).comp continuous_subtype_val

variable [MeasurableSpace V] [BorelSpace V]

private theorem integrable_onSphere (f : restrictions V n) :
    Integrable (onSphere f) (volume : Measure V).toSphere :=
  (continuous_onSphere f).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The normalized area functional on polynomial restrictions. -/
def areaMoment (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (n : ℕ) :
    Dual ℝ (restrictions V n) where
  toFun f := ⨍ x, onSphere f x ∂(volume : Measure V).toSphere
  map_add' f g := by
    simp only [average_eq]
    change _ • (∫ x, onSphere f x + onSphere g x ∂(volume : Measure V).toSphere) = _
    rw [integral_add (integrable_onSphere f) (integrable_onSphere g), smul_add]
  map_smul' r f := by
    simp only [average_eq, RingHom.id_apply]
    change _ • (∫ x, r • onSphere f x ∂(volume : Measure V).toSphere) = _
    rw [integral_smul, smul_comm]

theorem areaMoment_apply {f : V → ℝ} (hf : f ∈ space V n) :
    areaMoment V n (restrict hf) = ⨍ x, f x.val ∂(volume : Measure V).toSphere := rfl

/-- For any `k,n` one may prescribe every node of the sharp degree-`k`
grid and integrate all degree-`n` polynomials exactly with positive weights. -/
theorem exists_area_quadrature (e : OrthonormalBasis (Fin 3) ℝ V) (k n : ℕ) :
    ∃ m ≤ (k + 1) ^ 2 + (n + 1) ^ 2, ∃ p : Fin m → V, Function.Injective p ∧
      (∀ i, ‖p i‖ = 1) ∧ Set.range (Grid.node e (n := k)) ⊆ Set.range p ∧
      Unisolvent p k ∧ ∃ w : Fin m → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      ∀ f ∈ space V n, ∑ i, w i * f (p i) = ⨍ x, f x.val ∂(volume : Measure V).toSphere := by
  haveI : Nontrivial V := ⟨e 0, 0, by
    intro h
    have hz := e.orthonormal.1 0
    rw [h, norm_zero] at hz
    exact zero_ne_one hz⟩
  haveI : NeZero (volume : Measure V).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  apply exists_positive_quadrature e k (areaMoment V n)
  · rw [areaMoment_apply]
    exact average_const _ _
  · intro f hnonneg hn
    have hex : ∃ x, f.val x ≠ 0 := by
      by_contra! h
      exact hn (Subtype.ext (funext h))
    obtain ⟨x, hx⟩ := hex
    let y : Metric.sphere (0 : V) 1 := ⟨x.val, by simpa [Metric.mem_sphere] using x.property⟩
    have hi := integral_pos_of_integrable_nonneg_nonzero (continuous_onSphere f)
      (integrable_onSphere f) (fun _ => hnonneg _) (show onSphere f y ≠ 0 from hx)
    change 0 < ⨍ x, onSphere f x ∂(volume : Measure V).toSphere
    rw [average_eq, smul_eq_mul]
    exact mul_pos (inv_pos.mpr measureReal_univ_pos) hi

open scoped Pointwise in
theorem area_invariant (T : V ≃ₗᵢ[ℝ] V) (f : V → ℝ) (hf : Continuous f) :
    (⨍ x, f x.val ∂(volume : Measure V).toSphere) =
      ⨍ x, f (T x.val) ∂(volume : Measure V).toSphere := by
  let A := fun x : Metric.sphere (0 : V) 1 =>
    (⟨T x.val, by simp⟩ : Metric.sphere (0 : V) 1)
  have hA : Measurable A := (T.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  have hm : (volume : Measure V).toSphere.map A = (volume : Measure V).toSphere := by
    ext s hs
    rw [Measure.map_apply hA hs, Measure.toSphere_apply' _ (hA hs), Measure.toSphere_apply' _ hs]
    have he : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (A ⁻¹' s)) =
        T ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      ext x
      rw [Set.mem_preimage, Set.mem_smul, Set.mem_smul]
      constructor
      · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨r, hr, T y.val, ⟨A y, hy, rfl⟩, (map_smul T r y.val).symm⟩
      · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, he⟩
        let z := (⟨T.symm y.val, by simp⟩ : Metric.sphere (0 : V) 1)
        have hz : A z = y := Subtype.ext (T.apply_symm_apply y.val)
        refine ⟨r, hr, z.val, ⟨z, show A z ∈ s from hz.symm ▸ hy, rfl⟩, T.injective ?_⟩
        rw [map_smul, show T z.val = y.val from T.apply_symm_apply _, he]
    rw [he, T.measurePreserving.measure_preimage_emb T.toHomeomorph.measurableEmbedding]
  have hc : Continuous (fun x : Metric.sphere (0 : V) 1 => f x.val) :=
    hf.comp continuous_subtype_val
  have h := integral_map (μ := (volume : Measure V).toSphere)
    hA.aemeasurable hc.aestronglyMeasurable
  rw [hm] at h
  rw [average_eq, average_eq, h]

private theorem area_average_linear (l : V →ₗ[ℝ] ℝ) :
    (⨍ x, l x.val ∂(volume : Measure V).toSphere) = 0 := by
  have h := area_invariant (LinearIsometryEquiv.neg ℝ) l l.continuous_of_finiteDimensional
  have neg (v : V) : LinearIsometryEquiv.neg ℝ v = -v := rfl
  simp only [neg, map_neg, average_eq, integral_neg, smul_neg] at h
  rw [average_eq]
  exact self_eq_neg.mp h

/-- First-degree exactness of a unit-source rule forces a zero field at the center. -/
theorem field_zero_of_area_quadrature {ι : Type*} [Fintype ι] {p : ι → V} {w : ι → ℝ}
    (unit : ∀ i, ‖p i‖ = 1) (hn : 1 ≤ n)
    (rule : ∀ f ∈ space V n, ∑ i, w i * f (p i) = ⨍ x, f x.val ∂(volume : Measure V).toSphere) :
    field p w 0 = 0 := by
  rw [field_eq, smul_zero, zero_sub, neg_eq_zero]
  apply ext_inner_left ℝ
  intro v
  have h := rule (innerₗ V v) (mono hn (by rw [space_one]; exact ⟨0, innerₗ V v, by simp⟩))
  rw [area_average_linear] at h
  rw [inner_sum, inner_zero_right, ← h]
  exact Finset.sum_congr rfl fun i _ => by
    rw [real_inner_smul_right]
    simp [weight, dist_zero_left, unit]

/-- Exactness for products through degree `D` and unisolvency for the
cleared field obstruction can be imposed on the same positive support. -/
theorem exists_balanced_grid (e : OrthonormalBasis (Fin 3) ℝ V) {D : ℕ} (hD : 1 ≤ D) :
    ∃ m ≤ (2 * D + 4) ^ 2 + (2 * D + 1) ^ 2, ∃ p : Fin m → V, Function.Injective p ∧
      (∀ i, ‖p i‖ = 1) ∧ Unisolvent p (2 * D + 3) ∧
      ∃ w : Fin m → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ field p w 0 = 0 ∧
      ∀ f ∈ space V (2 * D), ∑ i, w i * f (p i) = ⨍ x, f x.val ∂(volume : Measure V).toSphere := by
  obtain ⟨m, hm, p, hp, hu, _, hg, w, hw, hs, he⟩ :=
    exists_area_quadrature e (2 * D + 3) (2 * D)
  exact ⟨m, hm, p, hp, hu, hg, w, hw, hs, field_zero_of_area_quadrature hu (by omega) he, he⟩

end
end Max.Hypotheses.Electrostatics.SpherePolynomial
