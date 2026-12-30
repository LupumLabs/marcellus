import Max.Hypotheses.PolyMax.WeightGeneric
import Max.Hypotheses.PolyMax.Balance

/-! # Generic weights on the affine span of arbitrary fixed sites

Use the weight chart intrinsically. Vanishing total inverse-cube weight
puts the encoded parameter in a null hyperplane, whose image under the
differentiable chart is null. With that weight sum nonzero the ambient
Jacobian has no kernel outside the direction of the affine span.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics WeightChart AffineSubspace MeasureTheory

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : ι → V} {q : ι → ℝ} {x : V}

namespace Intrinsic

theorem nonzero [FiniteDimensional ℝ V] (span : affineSpan ℝ (Set.range p) = ⊤) :
    ∀ᵐ q : ι → ℝ, ∀ x, Equilibrium p q x → ∑ i, weight p q x i ≠ 0 := by
  classical
  obtain ⟨L,hL⟩ := section_exists span
  obtain ⟨_,k,_⟩ := nonempty_of_affineSpan_eq_top ℝ V V span
  let A := (mass p).toLinearMap
  have proper : A.ker ≠ ⊤ := by
    intro h
    have eq : A (Pi.single k 1) = 0 :=
      LinearMap.mem_ker.mp (h ▸ Submodule.mem_top)
    change ∑ i, (Pi.single k (1 : ℝ) : ι → ℝ) i = 0 at eq
    simp [Pi.single_apply] at eq
  let f := decode p L
  let S := {u ∈ A.ker | DifferentiableAt ℝ f u}
  have null : volume S = 0 :=
    measure_mono_null (fun _ h => h.1) (Measure.addHaar_submodule volume _ proper)
  have diff : DifferentiableOn ℝ f S := fun _ h => h.2.differentiableWithinAt
  refine ae_iff.mpr (measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume diff null))
  intro q bad
  by_contra outside
  apply bad
  intro x hx hz
  apply outside
  refine ⟨encode p L q x, ⟨?_,diff_decode hL q hx.1⟩, decode_at_root hL hx⟩
  change mass p (encode p L q x) = 0
  rw [encode, map_add, (hL _).1, add_zero]
  exact hz

variable {D : Submodule ℝ V} {a : ι → D} {y : D}

/-- Membership of the spatial kernel in D follows by isolating the
scalar part of the derivative. -/
private theorem kernel_mem (inside : ∀ i, x - p i ∈ D)
    (nz : ∑ i, weight p q x i ≠ 0) {v : V} (h : jacobian p q x v = 0) : v ∈ D := by
  rw [jacobian_apply, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_eq_zero] at h
  apply (D.smul_mem_iff nz).mp
  unfold weight
  rw [h]
  exact D.sum_mem fun i _ => D.smul_mem _ (inside i)

/-- Transfer a regular intrinsic zero back to the ambient space. -/
theorem transfer [FiniteDimensional ℝ V] (hx : Equilibrium p q x)
    (displacement : ∀ i, (↑(y - a i) : V) = x - p i)
    (good : ∀ z, Equilibrium a q z →
      (∑ i, weight a q z i) ≠ 0 ∧ Nondegenerate a q z) :
    (∑ i, weight p q x i) ≠ 0 ∧ Nondegenerate p q x := by
  have same (i) : dist y (a i) = dist x (p i) := by
    rw [dist_eq_norm, Submodule.coe_norm, displacement, dist_eq_norm]
  have off : ∀ i, y ≠ a i := fun i =>
    dist_ne_zero.mp ((same i).trans_ne (dist_ne_zero.mpr (hx.1 i)))
  have zero : field a q y = 0 := by
    apply D.subtype_injective
    simpa only [field, weight, map_sum, map_smul, map_zero, Submodule.subtype_apply, same,
      displacement] using hx.2
  obtain ⟨nz,reg⟩ := good y ⟨off,zero⟩
  have total : (∑ i, weight p q x i) ≠ 0 := by
    simpa only [weight, same] using nz
  have comm (v : D) : D.subtype (jacobian a q y v) = jacobian p q x v := by
    have sub (j) : (y : V) - a j = x - p j := displacement j
    simp only [jacobian_apply, map_sum, map_sub, map_smul, Submodule.subtype_apply,
      Submodule.coe_inner, same, displacement, sub]
  have ker : ∀ v, jacobian p q x v = 0 → v = 0 := by
    intro v hv
    have inside (i) : x - p i ∈ D := (displacement i) ▸ (y - a i).property
    let w : D := ⟨v,kernel_mem inside total hv⟩
    have hw : w = 0 := by
      apply reg.2.1
      rw [map_zero, fderiv_field off]
      apply D.subtype_injective
      rw [comm, map_zero]
      exact hv
    exact congrArg D.subtype hw
  refine ⟨total,hx,?_⟩
  rw [fderiv_field hx.1]
  have inj := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
    (show ∀ v, (jacobian p q x).toLinearMap v = 0 → v = 0 from ker))
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

def centered (p : ι → V) (k : ι) (i : ι) : vectorSpan ℝ (Set.range p) :=
  ⟨p i - p k, vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self k)⟩

omit [Fintype ι] in
theorem centered_span (p : ι → V) (k : ι) :
    affineSpan ℝ (Set.range (centered p k)) = ⊤ := by
  let D := vectorSpan ℝ (Set.range p)
  rw [affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ D D
    ⟨_, Set.mem_range_self k⟩, vectorSpan_range_eq_span_range_vsub_right ℝ _ k]
  apply Submodule.map_injective_of_injective D.subtype_injective
  rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
  change _ = vectorSpan ℝ (Set.range p)
  rw [vectorSpan_range_eq_span_range_vsub_right ℝ p k]
  simp only [Function.comp_def, vsub_eq_sub, Submodule.subtype_apply, Submodule.coe_sub,
    centered, sub_self, sub_zero]

end Intrinsic

variable [FiniteDimensional ℝ V]

/-- For fixed sites, almost surely every equilibrium on their affine span
has nonzero inverse-cube weight sum and is regular in the ambient space. -/
theorem ae_regular_weights_on_span (p : ι → V) :
    ∀ᵐ q : ι → ℝ, ∀ x, Equilibrium p q x → x ∈ affineSpan ℝ (Set.range p) →
      (∑ i, weight p q x i) ≠ 0 ∧ Nondegenerate p q x := by
  cases isEmpty_or_nonempty ι with
  | inl hempty =>
    have h : affineSpan ℝ (Set.range p) ≤ ⊥ := affineSpan_le.mpr (by rw [Set.range_eq_empty]; simp)
    exact Filter.Eventually.of_forall fun _ _ _ mem => (notMem_bot ℝ V _ (h mem)).elim
  | inr h =>
    obtain ⟨k⟩ := h
    have span := Intrinsic.centered_span p k
    filter_upwards [Intrinsic.nonzero span, ae_regular_weights_of_span span] with q nz good
    intro x hx mem
    have hvec := vsub_mem_direction mem (mem_affineSpan ℝ (Set.mem_range_self k))
    rw [direction_affineSpan] at hvec
    let y : vectorSpan ℝ (Set.range p) := ⟨x - p k, hvec⟩
    refine Intrinsic.transfer hx (y := y) (a := Intrinsic.centered p k) ?_
      fun z hz => ⟨nz z hz,good z hz⟩
    intro i
    simp [y,Intrinsic.centered]

/-- In every dimension, at almost every choice of strengths, the only
possible singular equilibria have vanishing inverse-cube weight sum. -/
theorem ae_regular_weights_of_nonzero_sum (p : ι → V) :
    ∀ᵐ q : ι → ℝ, ∀ x, Equilibrium p q x → (∑ i, weight p q x i) ≠ 0 →
      Nondegenerate p q x := by
  filter_upwards [ae_regular_weights_on_span p] with q good x hx nz
  exact (good x hx (by
    by_contra off
    exact nz (Balance.exceptional_of_off_span hx off).2)).2

end
end Max.Hypotheses.PolyMax
