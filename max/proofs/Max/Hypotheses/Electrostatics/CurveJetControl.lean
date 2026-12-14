import Max.Hypotheses.Electrostatics.CurveJetRigidity

/-! # The span hypothesis in the spatial and projective jet tests

Put opposite unit charges at each of three collinear positions. The
entries at a given position coincide deliberately. The field vanishes
by cancellation, but the three positive weights have independent jets.
This tests the statements for indexed families, which allow repeated
sites. It does not give a distinct-site example.
-/

namespace Max.Hypotheses.Electrostatics.CurveJet.Control

open scoped Topology
set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Index := Fin 3 ⊕ Fin 3

def e : Point := EuclideanSpace.single 0 1
def axis (s : ℝ) : Point := s • e
def position : Fin 3 → ℝ := ![1, 2, 3]
def sites : Index → Point := Sum.elim (axis ∘ position) (axis ∘ position)
def charges : Index → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

private theorem e_unit : ‖e‖ = 1 := by simp [e]

private theorem e_ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [e_unit]; exact one_ne_zero)

private theorem d_axis : deriv axis = fun _ => e := by
  funext t
  simpa using! ((hasDerivAt_id' t).smul_const e).deriv

theorem negative_count : Fintype.card {i // charges i < 0} = 3 := by
  let f : Fin 3 → {i // charges i < 0} := fun i => ⟨.inr i, by norm_num [charges]⟩
  have bij : Function.Bijective f := by
    constructor
    · exact fun i j h => Sum.inr.inj (congrArg Subtype.val h)
    · rintro ⟨i | i, h⟩
      · norm_num [charges] at h
      · exact ⟨i, rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f bij), Fintype.card_fin]

theorem no_span : affineSpan ℝ (Set.range sites) ≠ ⊤ := by
  let S := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toLinearMap
  have h : affineSpan ℝ (Set.range sites) ≤ S.toAffineSubspace := by
    apply affineSpan_le.mpr
    rintro _ ⟨i, rfl⟩
    change sites i 1 = 0
    cases i <;> simp [sites, axis, e]
  intro eq
  rw [eq] at h
  have bad : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = 0 :=
    h (AffineSubspace.mem_top ℝ Point (EuclideanSpace.single 1 1))
  simp at bad

theorem no_sphere : ¬ ∃ c, Center sites c := by
  rintro ⟨c, hc⟩
  have h (i : Fin 3) := congrArg (fun r : ℝ => r ^ 2) (hc (.inl i) (.inl 0))
  have h1 := h 1
  have h2 := h 2
  norm_num [dist_eq_norm, sites, axis, position, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, e_unit] at h1 h2
  linarith

theorem arc : Arc sites charges axis 0 := by
  filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with s hs
  refine ⟨(exceptional_iff ..).mpr ⟨?_, ?_, ?_⟩, ((hasDerivAt_id' s).smul_const e).differentiableAt,
    by rw [d_axis]; exact differentiableAt_const _⟩
  · have lt (j : Fin 3) : s < position j := by
      fin_cases j <;> norm_num [position] <;> linarith
    rintro (j | j) <;> exact (smul_left_injective ℝ e_ne).ne (lt j).ne
  · simp [Fintype.sum_sum_type, sites, charges, weight, neg_div, Finset.sum_neg_distrib]
  · simp [Fintype.sum_sum_type, sites, charges, weight, neg_div, Finset.sum_neg_distrib]

theorem jacobian_zero (x : Point) : jacobian sites charges x = 0 := by
  ext v : 1
  rw [jacobian_apply, Fintype.sum_sum_type]
  simp [sites, charges, neg_div, Finset.sum_add_distrib]

theorem potential_zero (x : Point) : Kelvin.potential sites charges x = 0 := by
  simp [Kelvin.potential, Fintype.sum_sum_type, sites, charges, neg_div, Finset.sum_neg_distrib]

theorem fourth_zero (x v : Point) : fourth (mass sites charges x) (rate sites x v) = 0 := by
  simp [fourth, mass, Fintype.sum_sum_type, sites, charges, rate, neg_div,
    Finset.sum_neg_distrib]

/-- On the positive entries at distances 1, 2, 3 the ratios of the first
and second derivatives to the original weight are 3/d and 12/d². -/
theorem positive_jets (i : Fin 3) :
    deriv (fun s => weight sites charges (axis s) (.inl i)) 0 =
      3 / position i * weight sites charges (axis 0) (.inl i) ∧
    deriv (deriv (fun s => weight sites charges (axis s) (.inl i))) 0 =
      12 / position i ^ 2 * weight sites charges (axis 0) (.inl i) := by
  rw [(arc.weight_derivatives _).1, (arc.weight_derivatives _).2, d_axis, deriv_const]
  fin_cases i <;>
    norm_num [weight, charges, axis, rate, bend, jet, sites, position, dist_zero_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, e_unit, norm_smul]

theorem no_weight_jet : ¬ ∃ A B : ℝ, ∀ i, deriv (deriv (fun s => weight sites charges
    (axis s) i)) 0 = A * weight sites charges (axis 0) i +
      B * deriv (fun s => weight sites charges (axis s) i) 0 := by
  rintro ⟨A, B, eq⟩
  have h (i : Fin 3) : 12 / position i ^ 2 = A + B * (3 / position i) := by
    have hi := eq (.inl i)
    rw [(positive_jets i).1, (positive_jets i).2, ← mul_assoc B, ← add_mul] at hi
    apply mul_right_cancel₀ _ hi
    exact div_ne_zero one_ne_zero (pow_ne_zero 3 (dist_ne_zero.mpr
      ((Filter.Eventually.self_of_nhds arc).1.1.1 (.inl i))))
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num [position] at h0 h1 h2
  linarith

/-- With repeated sites allowed, removing full affine span alone invalidates
both the indefiniteness and the projective inflection conclusions. -/
theorem span_required :
    Module.finrank ℝ Point = 3 ∧
    (∀ i, charges i ≠ 0) ∧ Fintype.card {i // charges i < 0} = 3 ∧
    ¬Function.Injective sites ∧ affineSpan ℝ (Set.range sites) ≠ ⊤ ∧
    OffSphere sites (axis 0) ∧ Arc sites charges axis 0 ∧ deriv axis 0 ≠ 0 ∧
    Kelvin.potential sites charges (axis 0) = 0 ∧
    (∀ x, jacobian sites charges x = 0) ∧
    fourth (mass sites charges (axis 0)) (rate sites (axis 0) (deriv axis 0)) = 0 ∧
    ¬∃ A B : ℝ, ∀ i, deriv (deriv (fun s => weight sites charges (axis s) i)) 0 =
      A * weight sites charges (axis 0) i +
        B * deriv (fun s => weight sites charges (axis s) i) 0 := by
  refine ⟨by simp [Point], ?_, negative_count, ?_, no_span, ?_, arc,
    by rw [d_axis]; exact e_ne, potential_zero _, jacobian_zero, fourth_zero _ _, no_weight_jet⟩
  · rintro (i | i) <;> norm_num [charges]
  · exact fun hinj => Sum.inl_ne_inr (hinj (show sites (.inl 0) = sites (.inr 0) from rfl))
  · rintro ⟨c, hc⟩
    exact no_sphere ⟨c, fun i j => (hc i).trans (hc j).symm⟩

end
end Max.Hypotheses.Electrostatics.CurveJet.Control
