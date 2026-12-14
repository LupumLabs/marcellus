import Max.Remeshing.RemeshingMassChebyshevTail
import Max.Remeshing.RemeshingClosedInstrument

/-! Localized common approximants for a fixed physical instrument. -/

namespace Max.RemeshingObservableLocalization

open Matrix Polynomial RemeshingMassProjectionTail RemeshingMassChebyshevTail
open RemeshingProjectionCycle RemeshingClosedInstrument
open scoped InnerProductSpace

set_option autoImplicit false

variable {E H : Type*} [Fintype E] [DecidableEq E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The synthesis map uses the complete starting space and its original Gram matrix. -/
structure PhysicalBasis (base : Projection H) (M : Matrix E E ℝ) where
  field : (E → ℝ) →ₗ[ℝ] H
  fixed : ∀ x, base (field x) = field x
  spans : ∀ v, ∃ x, field x = base v
  gram : ∀ x y, ⟪field x, field y⟫_ℝ = x ⬝ᵥ M.mulVec y

namespace PhysicalBasis

variable {base : Projection H} {M : Matrix E E ℝ} (basis : PhysicalBasis base M)

include basis in
theorem mass_symmetric : M.IsSymm := by
  ext i j
  have equal := real_inner_comm (basis.field (Pi.single j 1)) (basis.field (Pi.single i 1))
  rw [basis.gram, basis.gram] at equal
  simpa only [transpose_apply, mulVec_single_one, single_one_dotProduct, col_apply] using equal.symm

omit [DecidableEq E] in
theorem norm_field_sq (x : E → ℝ) : ‖basis.field x‖ ^ 2 = x ⬝ᵥ M.mulVec x :=
  (real_inner_self_eq_norm_sq (basis.field x)).symm.trans (basis.gram x x)

noncomputable def load (v : H) (i : E) : ℝ := ⟪basis.field (Pi.single i 1), v⟫_ℝ

theorem mulVec_eq_load {v : H} {x : E → ℝ} (coordinates : basis.field x = base v) :
    M.mulVec x = basis.load v := by
  funext i
  have equal := basis.gram (Pi.single i 1) x
  rw [coordinates, ← base.symmetric _ v, basis.fixed, single_one_dotProduct] at equal
  exact equal.symm

private theorem fixed_of_zero_on {common : Projection H} {released : Set E} (x : E → ℝ)
    (retained : ∀ i ∉ released, common (basis.field (Pi.single i 1)) = basis.field (Pi.single i 1))
    (zeros : ∀ i ∈ released, x i = 0) : common (basis.field x) = basis.field x := by
  have expanded : basis.field x = ∑ i, basis.field (Pi.single i (x i)) := by
    rw [← map_sum, LinearMap.sum_single_apply]
  rw [expanded]
  change common.toLinearMap (∑ i, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases active : i ∈ released
  · simp [zeros i active]
  · have scale : Pi.single i (x i) = x i • Pi.single i (1 : ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [scale, map_smul, map_smul]
    exact congrArg (fun v : H => x i • v) (retained i active)

end PhysicalBasis

private theorem aeval_symmetric {M : Matrix E E ℝ} (mass : M.IsSymm) (p : ℝ[X]) :
    (aeval M p).IsSymm := by
  unfold Matrix.IsSymm
  rw [aeval_eq_sum_range, Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.transpose_smul, (mass.pow k).eq]

private theorem polynomial_zero_on_released {M : Matrix E E ℝ} (mass : M.IsSymm)
    {adj : E → E → Prop} {released : Set E}
    (couplings : ∀ i j, i ≠ j → ¬ adj j i → M i j = 0)
    {n : ℕ} {f : E → ℝ} (zeroNear : ∀ i ∈ reach adj released n, f i = 0)
    (p : ℝ[X]) (degree : p.natDegree ≤ n) :
    ∀ i ∈ released, (aeval M p).mulVec f i = 0 := by
  intro i active
  have unitLoad (j : E) (outside : j ∉ released) : (Pi.single i 1 : E → ℝ) j = 0 := by
    have ne : j ≠ i := fun same => outside (same.symm ▸ active)
    simp [ne]
  have supported := polynomial_supported couplings unitLoad p degree
  have swap := Matrix.dotProduct_transpose_mulVec (aeval M p) f (Pi.single i 1)
  rw [(aeval_symmetric mass p).eq, single_one_dotProduct] at swap
  rw [← swap, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases inside : j ∈ reach adj released n
  · simp [zeroNear j inside]
  · simp [supported j inside]

/-- A verified common span retains only edges whose whole basis field is common. -/
structure Localization {base : Projection H} {M : Matrix E E ℝ}
    (basis : PhysicalBasis base M) (common : Projection H)
    (adj : E → E → Prop) (released : Set E) (a b : ℝ) : Prop where
  lower_pos : 0 < a
  interval : a < b
  lower : ∀ x, a * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ M.mulVec x
  upper : ∀ x, x ⬝ᵥ M.mulVec x ≤ b * ∑ i, (x i) ^ 2
  couplings : ∀ i j, i ≠ j → ¬ adj j i → M i j = 0
  retained : ∀ i ∉ released, common (basis.field (Pi.single i 1)) = basis.field (Pi.single i 1)

/-- Remove the component of the starting representative in a verified common space. -/
def residual (base common : Projection H) : H →ₗ[ℝ] H :=
  base.toLinearMap - common.toLinearMap.comp base.toLinearMap

@[simp] theorem residual_apply (base common : Projection H) (v : H) :
    residual base common v = base v - common (base v) := rfl

theorem residual_le (base common : Projection H) (v : H) : ‖residual base common v‖ ≤ ‖v‖ := by
  rw [residual_apply]
  have noCorrection := common.residual_le_of_fixed (base v) 0 (common.toLinearMap.map_zero)
  rw [sub_zero] at noCorrection
  have contract := base.sq_contraction v
  exact noCorrection.trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp contract)

theorem residual_eq_sub (base common : Projection H) (v : H)
    (contained : ∀ x, base (common x) = common x) :
    residual base common v = base v - common v := by
  rw [residual_apply]
  congr 1
  apply ext_inner_right ℝ
  intro x
  rw [common.symmetric, base.symmetric, contained, ← common.symmetric]

namespace Localization

variable {base common : Projection H} {M : Matrix E E ℝ}
  {basis : PhysicalBasis base M} {adj : E → E → Prop} {released : Set E} {a b : ℝ}
  (registration : Localization basis common adj released a b)

include registration in
/-- A load vanishing through layer n admits a comparison in the registered common space. -/
theorem far_le (n : ℕ) {v : H}
    (zeroNear : ∀ i ∈ reach adj released n, basis.load v i = 0) :
    ‖residual base common v‖ ≤ chebyshevResidual a b n * ‖v‖ := by
  obtain ⟨x, physical⟩ := basis.spans v
  obtain ⟨p, degree, energy⟩ := exists_mass_energy_approximation registration.lower_pos
    registration.interval basis.mass_symmetric registration.lower registration.upper x n
  let comparison := (aeval M p).mulVec (M.mulVec x)
  have loadZeros : ∀ i ∈ reach adj released n, M.mulVec x i = 0 := by
    rw [basis.mulVec_eq_load physical]
    exact zeroNear
  have zeros := polynomial_zero_on_released basis.mass_symmetric registration.couplings
    loadZeros p degree
  have fixed := basis.fixed_of_zero_on comparison registration.retained zeros
  have energyBound : ‖base v - basis.field comparison‖ ^ 2 ≤
      (chebyshevResidual a b n * ‖base v‖) ^ 2 := by
    simpa only [← basis.norm_field_sq, map_sub, physical, mul_pow, comparison] using energy
  have eps := chebyshevResidual_nonneg registration.lower_pos registration.interval n
  rw [residual_apply]
  calc
    _ ≤ ‖base v - basis.field comparison‖ := common.residual_le_of_fixed _ _ fixed
    _ ≤ _ := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg eps (norm_nonneg _))).mp energyBound
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (base.sq_contraction v)) eps

include registration in
/-- Shell k has zero load on reach k, and the remainder on reach N. -/
theorem shells_le {N : ℕ} (g offset near far : H) (shell : Fin N → H)
    (split : g = offset + near + (∑ k, shell k) + far)
    (offsetBase : base offset = offset) (offsetCommon : common offset = offset)
    (shellZeros : ∀ k i, i ∈ reach adj released k.val → basis.load (shell k) i = 0)
    (farZeros : ∀ i ∈ reach adj released N, basis.load far i = 0) :
    ‖residual base common g‖ ≤ ‖near‖ +
      (∑ k, chebyshevResidual a b k.val * ‖shell k‖) + chebyshevResidual a b N * ‖far‖ := by
  let Q := residual base common
  have offsetZero : Q offset = 0 := by simp [Q, offsetBase, offsetCommon]
  have shells : ‖∑ k, Q (shell k)‖ ≤ ∑ k, chebyshevResidual a b k.val * ‖shell k‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => registration.far_le _ (shellZeros k))
  change ‖Q g‖ ≤ _
  rw [split, map_add, map_add, map_add, map_sum, offsetZero, zero_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (residual_le base common near) shells))
    (registration.far_le _ farZeros))

end Localization

/-- A bound for the common-space residual charges every closed word on the full ball. -/
theorem closed_word_le (base common : Projection H) (w : List (Projection H)) (g v : H)
    (start : base v = v) (finish : base (wordMap w v) = wordMap w v)
    (fixed : ∀ p ∈ w, ∀ x, p (common x) = common x) {R bound : ℝ}
    (radius : ‖v‖ ≤ R) (certificate : ‖residual base common g‖ ≤ bound) :
    |⟪g, wordMap w v - v⟫_ℝ| ≤ 2 * R * bound :=
  (closed_read_le_bounded base w g (common (base g)) v start finish
    (fun p hp => fixed p hp _) radius).trans
    (mul_le_mul_of_nonneg_left certificate (mul_nonneg (by norm_num) ((norm_nonneg _).trans radius)))

end Max.RemeshingObservableLocalization
