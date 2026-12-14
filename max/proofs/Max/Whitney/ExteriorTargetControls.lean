import Max.BackwardEuler.BoundaryReturnRegressions
import Max.Whitney.ExteriorTargetRecord

/-! Exact controls for common original-residual target factors. -/

namespace Max.ExteriorTargetControls

set_option autoImplicit false

open LinearMap (BilinForm)
open PassiveFeedback (Contractive IsMetric Preserves feedbackDefect productForm productForm_apply)
open LocalResidualTarget (HasTail)
open BoundaryReturnRegressions (Plane first planeForm planeForm_apply unitForm unitForm_apply)

private theorem unit_metric : IsMetric unitForm :=
  ⟨⟨mul_comm⟩, fun _ hx => mul_self_pos.mpr hx⟩

private theorem energy_nonneg {M : Type*} [AddCommGroup M] [Module ℚ M]
    {B : BilinForm ℚ M} (metric : IsMetric B) (x : M) : 0 ≤ B x x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (metric.pos x hx).le

private theorem product_metric {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℚ M] [Module ℚ N] {B : BilinForm ℚ M} {C : BilinForm ℚ N}
    (hB : IsMetric B) (hC : IsMetric C) : IsMetric (productForm B C) where
  symm := ⟨fun x y => by simp only [productForm_apply, hB.symm.eq x.1 y.1, hC.symm.eq x.2 y.2]⟩
  pos := by
    rintro ⟨x, y⟩ nonzero
    change 0 < B x x + C y y
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => nonzero (Prod.ext hx hy)
      simpa [hx] using hC.pos y hy
    · exact add_pos_of_pos_of_nonneg (hB.pos x hx) (energy_nonneg hC y)

private theorem plane_metric : IsMetric planeForm := product_metric unit_metric unit_metric

private def second : Plane →ₗ[ℚ] ℚ := LinearMap.snd ℚ ℚ ℚ
private def planeRow (a b : ℚ) : Plane →ₗ[ℚ] ℚ := a • first + b • second

@[simp] private theorem planeRow_apply (a b : ℚ) (x : Plane) :
    planeRow a b x = a * x.1 + b * x.2 := rfl

private theorem plane_row_squared_gain (a b g : ℚ) (nonzero : a ≠ 0) :
    (∀ x, unitForm (planeRow a b x) (planeRow a b x) ≤ g * planeForm x x) ↔ a ^ 2 + b ^ 2 ≤ g := by
  constructor
  · intro h
    have witness := h (a, b)
    simp only [planeRow_apply, unitForm_apply, planeForm_apply] at witness
    have positive : 0 < a * a + b * b := add_pos_of_pos_of_nonneg (mul_self_pos.mpr nonzero) (mul_self_nonneg _)
    simpa only [pow_two] using le_of_mul_le_mul_right witness positive
  · intro gain x
    refine le_trans ?_ (mul_le_mul_of_nonneg_right gain (energy_nonneg plane_metric x))
    simp only [planeRow_apply, unitForm_apply, planeForm_apply]
    nlinarith only [sq_nonneg (a * x.2 - b * x.1)]

def jointSlack {M : Type*} [AddCommGroup M] [Module ℚ M] (B : BilinForm ℚ M)
    (A : M →ₗ[ℚ] M) (T : M →ₗ[ℚ] ℚ) : BilinForm ℚ M :=
  B - B.compl₁₂ A A - unitForm.compl₁₂ T T

@[simp] theorem jointSlack_apply {M : Type*} [AddCommGroup M] [Module ℚ M] (B : BilinForm ℚ M)
    (A : M →ₗ[ℚ] M) (T : M →ₗ[ℚ] ℚ) (x y : M) :
    jointSlack B A T x y = B x y - B (A x) (A y) - T x * T y := rfl

private theorem jointSlack_psd {M : Type*} [AddCommGroup M] [Module ℚ M]
    {B : BilinForm ℚ M} (hB : IsMetric B) {A : M →ₗ[ℚ] M} {T : M →ₗ[ℚ] ℚ}
    (nonneg : ∀ x, 0 ≤ jointSlack B A T x x) : (jointSlack B A T).IsPosSemidef :=
  ⟨⟨fun x y => by simp only [jointSlack_apply, hB.symm.eq x y, hB.symm.eq (A x) (A y), mul_comm (T x)]⟩,
    ⟨nonneg⟩⟩

/-- The exterior input is unused and the interior return is the identity. -/
def scattering {M : Type*} [AddCommGroup M] [Module ℚ M]
    (A : M →ₗ[ℚ] M) (T : M →ₗ[ℚ] ℚ) : ℚ × M →ₗ[ℚ] ℚ × M :=
  (T.prod A).comp (LinearMap.snd ℚ ℚ M)

private theorem passive_feedback {M : Type*} [AddCommGroup M] [Module ℚ M]
    {B : BilinForm ℚ M} {A : M →ₗ[ℚ] M} {T : M →ₗ[ℚ] ℚ}
    (psd : (jointSlack B A T).IsPosSemidef) :
    Contractive unitForm B (scattering A T) ∧
      Preserves B (LinearMap.id : M →ₗ[ℚ] M) ∧
      feedbackDefect (scattering A T) LinearMap.id = LinearMap.id - A := by
  refine ⟨?_, fun _ _ => rfl, rfl⟩
  rintro ⟨a, x⟩
  change T x * T x + B (A x) (A x) ≤ a * a + B x x
  have h := psd.isNonneg.nonneg x
  rw [jointSlack_apply] at h
  linarith only [h, mul_self_nonneg a]

private theorem exact_tail {M : Type*} [AddCommGroup M] [Module ℚ M]
    {B : BilinForm ℚ M} (metric : IsMetric B)
    {D P : M →ₗ[ℚ] M} {T W : M →ₗ[ℚ] ℚ}
    (support : W.comp P = W) (factor : W.comp D = T) : HasTail B unitForm D T P W 0 := by
  refine ⟨metric, unit_metric, support, le_rfl, fun x => ?_⟩
  have exact := LinearMap.congr_fun factor x
  change W (D x) = T x at exact
  simp [exact]

namespace ChangingInvisible

abbrev Space := ℚ × Plane

def spaceForm : BilinForm ℚ Space := productForm unitForm planeForm

@[simp] theorem spaceForm_apply (x y : Space) :
    spaceForm x y = x.1 * y.1 + (x.2.1 * y.2.1 + x.2.2 * y.2.2) := rfl

private theorem space_metric : IsMetric spaceForm := product_metric unit_metric plane_metric

private def first : Space →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ Plane
private def second : Space →ₗ[ℚ] ℚ := BoundaryReturnRegressions.first.comp (LinearMap.snd ℚ ℚ Plane)
private def third : Space →ₗ[ℚ] ℚ := (LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ Plane)

def target : Space →ₗ[ℚ] ℚ := (1 / 2 : ℚ) • first

@[simp] theorem target_apply (x : Space) : target x = (1 / 2 : ℚ) * x.1 := rfl

private def swapLast : Space →ₗ[ℚ] Space := first.prod (third.prod second)

private theorem swapLast_energy (x : Space) :
    spaceForm (swapLast x) (swapLast x) = spaceForm x x := by
  change x.1 * x.1 + (x.2.2 * x.2.2 + x.2.1 * x.2.1) = _
  rw [spaceForm_apply, add_comm (x.2.2 * x.2.2)]

def return₂ (δ : ℚ) : Space →ₗ[ℚ] Space :=
  ((1 / 2 : ℚ) • second).prod (((1 / 2 : ℚ) • first).prod ((1 - δ) • third))

def return₃ (δ : ℚ) : Space →ₗ[ℚ] Space := swapLast.comp ((return₂ δ).comp swapLast)

def defect₂ (δ : ℚ) : Space →ₗ[ℚ] Space := LinearMap.id - return₂ δ
def defect₃ (δ : ℚ) : Space →ₗ[ℚ] Space := LinearMap.id - return₃ δ

@[simp] theorem return₂_apply (δ : ℚ) (x : Space) :
    return₂ δ x = ((1 / 2 : ℚ) * x.2.1, (1 / 2 : ℚ) * x.1, (1 - δ) * x.2.2) := rfl

@[simp] theorem return₃_apply (δ : ℚ) (x : Space) :
    return₃ δ x = ((1 / 2 : ℚ) * x.2.2, (1 - δ) * x.2.1, (1 / 2 : ℚ) * x.1) := rfl

@[simp] theorem defect₂_apply (δ : ℚ) (x : Space) :
    defect₂ δ x = (x.1 - x.2.1 / 2, x.2.1 - x.1 / 2, δ * x.2.2) := by
  apply Prod.ext
  · change x.1 - (1 / 2 : ℚ) * x.2.1 = _
    ring
  · apply Prod.ext
    · change x.2.1 - (1 / 2 : ℚ) * x.1 = _
      ring
    · change x.2.2 - (1 - δ) * x.2.2 = _
      ring

@[simp] theorem defect₃_apply (δ : ℚ) (x : Space) :
    defect₃ δ x = (x.1 - x.2.2 / 2, δ * x.2.1, x.2.2 - x.1 / 2) := by
  change swapLast (defect₂ δ (swapLast x)) = _
  rw [defect₂_apply]
  rfl

theorem slack₂ (δ : ℚ) (x y : Space) :
    jointSlack spaceForm (return₂ δ) target x y =
      (1 / 2 : ℚ) * x.1 * y.1 + (3 / 4 : ℚ) * x.2.1 * y.2.1 +
        (2 * δ - δ ^ 2) * x.2.2 * y.2.2 := by
  simp only [jointSlack_apply, target_apply, return₂_apply, spaceForm_apply]
  ring

theorem slack₃ (δ : ℚ) (x y : Space) :
    jointSlack spaceForm (return₃ δ) target x y =
      (1 / 2 : ℚ) * x.1 * y.1 + (2 * δ - δ ^ 2) * x.2.1 * y.2.1 +
        (3 / 4 : ℚ) * x.2.2 * y.2.2 := by
  simp only [jointSlack_apply, target_apply, return₃_apply, spaceForm_apply]
  ring

theorem passive {δ : ℚ} (lo : 0 ≤ δ) (hi : δ ≤ 1 / 2) :
    (jointSlack spaceForm (return₂ δ) target).IsPosSemidef ∧
      (jointSlack spaceForm (return₃ δ) target).IsPosSemidef := by
  have weak : 0 ≤ 2 * δ - δ ^ 2 := by
    have h := mul_nonneg lo (show 0 ≤ 2 - δ by linarith)
    nlinarith only [h]
  refine ⟨jointSlack_psd space_metric fun x => ?_, jointSlack_psd space_metric fun x => ?_⟩
  · rw [slack₂]
    nlinarith only [sq_nonneg x.1, sq_nonneg x.2.1, mul_nonneg weak (sq_nonneg x.2.2)]
  · rw [slack₃]
    nlinarith only [sq_nonneg x.1, sq_nonneg x.2.2, mul_nonneg weak (sq_nonneg x.2.1)]

theorem passive_realization {δ : ℚ} (lo : 0 ≤ δ) (hi : δ ≤ 1 / 2) :
    Contractive unitForm spaceForm (scattering (return₂ δ) target) ∧
      Contractive unitForm spaceForm (scattering (return₃ δ) target) ∧
      Preserves spaceForm (LinearMap.id : Space →ₗ[ℚ] Space) ∧
      feedbackDefect (scattering (return₂ δ) target) LinearMap.id = defect₂ δ ∧
      feedbackDefect (scattering (return₃ δ) target) LinearMap.id = defect₃ δ := by
  obtain ⟨psd₂, psd₃⟩ := passive lo hi
  obtain ⟨contract₂, preserves, identity₂⟩ := passive_feedback psd₂
  obtain ⟨contract₃, _, identity₃⟩ := passive_feedback psd₃
  exact ⟨contract₂, contract₃, preserves, identity₂, identity₃⟩

def e₂ : Space := (0, 1, 0)
def e₃ : Space := (0, 0, 1)

/-- The largest lower bound on squared defect gain, attained on the weak axis. -/
theorem least_squared_gain₂ {δ : ℚ} (lo : 0 ≤ δ) (hi : δ ≤ 1 / 2) (g : ℚ) :
    (∀ x, g * spaceForm x x ≤ spaceForm (defect₂ δ x) (defect₂ δ x)) ↔ g ≤ δ ^ 2 := by
  constructor
  · intro h
    simpa [e₃, pow_two] using h e₃
  · intro h x
    have nonneg : 0 ≤ (1 / 4 : ℚ) - δ ^ 2 := by
      have h' := (sq_le_sq₀ lo (by norm_num : (0 : ℚ) ≤ 1 / 2)).2 hi
      norm_num at h'
      linarith only [h']
    have weak := mul_nonneg nonneg (add_nonneg (sq_nonneg x.1) (sq_nonneg x.2.1))
    refine (mul_le_mul_of_nonneg_right h (energy_nonneg space_metric x)).trans ?_
    simp only [spaceForm_apply, defect₂_apply]
    nlinarith only [weak, sq_nonneg (x.1 - x.2.1)]

theorem least_squared_gain₃ {δ : ℚ} (lo : 0 ≤ δ) (hi : δ ≤ 1 / 2) (g : ℚ) :
    (∀ x, g * spaceForm x x ≤ spaceForm (defect₃ δ x) (defect₃ δ x)) ↔ g ≤ δ ^ 2 := by
  constructor
  · intro h
    simpa [e₂, pow_two] using h e₂
  · intro h x
    have bound := (least_squared_gain₂ lo hi g).2 h (swapLast x)
    change _ ≤ spaceForm (swapLast (defect₂ δ (swapLast x))) (swapLast (defect₂ δ (swapLast x)))
    simpa only [swapLast_energy] using bound

theorem endpoint_kernel₂ : LinearMap.ker (defect₂ 0) = Submodule.span ℚ {e₃} := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun y : Space => y.2.1) h
    simp only [defect₂_apply] at h₁ h₂
    change x.1 - x.2.1 / 2 = 0 at h₁
    change x.2.1 - x.1 / 2 = 0 at h₂
    have x₁ : x.1 = 0 := by linarith
    have x₂ : x.2.1 = 0 := by linarith
    refine ⟨x.2.2, Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;> simp [e₃, x₁, x₂]
  · rintro ⟨c, rfl⟩
    simp [e₃, Prod.zero_eq_mk]

theorem endpoint_kernel₃ : LinearMap.ker (defect₃ 0) = Submodule.span ℚ {e₂} := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₃ := congrArg (fun y : Space => y.2.2) h
    simp only [defect₃_apply] at h₁ h₃
    change x.1 - x.2.2 / 2 = 0 at h₁
    change x.2.2 - x.1 / 2 = 0 at h₃
    have x₁ : x.1 = 0 := by linarith
    have x₃ : x.2.2 = 0 := by linarith
    refine ⟨x.2.1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;> simp [e₂, x₁, x₃]
  · rintro ⟨c, rfl⟩
    simp [e₂, Prod.zero_eq_mk]

private theorem orthogonal₂ (x : Space) :
    x ∈ spaceForm.orthogonal (LinearMap.ker (defect₂ 0)) ↔ x.2.2 = 0 := by
  rw [BilinForm.mem_orthogonal_iff, endpoint_kernel₂]
  constructor
  · intro h
    simpa [BilinForm.IsOrtho, e₃] using h e₃ (Submodule.mem_span_singleton_self e₃)
  · intro h y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp [BilinForm.IsOrtho, e₃, h]

private theorem orthogonal₃ (x : Space) :
    x ∈ spaceForm.orthogonal (LinearMap.ker (defect₃ 0)) ↔ x.2.1 = 0 := by
  rw [BilinForm.mem_orthogonal_iff, endpoint_kernel₃]
  constructor
  · intro h
    simpa [BilinForm.IsOrtho, e₂] using h e₂ (Submodule.mem_span_singleton_self e₂)
  · intro h y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp [BilinForm.IsOrtho, e₂, h]

/-- The least positive defect gain at zero is one half in both models. -/
theorem endpoint_positive_gains (g : ℚ) :
    ((∀ x ∈ spaceForm.orthogonal (LinearMap.ker (defect₂ 0)),
      g * spaceForm x x ≤ spaceForm (defect₂ 0 x) (defect₂ 0 x)) ↔ g ≤ 1 / 4) ∧
    ((∀ x ∈ spaceForm.orthogonal (LinearMap.ker (defect₃ 0)),
      g * spaceForm x x ≤ spaceForm (defect₃ 0 x) (defect₃ 0 x)) ↔ g ≤ 1 / 4) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    have witness := h (1, 1, 0) ((orthogonal₂ _).2 rfl)
    norm_num at witness
    linarith only [witness]
  · intro h x hx
    have zero := (orthogonal₂ x).1 hx
    refine (mul_le_mul_of_nonneg_right h (energy_nonneg space_metric x)).trans ?_
    simp only [spaceForm_apply, defect₂_apply, zero, mul_zero, add_zero]
    nlinarith only [sq_nonneg (x.1 - x.2.1)]
  · intro h
    have witness := h (1, 0, 1) ((orthogonal₃ _).2 rfl)
    norm_num at witness
    linarith only [witness]
  · intro h x hx
    have zero := (orthogonal₃ x).1 hx
    refine (mul_le_mul_of_nonneg_right h (energy_nonneg space_metric x)).trans ?_
    simp only [spaceForm_apply, defect₃_apply, zero, mul_zero, zero_add]
    nlinarith only [sq_nonneg (x.1 - x.2.2)]

def factor₂ : Space →ₗ[ℚ] ℚ := (2 / 3 : ℚ) • first + (1 / 3 : ℚ) • second
def factor₃ : Space →ₗ[ℚ] ℚ := (2 / 3 : ℚ) • first + (1 / 3 : ℚ) • third
def endpointFactor : Space →ₗ[ℚ] ℚ := factor₂ + (1 / 3 : ℚ) • third

@[simp] theorem factor₂_apply (b : Space) : factor₂ b = (2 / 3 : ℚ) * b.1 + (1 / 3 : ℚ) * b.2.1 := rfl
@[simp] theorem factor₃_apply (b : Space) : factor₃ b = (2 / 3 : ℚ) * b.1 + (1 / 3 : ℚ) * b.2.2 := rfl
@[simp] theorem endpointFactor_apply (b : Space) :
    endpointFactor b = (2 / 3 : ℚ) * b.1 + (1 / 3 : ℚ) * b.2.1 + (1 / 3 : ℚ) * b.2.2 := rfl

theorem exact_factors (δ : ℚ) : factor₂.comp (defect₂ δ) = target ∧
    factor₃.comp (defect₃ δ) = target := by
  constructor <;> apply LinearMap.ext <;> intro x <;> simp <;> ring

theorem individual_zero_tails (δ : ℚ) :
    HasTail spaceForm unitForm (defect₂ δ) target LinearMap.id factor₂ 0 ∧
      HasTail spaceForm unitForm (defect₃ δ) target LinearMap.id factor₃ 0 :=
  ⟨exact_tail space_metric (by simp) (exact_factors δ).1,
    exact_tail space_metric (by simp) (exact_factors δ).2⟩

theorem common_endpoint_factor : endpointFactor.comp (defect₂ 0) = target ∧
    endpointFactor.comp (defect₃ 0) = target := by
  constructor <;> apply LinearMap.ext <;> intro x <;> simp <;> ring

theorem common_endpoint_zero_tail :
    HasTail spaceForm unitForm (defect₂ 0) target LinearMap.id endpointFactor 0 ∧
      HasTail spaceForm unitForm (defect₃ 0) target LinearMap.id endpointFactor 0 :=
  ⟨exact_tail space_metric (by simp) common_endpoint_factor.1,
    exact_tail space_metric (by simp) common_endpoint_factor.2⟩

theorem no_common_invisible_subspace (δ : ℚ) (N : Submodule ℚ Space)
    (hidden : N ≤ LinearMap.ker target)
    (invariant₂ : ∀ x ∈ N, return₂ δ x ∈ N)
    (invariant₃ : ∀ x ∈ N, return₃ δ x ∈ N) : N = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have h₁ := LinearMap.mem_ker.mp (hidden hx)
  have h₂ := LinearMap.mem_ker.mp (hidden (invariant₂ x hx))
  have h₃ := LinearMap.mem_ker.mp (hidden (invariant₃ x hx))
  simp only [target_apply, return₂_apply, return₃_apply] at h₁ h₂ h₃
  have x₁ : x.1 = 0 := by linarith
  have x₂ : x.2.1 = 0 := by linarith
  have x₃ : x.2.2 = 0 := by linarith
  rw [Submodule.mem_bot]
  exact Prod.ext x₁ (Prod.ext x₂ x₃)

def solve₂ (δ : ℚ) (b : Space) : Space :=
  ((4 / 3 : ℚ) * b.1 + (2 / 3 : ℚ) * b.2.1, (2 / 3 : ℚ) * b.1 + (4 / 3 : ℚ) * b.2.1, b.2.2 / δ)

def solve₃ (δ : ℚ) (b : Space) : Space := swapLast (solve₂ δ (swapLast b))

theorem solve₂_replays {δ : ℚ} (nonzero : δ ≠ 0) (b : Space) :
    defect₂ δ (solve₂ δ b) = b := by
  rw [defect₂_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp [solve₂]
    ring
  · dsimp [solve₂]
    ring
  · change δ * (b.2.2 / δ) = b.2.2
    field_simp

theorem solve₃_replays {δ : ℚ} (nonzero : δ ≠ 0) (b : Space) :
    defect₃ δ (solve₃ δ b) = b := by
  change swapLast (defect₂ δ (solve₂ δ (swapLast b))) = _
  rw [solve₂_replays nonzero]
  rfl

theorem shared_unit_residual {δ : ℚ} (positive : 0 < δ) :
    defect₂ δ (solve₂ δ e₂) = e₂ ∧ defect₃ δ (solve₃ δ e₂) = e₂ ∧
      spaceForm e₂ e₂ = 1 ∧ target (solve₂ δ e₂) = 1 / 3 ∧ target (solve₃ δ e₂) = 0 := by
  refine ⟨solve₂_replays positive.ne' e₂, solve₃_replays positive.ne' e₂, ?_, ?_, ?_⟩
  · norm_num [e₂]
  · norm_num [solve₂, e₂]
  · change (1 / 2 : ℚ) * ((4 / 3 : ℚ) * 0 + (2 / 3 : ℚ) * 0) = 0
    norm_num

theorem e₂_incompatible_at_endpoint₃ : e₂ ∉ LinearMap.range (defect₃ 0) := by
  rintro ⟨x, equal⟩
  have h := congrArg (fun y : Space => y.2.1) equal
  norm_num [e₂] at h

theorem common_prediction_error {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {δ : ℚ} (positive : 0 < δ) (p : K) :
    (1 / 6 : K) ≤ max |(target (solve₂ δ e₂) : K) - p| |(target (solve₃ δ e₂) : K) - p| := by
  obtain ⟨_, _, _, t₂, t₃⟩ := shared_unit_residual positive
  have cast₂ : (target (solve₂ δ e₂) : K) = 1 / 3 := by rw [t₂]; norm_num
  have cast₃ : (target (solve₃ δ e₂) : K) = 0 := by rw [t₃]; norm_num
  rw [cast₂, cast₃]
  by_cases h : p ≤ 1 / 6
  · exact (show (1 / 6 : K) ≤ 1 / 3 - p by linarith).trans
      ((le_abs_self _).trans (le_max_left _ _))
  · exact (show (1 / 6 : K) ≤ -(0 - p) by linarith).trans
      ((neg_le_abs _).trans (le_max_right _ _))

def midpointFactor : Space →ₗ[ℚ] ℚ := (1 / 2 : ℚ) • (factor₂ + factor₃)

theorem midpointFactor_apply (b : Space) :
    midpointFactor b = (2 / 3 : ℚ) * b.1 + (1 / 6 : ℚ) * b.2.1 + (1 / 6 : ℚ) * b.2.2 := by
  simp [midpointFactor]
  ring

theorem midpoint_tails (δ : ℚ) {g : ℚ} (gain : (1 / 18 : ℚ) ≤ g) :
    HasTail spaceForm unitForm (defect₂ δ) target LinearMap.id midpointFactor g ∧
      HasTail spaceForm unitForm (defect₃ δ) target LinearMap.id midpointFactor g := by
  have nonneg : 0 ≤ g := (by norm_num : (0 : ℚ) ≤ 1 / 18).trans gain
  have bound (b : Space) : ((b.2.1 - b.2.2) / 6) ^ 2 ≤ g * spaceForm b b := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right gain (energy_nonneg space_metric b))
    rw [spaceForm_apply]
    nlinarith only [sq_nonneg b.1, sq_nonneg (b.2.1 + b.2.2)]
  refine ⟨⟨space_metric, unit_metric, by simp, nonneg, fun x => ?_⟩,
    ⟨space_metric, unit_metric, by simp, nonneg, fun x => ?_⟩⟩
  · rw [LocalResidualTarget.remainder_apply, ← LinearMap.congr_fun (exact_factors δ).1 x]
    let b := defect₂ δ x
    change (factor₂ b - midpointFactor b) * (factor₂ b - midpointFactor b) ≤ g * spaceForm b b
    calc
      _ = ((b.2.1 - b.2.2) / 6) ^ 2 := by simp only [factor₂_apply, midpointFactor_apply]; ring
      _ ≤ _ := bound b
  · rw [LocalResidualTarget.remainder_apply, ← LinearMap.congr_fun (exact_factors δ).2 x]
    let b := defect₃ δ x
    change (factor₃ b - midpointFactor b) * (factor₃ b - midpointFactor b) ≤ g * spaceForm b b
    calc
      _ = ((b.2.1 - b.2.2) / 6) ^ 2 := by simp only [factor₃_apply, midpointFactor_apply]; ring
      _ ≤ _ := bound b

/-- The midpoint attains the sharp common squared gain with full residual support. -/
theorem common_tail_iff {δ : ℚ} (positive : 0 < δ) (g : ℚ) :
    (∃ W, HasTail spaceForm unitForm (defect₂ δ) target LinearMap.id W g ∧
      HasTail spaceForm unitForm (defect₃ δ) target LinearMap.id W g) ↔ (1 / 18 : ℚ) ≤ g := by
  constructor
  · rintro ⟨W, tail₂, tail₃⟩
    let b : Space := (0, 1, -1)
    have norm : spaceForm b b = 2 := by norm_num [b]
    have t₂ : factor₂ b = 1 / 3 := by norm_num [b]
    have t₃ : factor₃ b = -(1 / 3) := by norm_num [b]
    have h₂ := tail₂.bound (solve₂ δ b)
    have h₃ := tail₃.bound (solve₃ δ b)
    rw [LocalResidualTarget.remainder_apply, ← LinearMap.congr_fun (exact_factors δ).1 (solve₂ δ b),
      LinearMap.comp_apply, solve₂_replays positive.ne', unitForm_apply, t₂, norm] at h₂
    rw [LocalResidualTarget.remainder_apply, ← LinearMap.congr_fun (exact_factors δ).2 (solve₃ δ b),
      LinearMap.comp_apply, solve₃_replays positive.ne', unitForm_apply, t₃, norm] at h₃
    nlinarith only [h₂, h₃, sq_nonneg (W b)]
  · intro gain
    exact ⟨midpointFactor, midpoint_tails δ gain⟩

end ChangingInvisible

namespace OmittedStencil

def firstColumn : ℚ →ₗ[ℚ] Plane := LinearMap.inl ℚ ℚ ℚ
def retain : Plane →ₗ[ℚ] Plane := firstColumn.comp first
def target : Plane →ₗ[ℚ] ℚ := (1 / 2 : ℚ) • first
def truncatedFactor : Plane →ₗ[ℚ] ℚ := target
def fullFactor : Plane →ₗ[ℚ] ℚ := planeRow (1 / 2) (1 / 2)

@[simp] theorem firstColumn_apply (x : ℚ) : firstColumn x = (x, 0) := rfl
@[simp] theorem retain_apply (r : Plane) : retain r = (r.1, 0) := rfl
@[simp] theorem target_apply (x : Plane) : target x = (1 / 2 : ℚ) * x.1 := rfl
@[simp] theorem truncatedFactor_apply (r : Plane) : truncatedFactor r = (1 / 2 : ℚ) * r.1 := rfl
@[simp] theorem fullFactor_apply (r : Plane) :
    fullFactor r = (1 / 2 : ℚ) * r.1 + (1 / 2 : ℚ) * r.2 := rfl

def internalReturn (a b : ℚ) : Plane →ₗ[ℚ] Plane := (a • second).prod ((1 - b) • second)
def defect (a b : ℚ) : Plane →ₗ[ℚ] Plane := LinearMap.id - internalReturn a b

@[simp] theorem return_apply (a b : ℚ) (x : Plane) :
    internalReturn a b x = (a * x.2, (1 - b) * x.2) := rfl

@[simp] theorem defect_apply (a b : ℚ) (x : Plane) :
    defect a b x = (x.1 - a * x.2, b * x.2) := by
  apply Prod.ext
  · rfl
  · change x.2 - (1 - b) * x.2 = b * x.2
    ring

theorem slack (a b : ℚ) (x y : Plane) :
    jointSlack planeForm (internalReturn a b) target x y =
      (3 / 4 : ℚ) * x.1 * y.1 + (1 - a ^ 2 - (1 - b) ^ 2) * x.2 * y.2 := by
  simp only [jointSlack_apply, planeForm_apply, return_apply, target_apply]
  ring

private theorem passive_of_coefficient {a b : ℚ} (nonneg : 0 ≤ 1 - a ^ 2 - (1 - b) ^ 2) :
    (jointSlack planeForm (internalReturn a b) target).IsPosSemidef :=
  jointSlack_psd plane_metric fun x => by
    rw [slack]
    nlinarith only [sq_nonneg x.1, mul_nonneg nonneg (sq_nonneg x.2)]

theorem passive {δ : ℚ} (lo : 0 ≤ δ) (hi : δ ≤ 1 / 2) :
    (jointSlack planeForm (internalReturn δ δ) target).IsPosSemidef ∧
      Contractive unitForm planeForm (scattering (internalReturn δ δ) target) ∧
      Preserves planeForm (LinearMap.id : Plane →ₗ[ℚ] Plane) ∧
      feedbackDefect (scattering (internalReturn δ δ) target) LinearMap.id = defect δ δ := by
  have psd := passive_of_coefficient (a := δ) (b := δ) (by
    have h := mul_nonneg lo (show 0 ≤ 1 - δ by linarith)
    nlinarith only [h])
  exact ⟨psd, passive_feedback psd⟩

theorem truncatedFactor_support : truncatedFactor.comp retain = truncatedFactor :=
  LinearMap.ext fun _ => rfl

/-- The incomplete identity holds on the checked first column. -/
theorem restricted_check_accepts (δ : ℚ) :
    (truncatedFactor.comp (defect δ δ)).comp firstColumn = target.comp firstColumn := by
  apply LinearMap.ext
  intro x
  simp

theorem actual_error_row (δ : ℚ) (x : Plane) :
    LocalResidualTarget.remainder (defect δ δ) target truncatedFactor x = (δ / 2) * x.2 := by
  simp
  ring

def truncatedRecord : ExteriorTargetRecord.Record ℚ Unit Unit Unit where
  defect _ _ := 1
  target _ _ := 1 / 2
  factor _ _ := 1 / 2

def zeroId : Unit ↪ Fin 2 where
  toFun _ := 0
  inj' := fun _ _ _ => Subsingleton.elim _ _

def originalDefect (δ : ℚ) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  let coordinates := LinearEquiv.finTwoArrow ℚ ℚ
  coordinates.symm.toLinearMap.comp ((defect δ δ).comp coordinates.toLinearMap)

def originalTarget : (Fin 2 → ℚ) →ₗ[ℚ] (Unit → ℚ) :=
  LinearMap.pi fun _ => target.comp (LinearEquiv.finTwoArrow ℚ ℚ).toLinearMap

theorem truncated_record_checked_unbound {δ : ℚ} (nonzero : δ ≠ 0) :
    truncatedRecord.check = true ∧
      ¬ ExteriorTargetRecord.Binding truncatedRecord zeroId zeroId {(0 : Fin 2)} (originalDefect δ)
        originalTarget := by
  constructor
  · apply truncatedRecord.check_eq_true.mpr
    ext i j
    cases i
    cases j
    norm_num [Matrix.mul_apply, truncatedRecord]
  · intro binding
    have omitted : (1 : Fin 2) ∉ Set.range zeroId := by
      rintro ⟨i, hi⟩
      change (0 : Fin 2) = 1 at hi
      exact (by decide : (0 : Fin 2) ≠ 1) hi
    have zero := congrFun (binding.defect.offColumn 1 omitted) ()
    change (defect δ δ (LinearEquiv.finTwoArrow ℚ ℚ (Pi.single (1 : Fin 2) 1))).1 = 0 at zero
    have basis : LinearEquiv.finTwoArrow ℚ ℚ (Pi.single (1 : Fin 2) 1) = (0, 1) := by decide
    rw [basis, defect_apply] at zero
    exact nonzero (by linarith)

theorem truncated_record_binds_iff (δ : ℚ) :
    ExteriorTargetRecord.Binding truncatedRecord zeroId zeroId {(0 : Fin 2)} (originalDefect δ)
      originalTarget ↔ δ = 0 := by
  constructor
  · intro binding
    by_contra nonzero
    exact (truncated_record_checked_unbound nonzero).2 binding
  · rintro rfl
    refine ⟨fun i => by cases i; simp [zeroId], ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨⟩
      funext i
      cases i
      decide +kernel
    · intro j omitted
      fin_cases j
      · exact (omitted ⟨(), rfl⟩).elim
      · funext i
        cases i
        decide +kernel
    · rintro ⟨⟩
      funext i
      cases i
      decide +kernel
    · intro j omitted
      fin_cases j
      · exact (omitted ⟨(), rfl⟩).elim
      · funext i
        cases i
        decide +kernel

private theorem unit_second_residual (a : ℚ) {b : ℚ} (nonzero : b ≠ 0) :
    defect a b (a / b, 1 / b) = (0, 1) := by
  rw [defect_apply]
  apply Prod.ext
  · change a / b - a * (1 / b) = 0
    ring
  · change b * (1 / b) = 1
    field_simp

theorem original_unit_residual {δ : ℚ} (positive : 0 < δ) :
    defect δ δ (1, 1 / δ) = (0, 1) ∧
      planeForm (defect δ δ (1, 1 / δ)) (defect δ δ (1, 1 / δ)) = 1 ∧ target (1, 1 / δ) = 1 / 2 := by
  have replay := unit_second_residual δ positive.ne'
  rw [div_self positive.ne'] at replay
  refine ⟨replay, ?_, ?_⟩
  · rw [replay]
    norm_num
  · norm_num

theorem every_first_row_factor_error {δ : ℚ} (positive : 0 < δ) (W : Plane →ₗ[ℚ] ℚ)
    (support : W.comp retain = W) :
    |LocalResidualTarget.remainder (defect δ δ) target W (1, 1 / δ)| = 1 / 2 := by
  obtain ⟨replay, _, targetValue⟩ := original_unit_residual positive
  have omitted : retain (defect δ δ (1, 1 / δ)) = 0 := by rw [replay]; rfl
  rw [LocalResidualTarget.remainder_eq_of_invisible support omitted, targetValue]
  norm_num

theorem no_first_row_tail_below {δ g : ℚ} (positive : 0 < δ) (gain : g < 1 / 4) :
    ¬ ∃ W, HasTail planeForm unitForm (defect δ δ) target retain W g := by
  obtain ⟨replay, norm, targetValue⟩ := original_unit_residual positive
  refine LocalResidualTarget.obstructed_by_invisible (x := ((1, 1 / δ) : Plane)) ?_ ?_
  · rw [replay]
    rfl
  · rw [norm, targetValue]
    norm_num at *
    exact gain

theorem full_factor_exact (δ : ℚ) : fullFactor.comp (defect δ δ) = target := by
  apply LinearMap.ext
  intro x
  simp
  ring

theorem full_zero_tail (δ : ℚ) : HasTail planeForm unitForm (defect δ δ) target LinearMap.id fullFactor 0 :=
  exact_tail plane_metric (by simp) (full_factor_exact δ)

theorem full_factor_squared_gain (g : ℚ) :
    (∀ r, unitForm (fullFactor r) (fullFactor r) ≤ g * planeForm r r) ↔ (1 / 2 : ℚ) ≤ g := by
  have gain : (1 / 2 : ℚ) ^ 2 + (1 / 2) ^ 2 = 1 / 2 := by norm_num
  rw [← gain]
  exact plane_row_squared_gain (1 / 2) (1 / 2) g (by norm_num)

theorem valid_endpoint :
    HasTail planeForm unitForm (defect 0 0) target retain truncatedFactor 0 ∧
      LinearMap.ker (defect 0 0) ≤ LinearMap.ker target := by
  have factor : truncatedFactor.comp (defect 0 0) = target := by
    apply LinearMap.ext
    intro x
    simp
  have tail := exact_tail plane_metric truncatedFactor_support factor
  exact ⟨tail, fun _ h => LinearMap.mem_ker.mpr (tail.annihilates_kernel (LinearMap.mem_ker.mp h))⟩

theorem stronger_passive {s : ℚ} (lo : 0 ≤ s) (hi : s ≤ 1 / 2) :
    (jointSlack planeForm (internalReturn s (s ^ 2)) target).IsPosSemidef ∧
      Contractive unitForm planeForm (scattering (internalReturn s (s ^ 2)) target) := by
  have weak : s ^ 2 ≤ 1 := by
    simpa using (sq_le_sq₀ lo (zero_le_one : (0 : ℚ) ≤ 1)).2 (by linarith : s ≤ 1)
  have h := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr weak)
  have psd := passive_of_coefficient (a := s) (b := s ^ 2) (by nlinarith only [h])
  exact ⟨psd, (passive_feedback psd).1⟩

theorem stronger_unit_residual {s : ℚ} (positive : 0 < s) :
    defect s (s ^ 2) (1 / s, 1 / s ^ 2) = (0, 1) ∧
      planeForm (defect s (s ^ 2) (1 / s, 1 / s ^ 2)) (defect s (s ^ 2) (1 / s, 1 / s ^ 2)) = 1 ∧
      target (1 / s, 1 / s ^ 2) = 1 / (2 * s) := by
  have nonzero := positive.ne'
  have replay := unit_second_residual s (pow_ne_zero 2 nonzero)
  have quotient : s / s ^ 2 = 1 / s := by field_simp
  rw [quotient] at replay
  refine ⟨replay, ?_, ?_⟩
  · rw [replay]
    norm_num
  · rw [target_apply]
    change (1 / 2 : ℚ) * (1 / s) = 1 / (2 * s)
    ring

theorem stronger_first_row_error {s : ℚ} (positive : 0 < s) (W : Plane →ₗ[ℚ] ℚ)
    (support : W.comp retain = W) :
    |LocalResidualTarget.remainder (defect s (s ^ 2)) target W (1 / s, 1 / s ^ 2)| = 1 / (2 * s) := by
  obtain ⟨replay, _, targetValue⟩ := stronger_unit_residual positive
  have omitted : retain (defect s (s ^ 2) (1 / s, 1 / s ^ 2)) = 0 := by rw [replay]; rfl
  rw [LocalResidualTarget.remainder_eq_of_invisible support omitted, targetValue, abs_of_nonneg (by positivity)]

end OmittedStencil

namespace CoherentLoss

def leak : Plane →ₗ[ℚ] ℚ := planeRow 1 (-1)
def assembledLoss : BilinForm ℚ Plane := unitForm.compl₁₂ leak leak

@[simp] theorem leak_apply (x : Plane) : leak x = x.1 - x.2 := by
  simp [leak, sub_eq_add_neg]

@[simp] theorem assembledLoss_apply (x y : Plane) :
    assembledLoss x y = (x.1 - x.2) * (y.1 - y.2) := by
  change leak x * leak y = _
  simp

theorem basis_loss :
    assembledLoss (1, 0) (1, 0) = 1 ∧ assembledLoss (0, 1) (0, 1) = 1 := by
  norm_num

theorem coherent_cancellation :
    assembledLoss (1, 1) (1, 1) = 0 ∧ planeForm (1, 1) (1, 1) = 2 := by
  norm_num

theorem no_strict_assembled_bound {η : ℚ} (positive : 0 < η) :
    ¬ ∀ x, η * planeForm x x ≤ assembledLoss x x := by
  intro bound
  have witness := bound (1, 1)
  rw [coherent_cancellation.1, coherent_cancellation.2] at witness
  linarith

private def average : Plane →ₗ[ℚ] ℚ := planeRow (1 / 2) (1 / 2)
def averageReturn : Plane →ₗ[ℚ] Plane := average.prod average

@[simp] theorem averageReturn_apply (x : Plane) : averageReturn x =
    ((1 / 2 : ℚ) * x.1 + (1 / 2 : ℚ) * x.2, (1 / 2 : ℚ) * x.1 + (1 / 2 : ℚ) * x.2) := rfl

theorem average_loss (x : Plane) :
    planeForm x x - planeForm (averageReturn x) (averageReturn x) = (1 / 2 : ℚ) * assembledLoss x x := by
  simp only [averageReturn_apply, planeForm_apply, assembledLoss_apply]
  ring

theorem average_nonexpansive (x : Plane) : planeForm (averageReturn x) (averageReturn x) ≤ planeForm x x := by
  apply sub_nonneg.mp
  rw [average_loss, assembledLoss_apply]
  exact mul_nonneg (by norm_num) (mul_self_nonneg _)

theorem no_finite_horizon_loss (L : ℕ) {η : ℚ} (positive : 0 < η) :
    ¬ ∀ x, η * planeForm x x ≤
      planeForm x x - planeForm (((averageReturn : Plane → Plane)^[L]) x) (((averageReturn : Plane → Plane)^[L]) x) := by
  intro bound
  have fixed : averageReturn (1, 1) = (1, 1) := by norm_num
  have iterated := Function.iterate_fixed (f := (averageReturn : Plane → Plane)) fixed L
  have witness := bound (1, 1)
  rw [iterated, sub_self, coherent_cancellation.2] at witness
  linarith

end CoherentLoss

namespace PerturbedTarget

def defect (δ : ℚ) : Plane →ₗ[ℚ] Plane := first.prod (δ • second)
def target : Plane →ₗ[ℚ] ℚ := planeRow 1 (1 / 4)
def factor (δ : ℚ) : Plane →ₗ[ℚ] ℚ := planeRow 1 (1 / (4 * δ))

@[simp] theorem defect_apply (δ : ℚ) (x : Plane) : defect δ x = (x.1, δ * x.2) := rfl
@[simp] theorem target_apply (x : Plane) : target x = x.1 + (1 / 4 : ℚ) * x.2 := by
  simp [target]
@[simp] theorem factor_apply (δ : ℚ) (b : Plane) : factor δ b = b.1 + (1 / (4 * δ)) * b.2 := by
  simp [factor]

theorem exact_factor {δ : ℚ} (nonzero : δ ≠ 0) : (factor δ).comp (defect δ) = target := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, factor_apply, defect_apply, target_apply]
  have coefficient : (1 / (4 * δ)) * δ = 1 / 4 := by field_simp
  rw [← mul_assoc, coefficient]

theorem weak_direction {δ : ℚ} (nonzero : δ ≠ 0) :
    defect δ (0, 1) = (0, δ) ∧ target (0, 1) = 1 / 4 ∧
      defect δ (0, 1 / δ) = (0, 1) ∧ target (0, 1 / δ) = 1 / (4 * δ) := by
  refine ⟨by simp, by norm_num, ?_, ?_⟩
  · rw [defect_apply]
    apply Prod.ext
    · rfl
    · change δ * (1 / δ) = 1
      field_simp
  · simp only [target_apply, zero_add]
    ring

theorem endpoint_obstruction (P : Plane →ₗ[ℚ] Plane) (g : ℚ) :
    ¬ ∃ W, HasTail planeForm unitForm (defect 0) target P W g := by
  rintro ⟨W, tail⟩
  have hidden : defect 0 (0, 1) = (0 : Plane) := by simp [Prod.zero_eq_mk]
  have impossible := tail.annihilates_kernel hidden
  norm_num at impossible

theorem full_squared_gain {δ : ℚ} (nonzero : δ ≠ 0) (g : ℚ) :
    (∀ x, unitForm (target x) (target x) ≤ g * planeForm (defect δ x) (defect δ x)) ↔
      1 + 1 / (16 * δ ^ 2) ≤ g := by
  have gain : (1 : ℚ) ^ 2 + (1 / (4 * δ)) ^ 2 = 1 + 1 / (16 * δ ^ 2) := by
    field_simp
    ring
  rw [← gain, ← plane_row_squared_gain 1 (1 / (4 * δ)) g (by norm_num)]
  change _ ↔ ∀ b, unitForm (factor δ b) (factor δ b) ≤ g * planeForm b b
  have exact (x : Plane) : factor δ (defect δ x) = target x := LinearMap.congr_fun (exact_factor nonzero) x
  constructor
  · intro h b
    let x : Plane := (b.1, b.2 / δ)
    have replay : defect δ x = b := by
      apply Prod.ext
      · rfl
      · change δ * (b.2 / δ) = b.2
        field_simp
    simpa only [← exact x, replay] using h x
  · intro h x
    simpa only [exact x] using h (defect δ x)

theorem nonpassive (δ : ℚ) :
    ¬ Contractive unitForm planeForm (scattering (LinearMap.id - defect δ) target) := by
  intro h
  let x : Plane := (2, 1)
  have witness := h (0, x)
  change target x * target x + planeForm (x - defect δ x) (x - defect δ x) ≤ 0 * 0 + planeForm x x at witness
  have value : target x = 9 / 4 := by norm_num [x]
  have returned : x - defect δ x = (0, 1 - δ) := by
    rw [defect_apply]
    apply Prod.ext <;> norm_num [x]
  simp only [value, returned, planeForm_apply] at witness
  dsimp [x] at witness
  nlinarith only [witness, sq_nonneg (1 - δ)]

end PerturbedTarget

end Max.ExteriorTargetControls

/-- info: 'Max.ExteriorTargetControls.ChangingInvisible.passive_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetControls.ChangingInvisible.passive_realization

/-- info: 'Max.ExteriorTargetControls.ChangingInvisible.least_squared_gain₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetControls.ChangingInvisible.least_squared_gain₃

/-- info: 'Max.ExteriorTargetControls.ChangingInvisible.endpoint_positive_gains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetControls.ChangingInvisible.endpoint_positive_gains

/-- info: 'Max.ExteriorTargetControls.ChangingInvisible.no_common_invisible_subspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetControls.ChangingInvisible.no_common_invisible_subspace

/-- info: 'Max.ExteriorTargetControls.ChangingInvisible.common_prediction_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetControls.ChangingInvisible.common_prediction_error

/-- info: 'Max.ExteriorTargetControls.ChangingInvisible.common_tail_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetControls.ChangingInvisible.common_tail_iff

/-- info: 'Max.ExteriorTargetControls.ChangingInvisible.common_endpoint_zero_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetControls.ChangingInvisible.common_endpoint_zero_tail

/-- info: 'Max.ExteriorTargetControls.OmittedStencil.no_first_row_tail_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetControls.OmittedStencil.no_first_row_tail_below

/-- info: 'Max.ExteriorTargetControls.OmittedStencil.truncated_record_checked_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetControls.OmittedStencil.truncated_record_checked_unbound

/-- info: 'Max.ExteriorTargetControls.OmittedStencil.truncated_record_binds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetControls.OmittedStencil.truncated_record_binds_iff

/-- info: 'Max.ExteriorTargetControls.OmittedStencil.stronger_first_row_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetControls.OmittedStencil.stronger_first_row_error

/-- info: 'Max.ExteriorTargetControls.CoherentLoss.no_finite_horizon_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetControls.CoherentLoss.no_finite_horizon_loss

/-- info: 'Max.ExteriorTargetControls.PerturbedTarget.endpoint_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetControls.PerturbedTarget.endpoint_obstruction

/-- info: 'Max.ExteriorTargetControls.PerturbedTarget.full_squared_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetControls.PerturbedTarget.full_squared_gain
