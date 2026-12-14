import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Stages

/-! Existence and uniqueness of the exact finite reciprocal stage solve. -/

namespace Navier.FreeSurfaceResponseCurl.ReciprocalGraph

open scoped RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "Z" => EnergyState V H

private theorem coupled_add (K : V →L[ℝ] V) (B : V →L[ℝ] H) (x y : Z) :
    coupled K B (x + y) = coupled K B x + coupled K B y := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp [coupled, map_add]
    abel
  · simp [coupled, map_add]
    abel

private theorem coupled_smul (K : V →L[ℝ] V) (B : V →L[ℝ] H) (c : ℝ) (x : Z) :
    coupled K B (c • x) = c • coupled K B x := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [coupled, map_smul, smul_add]

private def stageOperator (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ) :
    (Fin 2 → Z) →ₗ[ℝ] (Fin 2 → Z) where
  toFun x j := inverseTableau x j + D • coupled K B (x j)
  map_add' x y := by
    funext j
    change inverseTableau (fun i => x i + y i) j + D • coupled K B (x j + y j) =
      (inverseTableau x j + D • coupled K B (x j)) + (inverseTableau y j + D • coupled K B (y j))
    rw [coupled_add]
    unfold inverseTableau
    split_ifs <;> module
  map_smul' c x := by
    funext j
    change inverseTableau (fun i => c • x i) j + D • coupled K B (c • x j) =
      c • (inverseTableau x j + D • coupled K B (x j))
    rw [coupled_smul]
    unfold inverseTableau
    split_ifs <;> module

private theorem stageOperator_injective (K : V →L[ℝ] V)
    (viscosity : ∀ v, 0 ≤ inner ℝ v (K v))
    (B : V →L[ℝ] H) (D : ℝ) (duration : 0 ≤ D) :
    Function.Injective (stageOperator K B D) := by
  apply (injective_iff_map_eq_zero _).2
  intro x zero
  have row (j : Fin 2) : inverseTableau x j + D • coupled K B (x j) = 0 := congrFun zero j
  have h₀ := row 0
  have h₁ := row 1
  simp only [inverseTableau, if_true, if_neg (show (1 : Fin 2) ≠ 0 by decide)] at h₀ h₁
  have passive (j : Fin 2) : 0 ≤ inner ℝ (x j) (D • coupled K B (x j)) := by
    rw [real_inner_smul_right, coupled_work]
    exact mul_nonneg duration (viscosity _)
  have bound := radau_passive_stage_bound (x 0) (x 1) _ _ 0 0 h₀ h₁ (passive 0) (passive 1)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at bound
  have first : ‖x 0‖ = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, sq_nonneg ‖x 0 - x 1‖]
  have last : ‖x 1‖ = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, sq_nonneg ‖x 0 - x 1‖]
  funext j
  fin_cases j
  · exact norm_eq_zero.mp first
  · exact norm_eq_zero.mp last

/-- The passive within-stage operator and the two Radau inverse rows
determine both exact stages for any common initial state and imposed load. -/
theorem exact_stages_exists_unique [FiniteDimensional ℝ V] [FiniteDimensional ℝ H]
    (K : V →L[ℝ] V) (viscosity : ∀ v, 0 ≤ inner ℝ v (K v))
    (B : V →L[ℝ] H) (D : ℝ) (duration : 0 ≤ D) (old : Z) (wind : Fin 2 → Z) :
    ∃! stage, Stages K B D old wind stage := by
  let op := stageOperator K B D
  let rhs := fun j => D • wind j + inverseTableau (fun _ => old) j
  have injective := stageOperator_injective K viscosity B D duration
  have surjective := LinearMap.injective_iff_surjective.mp injective
  have contact (stage : Fin 2 → Z) : Stages K B D old wind stage ↔ op stage = rhs := by
    unfold Stages
    rw [funext_iff]
    apply forall_congr'
    intro j
    change inverseTableau (fun i => stage i - old) j + D • coupled K B (stage j) =
      D • wind j ↔ inverseTableau stage j + D • coupled K B (stage j) =
        D • wind j + inverseTableau (fun _ => old) j
    rw [inverseTableau_sub, sub_add_eq_add_sub, sub_eq_iff_eq_add]
  obtain ⟨stage, matched⟩ := surjective rhs
  exact ⟨stage, (contact stage).2 matched, fun other fits =>
    injective ((contact other).1 fits |>.trans matched.symm)⟩

end
end Navier.FreeSurfaceResponseCurl.ReciprocalGraph
