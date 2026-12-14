import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.FloorTransfer

/-! The mass infimum on a trace fiber is attained by its orthogonal representative. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell

variable {E X T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup T] [Module ℝ T]

/-- The actual field image of a trace fiber is the affine translate of the eliminated space
through the field of any representative. -/
theorem field_image_traceFiber_eq (trace : X →ₗ[ℝ] T) (field : X →ₗ[ℝ] E)
    {t : T} (x₀ : X) (hx₀ : trace x₀ = t) :
    field '' {x : X | trace x = t} =
      {v : E | v - field x₀ ∈ trace.ker.map field} := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    change trace x = t at hx
    exact Submodule.mem_map.mpr ⟨x - x₀, by rw [LinearMap.mem_ker, map_sub, hx, hx₀, sub_self],
      map_sub field x x₀⟩
  · intro hv
    obtain ⟨u, hu, equal⟩ := Submodule.mem_map.mp hv
    refine ⟨u + x₀, ?_, ?_⟩
    · change trace (u + x₀) = t
      rw [map_add, LinearMap.mem_ker.mp hu, hx₀, zero_add]
    · rw [map_add, equal, sub_add_cancel]

/-- Orthogonal removal of the eliminated component is independent of the chosen lift. -/
theorem orthogonal_massRepresentative_eq_of_trace_eq
    (trace : X →ₗ[ℝ] T) (field : X →ₗ[ℝ] E) [(trace.ker.map field).HasOrthogonalProjection]
    {x y : X} (same : trace x = trace y) :
    field x - (trace.ker.map field).starProjection (field x) =
      field y - (trace.ker.map field).starProjection (field y) := by
  let U := trace.ker.map field
  have member : field x - field y ∈ U :=
    Submodule.mem_map.mpr ⟨x - y, by rw [LinearMap.mem_ker, map_sub, same, sub_self],
      map_sub field x y⟩
  have projection := U.starProjection_eq_self_iff.mpr member
  rw [map_sub] at projection
  apply sub_eq_zero.mp
  calc
    _ = (field x - field y) - (U.starProjection (field x) - U.starProjection (field y)) := by abel
    _ = 0 := by rw [projection, sub_self]

/-- One supplied coefficient representative suffices for an attained minimum. The minimizing
field belongs to the actual image of the fiber. -/
theorem isLeast_traceFiber_mass (trace : X →ₗ[ℝ] T) (field : X →ₗ[ℝ] E)
    [(trace.ker.map field).HasOrthogonalProjection] {t : T} (x₀ : X) (hx₀ : trace x₀ = t) :
    IsLeast {e : ℝ | ∃ x : X, trace x = t ∧ ‖field x‖ ^ 2 = e}
      (‖field x₀ - (trace.ker.map field).starProjection (field x₀)‖ ^ 2) := by
  let U := trace.ker.map field
  let z := field x₀ - U.starProjection (field x₀)
  have member : z ∈ field '' {x : X | trace x = t} := by
    rw [field_image_traceFiber_eq trace field x₀ hx₀]
    change z - field x₀ ∈ U
    rw [show z - field x₀ = -U.starProjection (field x₀) by dsimp only [z]; abel]
    exact U.neg_mem (U.starProjection_apply_mem _)
  change IsLeast _ (‖z‖ ^ 2)
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, equal⟩ := member
    exact ⟨x, hx, congrArg (fun v : E => ‖v‖ ^ 2) equal⟩
  · rintro _ ⟨x, hx, rfl⟩
    change ‖field x₀ - U.starProjection (field x₀)‖ ^ 2 ≤ ‖field x‖ ^ 2
    rw [← orthogonal_massRepresentative_eq_of_trace_eq trace field (hx.trans hx₀.symm),
      ← U.starProjection_orthogonal_val]
    exact norm_sq_projection_le Uᗮ _

theorem traceFiber_mass_eq_of_representative (trace : X →ₗ[ℝ] T) (field : X →ₗ[ℝ] E)
    [(trace.ker.map field).HasOrthogonalProjection] {t : T} (x₀ : X) (hx₀ : trace x₀ = t) :
    sInf {e : ℝ | ∃ x : X, trace x = t ∧ ‖field x‖ ^ 2 = e} =
      ‖field x₀ - (trace.ker.map field).starProjection (field x₀)‖ ^ 2 :=
  (isLeast_traceFiber_mass trace field x₀ hx₀).csInf_eq

/-- The hanging constraints and prescribed free load fix the full trace in its registered order. -/
theorem trace_eq_liftTrace_iff (ρ : ℝ) (t : LocalQuotients ℝ) (q : Fin 15 → ℝ) :
    t = liftTrace ρ q ↔ traceLoads ρ t = 0 ∧ freeTrace t = q := by
  constructor
  · rintro rfl
    exact ⟨traceLoads_liftTrace ρ q, freeTrace_liftTrace ρ q⟩
  · rintro ⟨rows, free⟩
    rw [← free, liftTrace_freeTrace ρ t rows]

/-- A right-inverse equation at this one free load relates the fiber infimum to the
quotient mass used by the Schur test. -/
theorem traceFiber_mass_eq_massOrthogonalComplement (ρ : ℝ) (trace : X →ₗ[ℝ] LocalQuotients ℝ)
    (lift : LocalQuotients ℝ →ₗ[ℝ] X) (field : X →ₗ[ℝ] E)
    [(trace.ker.map field).HasOrthogonalProjection] (q : Fin 15 → ℝ)
    (hliftq : trace (lift (liftTrace ρ q)) = liftTrace ρ q) :
    sInf {e : ℝ | ∃ x : X, trace x = liftTrace ρ q ∧ ‖field x‖ ^ 2 = e} =
      ‖massOrthogonalComplement (trace.ker.map field) (field.comp (lift.comp (liftTrace ρ))) q‖ ^ 2 :=
  traceFiber_mass_eq_of_representative trace field (lift (liftTrace ρ q)) hliftq

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell
