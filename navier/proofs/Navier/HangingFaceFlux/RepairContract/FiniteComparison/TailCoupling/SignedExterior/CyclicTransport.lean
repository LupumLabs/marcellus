import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SignedExterior.Filter

/-! Compare actions on a moving load in a common physical norm. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SignedExterior

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Intertwining defects are needed on the actual finite orbit of the load.
The initial defect includes any component omitted by the model. -/
theorem cyclic_transport_defect (A : X →L[ℝ] X) (B : Y →L[ℝ] Y) (J : X →ₗᵢ[ℝ] Y)
    (hB : ‖B‖ ≤ 1) (r : ℕ) (f : X) (g : Y) (ε₀ : ℝ) (ε : Fin r → ℝ)
    (h₀ : ‖J f - g‖ ≤ ε₀)
    (hstep : ∀ j : Fin r, ‖J (A ((A ^ (j : ℕ)) f)) - B (J ((A ^ (j : ℕ)) f))‖ ≤ ε j) :
    ‖J ((A ^ r) f) - (B ^ r) g‖ ≤ ε₀ + ∑ j, ε j := by
  let record : Fin (r + 1) → Y := fun j => J ((A ^ (j : ℕ)) f)
  have hfirst : ‖record 0 - g‖ ≤ ε₀ := by simpa [record] using h₀
  have hnext (j : Fin r) : ‖record j.succ - B (record j.castSucc)‖ ≤ ε j := by
    simpa only [record, Fin.val_succ, Fin.val_castSucc, pow_succ', mul_apply_eq_comp] using hstep j
  simpa only [record, Fin.val_last] using contraction_chain_defect B hB r g record ε₀ ε hfirst hnext

/-- A moment charges both the initial load error and the defect of the transported action. -/
theorem directional_moment_defect (J : X →ₗᵢ[ℝ] Y) (f x : X) (g y : Y) :
    |inner ℝ f x - inner ℝ g y| ≤ ‖J f - g‖ * ‖x‖ + ‖g‖ * ‖J x - y‖ := by
  have hpair : inner ℝ f x - inner ℝ g y = inner ℝ (J f - g) (J x) + inner ℝ g (J x - y) := by
    rw [inner_sub_left, inner_sub_right, J.inner_map_map]
    ring
  rw [hpair]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_real_inner_le_norm _ _))
  simpa only [J.norm_map] using abs_real_inner_le_norm (J f - g) (J x)

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SignedExterior
