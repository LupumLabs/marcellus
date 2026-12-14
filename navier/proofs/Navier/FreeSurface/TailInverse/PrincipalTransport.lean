import Navier.FreeSurface.TailInverse.Principal
import Mathlib.Analysis.Normed.Operator.Banach

/-! Inversion with an injective preconditioner between residual and state spaces. -/

set_option autoImplicit false

namespace Navier.FreeSurface.TailInverse

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Invert `B ∘ L` on the state space and use injectivity of `B` on the entire
residual space to recover a two-sided inverse of `L`. -/
theorem exists_inverse_of_injective_preconditioner
    (L : X →L[𝕜] Y) (B : Y →L[𝕜] X) (hinjective : Function.Injective B) {z : ℝ}
    (hdefect : ‖1 - B.comp L‖ ≤ z) (hcontract : z < 1) :
    ∃ G : Y →L[𝕜] X, G.comp L = ContinuousLinearMap.id 𝕜 X ∧
      L.comp G = ContinuousLinearMap.id 𝕜 Y ∧ ‖G‖ ≤ ‖B‖ / (1 - z) := by
  obtain ⟨D, hDleft, hDright, hDnorm⟩ :=
    exists_inverse_of_preconditioned_defect (1 : X →L[𝕜] X) (B.comp L) isUnit_one
      (by simpa only [one_mul] using hdefect) hcontract
  refine ⟨D.comp B, ?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.comp_assoc]
    exact hDleft
  · apply ContinuousLinearMap.ext
    intro y
    apply hinjective
    exact DFunLike.congr_fun hDright (B y)
  · have hnormD : ‖D‖ ≤ 1 / (1 - z) :=
      hDnorm.trans (div_le_div_of_nonneg_right ContinuousLinearMap.norm_id_le
        (sub_nonneg.mpr hcontract.le))
    calc
      ‖D.comp B‖ ≤ ‖D‖ * ‖B‖ := D.opNorm_comp_le B
      _ ≤ (1 / (1 - z)) * ‖B‖ := mul_le_mul_of_nonneg_right hnormD (norm_nonneg _)
      _ = ‖B‖ / (1 - z) := by rw [one_div, div_eq_mul_inv, mul_comm]

/-- Certify an inverse of the compressed derivative from tail residuals to tail states using
the flat inverse and the bounds for the normalized derivative. The bound uses the norm of the
composed preconditioner, so estimates can retain cancellation in that composition. -/
theorem exists_compressedInverse_of_principalCorrection
    (L : X →L[𝕜] Y) (flatInverse : Y ≃L[𝕜] X) (T S : X →L[𝕜] X) (j : ℕ)
    {p lower : ℝ}
    (hsplit : (flatInverse : Y →L[𝕜] X).comp L = 1 + T + S)
    (hpower : ‖T ^ (j + 1)‖ ≤ p) (hlower : ‖principalCorrection T j * S‖ ≤ lower)
    (hcontract : p + lower < 1) :
    ∃ G : Y →L[𝕜] X, G.comp L = ContinuousLinearMap.id 𝕜 X ∧
      L.comp G = ContinuousLinearMap.id 𝕜 Y ∧
      ‖G‖ ≤
        ‖(principalCorrection T j).comp (flatInverse : Y →L[𝕜] X)‖ / (1 - (p + lower)) := by
  let C := principalCorrection T j
  let A : X →L[𝕜] X := 1 + T + S
  let R := (flatInverse : Y →L[𝕜] X)
  let B := C.comp R
  have hB : B.comp L = C * A := by
    change (C.comp R).comp L = C.comp A
    rw [ContinuousLinearMap.comp_assoc, hsplit]
  have hC : IsUnit C := by
    apply isUnit_principalCorrection_of_power
    have hnonneg : 0 ≤ lower := (norm_nonneg _).trans hlower
    exact hpower.trans_lt ((le_add_of_nonneg_right hnonneg).trans_lt hcontract)
  have hBinjective : Function.Injective B :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp hC).1.comp flatInverse.injective
  refine exists_inverse_of_injective_preconditioner L B hBinjective ?_ hcontract
  rw [hB]
  exact (norm_principalCorrection_defect_le T S j).trans (add_le_add hpower hlower)

end Navier.FreeSurface.TailInverse
