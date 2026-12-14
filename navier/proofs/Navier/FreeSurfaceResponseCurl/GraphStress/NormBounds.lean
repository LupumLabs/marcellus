import Navier.FreeSurfaceResponseCurl.GraphStress.Bounds
import Navier.FreeSurfaceResponseCurl.GraphStress.Norm

/-! The normal and rotated tangential traction errors over normalized
horizontal area, using a uniform bound on the squared slope. -/

namespace Navier.FreeSurfaceResponseCurl.GraphStress

open Navier.FreeSurfaceResponse
open Navier.Semantics.FreeSurfaceHorizontalRealization
open Navier.Semantics.FreeSurfaceCellCertificate

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private theorem sqrt_positive {q : Horizontal → ℝ} (hq : ∀ x, 0 ≤ q x) (x : Horizontal) :
    0 < Real.sqrt (1 + q x) := Real.sqrt_pos.2 (by linarith [hq x])

private theorem continuous_invSqrt {q : Horizontal → ℝ} (hc : Continuous q) (hq : ∀ x, 0 ≤ q x) :
    Continuous (fun x => invSqrt (q x)) :=
  (Real.continuous_sqrt.comp (continuous_const.add hc)).inv₀ (fun x => (sqrt_positive hq x).ne')

private theorem continuous_invD {q : Horizontal → ℝ} (hc : Continuous q) (hq : ∀ x, 0 ≤ q x) :
    Continuous (fun x => invD (q x)) :=
  (continuous_const.add hc).inv₀ (fun x => by change 1 + q x ≠ 0; linarith [hq x])

private theorem continuous_invDSqrt {q : Horizontal → ℝ} (hc : Continuous q) (hq : ∀ x, 0 ≤ q x) :
    Continuous (fun x => invDSqrt (q x)) :=
  ((continuous_const.add hc).mul (Real.continuous_sqrt.comp (continuous_const.add hc))).inv₀
    (fun x => mul_ne_zero (by change 1 + q x ≠ 0; linarith [hq x]) (sqrt_positive hq x).ne')

private theorem continuous_normalizationTaylor (alpha : ℝ) {q : Horizontal → ℝ} (hc : Continuous q) :
    Continuous (fun x => normalizationTaylor alpha (q x)) := by
  unfold normalizationTaylor
  fun_prop

theorem normalResidual_continuous {q base U capillary L : Horizontal → ℝ} (hq : Continuous q)
    (hbase : Continuous base) (hU : Continuous U) (hC : Continuous capillary) (hL : Continuous L)
    (nonnegative : ∀ x, 0 ≤ q x) :
    Continuous (fun x => normalResidual (q x) (base x) (U x) (capillary x) (L x)) :=
  ((hbase.add ((continuous_invD hq nonnegative).mul hU)).sub
    ((continuous_invDSqrt hq nonnegative).mul hC)).sub ((continuous_invSqrt hq nonnegative).mul hL)

theorem normalApprox_continuous {q base U capillary L : Horizontal → ℝ} (hq : Continuous q)
    (hbase : Continuous base) (hU : Continuous U) (hC : Continuous capillary) (hL : Continuous L) :
    Continuous (fun x => normalApprox (q x) (base x) (U x) (capillary x) (L x)) :=
  ((hbase.add ((continuous_normalizationTaylor 1 hq).mul hU)).sub
    ((continuous_normalizationTaylor (3 / 2) hq).mul hC)).sub ((continuous_normalizationTaylor (1 / 2) hq).mul hL)

theorem rotatedTangentResidual_continuous {q : Horizontal → ℝ} {U L : Horizontal → Vector}
    (hq : Continuous q) (hU : Continuous U) (hL : Continuous L) (nonnegative : ∀ x, 0 ≤ q x) :
    Continuous (fun x => rotatedTangentResidual (q x) (U x) (L x)) :=
  ((continuous_invD hq nonnegative).smul hU).sub ((continuous_invSqrt hq nonnegative).smul hL)

theorem rotatedTangentApprox_continuous {q : Horizontal → ℝ} {U L : Horizontal → Vector}
    (hq : Continuous q) (hU : Continuous U) (hL : Continuous L) :
    Continuous (fun x => rotatedTangentApprox (q x) (U x) (L x)) :=
  ((continuous_normalizationTaylor 1 hq).smul hU).sub ((continuous_normalizationTaylor (1 / 2) hq).smul hL)

theorem normalRMS_error (p : Parameters) (q base U capillary L flat : Horizontal → ℝ) (M : ℝ)
    (hq : Continuous q) (hU : Continuous U) (hC : Continuous capillary) (hL : Continuous L)
    (bound : ∀ x, 0 ≤ q x ∧ q x ≤ M) :
    normRMS p (fun x => (normalResidual (q x) (base x) (U x) (capillary x) (L x) - flat x) -
        (normalApprox (q x) (base x) (U x) (capillary x) (L x) - flat x)) ≤
      M ^ 3 * (normRMS p U + 35 / 16 * normRMS p capillary + 5 / 16 * normRMS p L) := by
  let dU (x : Horizontal) := invD (q x) - taylorInvD (q x)
  let dC (x : Horizontal) := invDSqrt (q x) - taylorInvDSqrt (q x)
  let dL (x : Horizontal) := invSqrt (q x) - taylorInvSqrt (q x)
  have nonnegative (x : Horizontal) : 0 ≤ q x := (bound x).1
  have nonnegCap : 0 ≤ M := (bound 0).1.trans (bound 0).2
  have cube (x : Horizontal) : q x ^ 3 ≤ M ^ 3 :=
    pow_le_pow_left₀ (nonnegative x) (bound x).2 3
  have cu : Continuous dU :=
    (continuous_invD hq nonnegative).sub (continuous_normalizationTaylor 1 hq)
  have cc : Continuous dC :=
    (continuous_invDSqrt hq nonnegative).sub (continuous_normalizationTaylor (3 / 2) hq)
  have cl : Continuous dL :=
    (continuous_invSqrt hq nonnegative).sub (continuous_normalizationTaylor (1 / 2) hq)
  have u := normRMS_mul_le p cu hU (pow_nonneg nonnegCap 3)
    (fun x => (invD_error (nonnegative x)).trans (cube x))
  have c := normRMS_mul_le p cc hC (mul_nonneg (by norm_num : (0 : ℝ) ≤ 35 / 16) (pow_nonneg nonnegCap 3))
    (fun x => (invDSqrt_error (nonnegative x)).trans (mul_le_mul_of_nonneg_left (cube x) (by norm_num)))
  have l := normRMS_mul_le p cl hL (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 16) (pow_nonneg nonnegCap 3))
    (fun x => (invSqrt_error (nonnegative x)).trans (mul_le_mul_of_nonneg_left (cube x) (by norm_num)))
  have combined : (fun x => (normalResidual (q x) (base x) (U x) (capillary x) (L x) - flat x) -
        (normalApprox (q x) (base x) (U x) (capillary x) (L x) - flat x)) =
      fun x => (dU x * U x - dC x * capillary x) - dL x * L x := by
    funext x
    unfold normalResidual normalApprox dU dC dL
    ring
  rw [combined]
  calc
    _ ≤ normRMS p (fun x => dU x * U x - dC x * capillary x) + normRMS p (fun x => dL x * L x) :=
      normRMS_sub_le p ((cu.mul hU).sub (cc.mul hC)) (cl.mul hL)
    _ ≤ (normRMS p (fun x => dU x * U x) + normRMS p (fun x => dC x * capillary x)) +
        normRMS p (fun x => dL x * L x) :=
      add_le_add (normRMS_sub_le p (cu.mul hU) (cc.mul hC)) le_rfl
    _ ≤ (M ^ 3 * normRMS p U + (35 / 16 * M ^ 3) * normRMS p capillary) +
        (5 / 16 * M ^ 3) * normRMS p L := add_le_add (add_le_add u c) l
    _ = _ := by ring

theorem tangentRMS_error (p : Parameters) (q : Horizontal → ℝ) (U L flat : Horizontal → Vector) (M : ℝ)
    (hq : Continuous q) (hU : Continuous U) (hL : Continuous L) (bound : ∀ x, 0 ≤ q x ∧ q x ≤ M) :
    tangentRMS p (fun x => (rotatedTangentResidual (q x) (U x) (L x) - flat x) -
        (rotatedTangentApprox (q x) (U x) (L x) - flat x)) ≤
      M ^ 3 * (tangentRMS p U + 5 / 16 * tangentRMS p L) := by
  let dU (x : Horizontal) := invD (q x) - taylorInvD (q x)
  let dL (x : Horizontal) := invSqrt (q x) - taylorInvSqrt (q x)
  have nonnegative (x : Horizontal) : 0 ≤ q x := (bound x).1
  have nonnegCap : 0 ≤ M := (bound 0).1.trans (bound 0).2
  have cube (x : Horizontal) : q x ^ 3 ≤ M ^ 3 :=
    pow_le_pow_left₀ (nonnegative x) (bound x).2 3
  have cu : Continuous dU :=
    (continuous_invD hq nonnegative).sub (continuous_normalizationTaylor 1 hq)
  have cl : Continuous dL :=
    (continuous_invSqrt hq nonnegative).sub (continuous_normalizationTaylor (1 / 2) hq)
  have u := tangentRMS_smul_le p cu hU (pow_nonneg nonnegCap 3)
    (fun x => (invD_error (nonnegative x)).trans (cube x))
  have l := tangentRMS_smul_le p cl hL (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 16) (pow_nonneg nonnegCap 3))
    (fun x => (invSqrt_error (nonnegative x)).trans (mul_le_mul_of_nonneg_left (cube x) (by norm_num)))
  have combined : (fun x => (rotatedTangentResidual (q x) (U x) (L x) - flat x) -
        (rotatedTangentApprox (q x) (U x) (L x) - flat x)) =
      fun x => dU x • U x - dL x • L x := by
    funext x i
    simp only [rotatedTangentResidual, rotatedTangentApprox, dU, dL, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [combined]
  calc
    _ ≤ tangentRMS p (fun x => dU x • U x) + tangentRMS p (fun x => dL x • L x) :=
      tangentRMS_sub_le p (cu.smul hU) (cl.smul hL)
    _ ≤ M ^ 3 * tangentRMS p U + (5 / 16 * M ^ 3) * tangentRMS p L := add_le_add u l
    _ = _ := by ring

theorem normalRMS_value_error (p : Parameters) (q base U capillary L flat : Horizontal → ℝ) (M : ℝ)
    (hq : Continuous q) (hbase : Continuous base) (hU : Continuous U) (hC : Continuous capillary)
    (hL : Continuous L) (hf : Continuous flat) (bound : ∀ x, 0 ≤ q x ∧ q x ≤ M) :
    |normRMS p (fun x => normalResidual (q x) (base x) (U x) (capillary x) (L x) - flat x) -
      normRMS p (fun x => normalApprox (q x) (base x) (U x) (capillary x) (L x) - flat x)| ≤
      M ^ 3 * (normRMS p U + 35 / 16 * normRMS p capillary + 5 / 16 * normRMS p L) :=
  (normRMS_abs_sub_le p ((normalResidual_continuous hq hbase hU hC hL (fun x => (bound x).1)).sub hf)
    ((normalApprox_continuous hq hbase hU hC hL).sub hf)).trans
      (normalRMS_error p q base U capillary L flat M hq hU hC hL bound)

theorem tangentRMS_value_error (p : Parameters) (q : Horizontal → ℝ) (U L flat : Horizontal → Vector) (M : ℝ)
    (hq : Continuous q) (hU : Continuous U) (hL : Continuous L) (hf : Continuous flat)
    (bound : ∀ x, 0 ≤ q x ∧ q x ≤ M) :
    |tangentRMS p (fun x => rotatedTangentResidual (q x) (U x) (L x) - flat x) -
      tangentRMS p (fun x => rotatedTangentApprox (q x) (U x) (L x) - flat x)| ≤
      M ^ 3 * (tangentRMS p U + 5 / 16 * tangentRMS p L) :=
  (tangentRMS_abs_sub_le p ((rotatedTangentResidual_continuous hq hU hL (fun x => (bound x).1)).sub hf)
    ((rotatedTangentApprox_continuous hq hU hL).sub hf)).trans
      (tangentRMS_error p q U L flat M hq hU hL bound)

end
end Navier.FreeSurfaceResponseCurl.GraphStress
