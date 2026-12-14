import Navier.Analysis.ShearImplicit

/-!
# Time derivative of the rescaled stationary system

The clock ratio is `t / T` and the signed amplitude stays fixed.
Normalization differentiates in the energy space of initial traces.
-/

namespace Navier.Shear.Nonlinear

open Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false
noncomputable section

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem inv_norm_deriv {x : ℝ → H} {v : H} {T : ℝ}
    (hd : HasDerivAt x v T) (ht : 1 ≤ ‖x T‖) :
    HasDerivAt (fun t => ‖x t‖⁻¹) (-(⟪x T, v⟫_ℝ / ‖x T‖ ^ 3)) T := by
  have hn : ‖x T‖ ≠ 0 := by linarith
  have hs := hd.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hs
  rw [show -(⟪x T, v⟫_ℝ / ‖x T‖ ^ 3) = -(2 * ⟪x T, v⟫_ℝ / (2 * ‖x T‖)) / ‖x T‖ ^ 2 by
    field_simp]
  exact hs.inv hn

variable (P : Propagation X H)

/-- Variation of the free evolution launched from a unit trace. -/
def launchTangent (x v : X) : X :=
  ‖P.trace x‖⁻¹ • P.free v - (⟪P.trace x, P.trace v⟫_ℝ / ‖P.trace x‖ ^ 3) • P.free x

theorem launch_deriv {x : ℝ → X} {v : X} {T : ℝ}
    (hd : HasDerivAt x v T) (ht : 1 ≤ ‖P.trace (x T)‖) :
    HasDerivAt (fun t => P.launch (x t)) (launchTangent P (x T) v) T := by
  have tr : HasDerivAt (fun t => P.trace (x t)) (P.trace v) T :=
    (P.trace.mkContinuous 1 (by simpa using P.trace_le)).hasFDerivAt.comp_hasDerivAt T hd
  have fr : HasDerivAt (fun t => P.free (x t)) (P.free v) T :=
    (P.free.mkContinuous 18 P.free_le).hasFDerivAt.comp_hasDerivAt T hd
  have h := (inv_norm_deriv tr ht).smul fr
  rw [neg_smul, ← sub_eq_add_neg] at h
  exact h

theorem launchTangent_orthogonal {x : X} (ht : 1 ≤ ‖P.trace x‖) (v : X) :
    ⟪P.trace x, P.trace (launchTangent P x v)⟫_ℝ = 0 := by
  have hn : ‖P.trace x‖ ≠ 0 := by linarith
  rw [launchTangent, map_sub, map_smul, map_smul, P.initial, P.initial,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem observable_sq_deriv (ℓ : X →L[ℝ] ℝ) {T : ℝ} {z : ℝ → X × X} {v : X × X}
    (hd : HasDerivAt z v T) :
    HasDerivAt (fun t => (ℓ (z t).1)^2) (2 * ℓ (z T).1 * ℓ v.1) T := by
  have h : HasDerivAt (fun t => ℓ (z t).1) (ℓ v.1) T :=
    (ℓ.comp (.fst ℝ X X)).hasFDerivAt.comp_hasDerivAt T hd
  simpa using! h.pow 2

variable (B A : X →ₗ[ℝ] X →ₗ[ℝ] X) (L R : X →L[ℝ] X)

/-- Both tangent equations and the absence of radial variation at launch. -/
structure ClockTangent (T ε : ℝ) (x v : X × X) : Prop where
  forward : v.1 = launchTangent P x.2 v.2 + T⁻¹ • L x.1 +
    ((T⁻¹ * ε) • B x.1 x.1 + ε • (B v.1 x.1 + B x.1 v.1))
  backward : v.2 = T⁻¹ • R x.2 +
    ((T⁻¹ * ε) • A x.1 x.2 + ε • (A v.1 x.2 + A x.1 v.2))
  radial : ⟪P.trace x.2, P.trace (launchTangent P x.2 v.2)⟫_ℝ = 0

private theorem linear_deriv {T : ℝ} (hT : 0 < T) {x : ℝ → X} {v : X}
    (hx : HasDerivAt x v T) :
    HasDerivAt (fun t => (t / T - 1) • L (x t)) (T⁻¹ • L (x T)) T := by
  have hd := (((hasDerivAt_id' T).div_const T).sub_const 1).smul
    (L.hasFDerivAt.comp_hasDerivAt T hx)
  simpa only [div_self hT.ne', sub_self, zero_smul, zero_add, one_div] using! hd

private theorem bilinear_deriv {c : ℝ}
    (hB : ∀ x y, ‖B x y‖ ≤ c * ‖x‖ * ‖y‖) {T : ℝ} (hT : 0 < T) (ε : ℝ)
    {x y : ℝ → X} {v w : X} (hx : HasDerivAt x v T) (hy : HasDerivAt y w T) :
    HasDerivAt (fun t => (t / T * ε) • B (x t) (y t))
      ((T⁻¹ * ε) • B (x T) (y T) + ε • (B v (y T) + B (x T) w)) T := by
  have h : HasDerivAt (fun t => B (x t) (y t)) (B v (y T) + B (x T) w) T :=
    ((B.mkContinuous₂ c hB).hasFDerivAt.comp_hasDerivAt T hx).clm_apply hy
  have hd := (((hasDerivAt_id' T).div_const T).mul_const ε).smul h
  rw [add_comm] at hd
  simpa only [div_self hT.ne', one_mul, one_div] using! hd

theorem clockTangent
    (hB : ∀ x y, ‖B x y‖ ≤ 18 * ‖x‖ * ‖y‖)
    (hA : ∀ x y, ‖A x y‖ ≤ 36 * ‖x‖ * ‖y‖)
    {T ε : ℝ} {z : ℝ → X × X} {v : X × X}
    (hT : 0 < T) (hd : HasDerivAt z v T) (ht : 1 ≤ ‖P.trace (z T).2‖)
    (hs : ∀ᶠ t in 𝓝 T, clockStep P B A L R (t / T, ε) (z t) = z t) :
    ClockTangent P B A L R T ε (z T) v := by
  have hw : HasDerivAt (fun t => (z t).1) v.1 T :=
    (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt T hd
  have hp : HasDerivAt (fun t => (z t).2) v.2 T :=
    (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivAt T hd
  have hf := ((launch_deriv P hp ht).add (linear_deriv L hT hw)).add
    (bilinear_deriv B hB hT ε hw hw)
  have hb := ((linear_deriv R hT hp).const_add P.p).add
    (bilinear_deriv A hA hT ε hw hp)
  have eq := hd.unique ((hf.prodMk hb).congr_of_eventuallyEq (hs.mono fun _ h => h.symm))
  exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq, launchTangent_orthogonal P ht v.2⟩

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.launch_deriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.launch_deriv

/-- info: 'Navier.Shear.Nonlinear.observable_sq_deriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.observable_sq_deriv

/-- info: 'Navier.Shear.Nonlinear.clockTangent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.clockTangent
