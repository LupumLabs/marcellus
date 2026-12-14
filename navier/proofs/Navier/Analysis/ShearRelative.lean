import Navier.Analysis.ShearAdjoint
import Navier.Analysis.ShearWeakEnergy

/-!
# Relative energy with an inexact reference

V is the form domain. Only almost-everywhere representatives must
belong to V. The traces and the final estimates live in the energy
space H. The maintained shear is included in the linear form L.
-/

namespace Navier.Shear.Nonlinear

open MeasureTheory Set Real
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V H : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- B x y z tests the ordered convection of x and y against z. -/
structure EnergyForms (V H : Type*) [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  lift : V →ₗ[ℝ] H
  L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  skew : ∀ x y z, B x y z = -B x z y

namespace EnergyForms

variable (P : EnergyForms V H)

def drift (x : V) := P.L x + P.B x x

/-- The advecting error is tested against the gradient of the reference.
There is no derivative on the competitor in the surviving convection term. -/
theorem cancellation (u w : V) (R : V →ₗ[ℝ] ℝ) :
    P.drift u u + (P.drift w + R) w - (P.drift u w + (P.drift w + R) u) =
      P.L (u - w) (u - w) + P.B (u - w) w (u - w) - R (u - w) := by
  simp only [drift, map_sub, LinearMap.sub_apply, LinearMap.add_apply]
  linarith only [P.skew u u u, P.skew u w w, P.skew u u w, P.skew w w w]

end EnergyForms

/-- The three rate functions are the two energy balances and twice
the cross pairing. Only the competitor may dissipate extra energy. -/
structure EnergyTests (P : EnergyForms V H) (v W : ℝ → H) (u w : ℝ → V)
    (R : ℝ → V →ₗ[ℝ] ℝ) (T : ℝ) : Prop where
  weak : ∀ x : H, ContinuousOn (fun s => ⟪x, v s - W s⟫_ℝ) (Icc 0 T)
  traces : ∀ᵐ s ∂volume.restrict (Icc 0 T), P.lift (u s) = v s ∧ P.lift (w s) = W s
  competitor : IntervalIntegrable (fun s => 2 * P.drift (u s) (u s)) volume 0 T
  reference : IntervalIntegrable (fun s => 2 * (P.drift (w s) + R s) (w s)) volume 0 T
  cross : IntervalIntegrable (fun s =>
    2 * (P.drift (u s) (w s) + (P.drift (w s) + R s) (u s))) volume 0 T
  balances : ∀ᵐ t ∂volume.restrict (Icc 0 T),
    ‖v t‖ ^ 2 ≤ ‖v 0‖ ^ 2 + (∫ s in (0 : ℝ)..t, 2 * P.drift (u s) (u s)) ∧
    ‖W t‖ ^ 2 = ‖W 0‖ ^ 2 + (∫ s in (0 : ℝ)..t, 2 * (P.drift (w s) + R s) (w s)) ∧
    2 * ⟪v t, W t⟫_ℝ = 2 * ⟪v 0, W 0⟫_ℝ + ∫ s in (0 : ℝ)..t,
      2 * (P.drift (u s) (w s) + (P.drift (w s) + R s) (u s))

namespace EnergyTests

variable {P : EnergyForms V H} {v W : ℝ → H} {u w : ℝ → V} {R : ℝ → V →ₗ[ℝ] ℝ}
  {T t K D : ℝ}

/-- A defect allowance D per unit time is enough on a slab of length at
most one. No derivative of the norm or strong terminal trace is needed. -/
theorem compare (tests : EnergyTests P v W u w R T) (hT : T ≤ 1) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (rate : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x : V,
      2 * (P.L x x + P.B x (w s) x - R s x) ≤ K * ‖P.lift x‖ ^ 2 + D)
    (ht : t ∈ Icc 0 T) :
    ‖v t - W t‖ ^ 2 ≤ exp (K * t) * (‖v 0 - W 0‖ ^ 2 + D) := by
  have i := ((tests.competitor.add tests.reference).sub tests.cross).sub
    (intervalIntegrable_const (c := D))
  refine weak_gronwall (e := fun s => v s - W s) hK (le_add_of_nonneg_right hD)
    tests.weak i ?_ ?_ ht
  · filter_upwards [tests.balances, ae_restrict_mem measurableSet_Icc] with s hb hs
    have sub : uIcc 0 s ⊆ uIcc 0 T := by
      rw [uIcc_of_le hs.1, uIcc_of_le (hs.1.trans hs.2)]
      exact Icc_subset_Icc_right hs.2
    have a := tests.competitor.mono_set sub
    have b := tests.reference.mono_set sub
    have c := tests.cross.mono_set sub
    rw [norm_sub_sq_real, norm_sub_sq_real, intervalIntegral.integral_sub ((a.add b).sub c)
      intervalIntegrable_const, intervalIntegral.integral_sub (a.add b) c,
      intervalIntegral.integral_add a b, intervalIntegral.integral_const, smul_eq_mul]
    linarith only [hb.1, hb.2.1, hb.2.2, mul_le_of_le_one_left hD (hs.2.trans hT)]
  · filter_upwards [rate, tests.traces] with s cost rep
    have h := cost (u s - w s)
    rw [map_sub P.lift, rep.1, rep.2, ← P.cancellation] at h
    linarith only [h]

theorem exact_reference (tests : EnergyTests P v W u w 0 T) (hT : T ≤ 1)
    (linear : ∀ x, P.L x x ≤ 5 * ‖P.lift x‖ ^ 2)
    (strain : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x, P.B x (w s) x ≤ ‖P.lift x‖ ^ 2 / 2)
    (ht : t ∈ Icc 0 T) : ‖v t - W t‖ ^ 2 ≤ exp (11 * t) * ‖v 0 - W 0‖ ^ 2 := by
  simpa using tests.compare hT (by norm_num : (0 : ℝ) ≤ 11) le_rfl (by
    filter_upwards [strain] with s hs
    intro x
    simp only [Pi.zero_apply, LinearMap.zero_apply]
    linarith only [linear x, hs x]) ht

/-- The residual may be specified in the dual of the form domain.
Here it is bounded in the energy norm by D. -/
theorem forced (tests : EnergyTests P v W u w R T) (hT : T ≤ 1)
    (linear : ∀ x, P.L x x ≤ 5 * ‖P.lift x‖ ^ 2)
    (strain : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x, P.B x (w s) x ≤ ‖P.lift x‖ ^ 2 / 2)
    (force : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x, |R s x| ≤ D * ‖P.lift x‖)
    (ht : t ∈ Icc 0 T) :
    ‖v t - W t‖ ^ 2 ≤ exp (12 * t) * (‖v 0 - W 0‖ ^ 2 + D ^ 2) := by
  refine tests.compare hT (by norm_num) (sq_nonneg D) ?_ ht
  filter_upwards [strain, force] with s hs hr
  intro x
  linarith only [linear x, hs x, (abs_le.mp (hr x)).1, sq_nonneg (‖P.lift x‖ - D)]

/-- Close the energy field of the existing comparison interface. -/
theorem adjoint {ψ : ℝ → H} {g : ℝ → ℝ} {A : ℝ → H} {B : ℝ → H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
    (tests : EnergyTests P v W u w 0 T) (hT : T ≤ 1)
    (linear : ∀ x, P.L x x ≤ 5 * ‖P.lift x‖ ^ 2)
    (strain : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x, P.B x (w s) x ≤ ‖P.lift x‖ ^ 2 / 2)
    (dual : AdjointTesting v W ψ A B T)
    (grad : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ g s ∧
      ∀ a b : H, |B s a b| ≤ g s * ‖a‖ * ‖b‖) :
    AdjointComparison v W ψ T g (fun s => exp (11 * s)) := by
  refine ⟨⟨A, B, dual, grad⟩, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact tests.exact_reference hT linear strain hs

end EnergyTests

/-- Residual of εf + ε²g, for f' = Lf and g' = Lg + B(f,f). -/
def EnergyForms.jetResidual (P : EnergyForms V H) (f g : V) (ε : ℝ) :=
  -(ε^3) • (P.B f g + P.B g f + ε • P.B g g)

variable {P : EnergyForms V H} {u f g : ℝ → V} {v W : ℝ → H}
  {ε T D t : ℝ} {k h z : H}

theorem EnergyForms.jet_identity (P : EnergyForms V H) (f g : V) (ε : ℝ) :
    P.drift (ε • f + ε^2 • g) + P.jetResidual f g ε =
      ε • P.L f + ε^2 • (P.L g + P.B f f) := by
  ext x
  simp only [drift, jetResidual, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  ring

/-- A single uniform bound for the three finite interactions suffices.
The mixed products are ordered and carry no extra factor two. -/
theorem EnergyTests.jet_bound
    (tests : EnergyTests P v W u (fun s => ε • f s + ε^2 • g s)
      (fun s => P.jetResidual (f s) (g s) ε) T)
    (hT : T ≤ 1) (hε : ε ∈ Icc (0 : ℝ) 1) (hD : 0 ≤ D)
    (linear : ∀ x, P.L x x ≤ 5 * ‖P.lift x‖ ^ 2)
    (strain : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x,
      P.B x (ε • f s + ε^2 • g s) x ≤ ‖P.lift x‖ ^ 2 / 2)
    (size : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x,
      |P.B (f s) (g s) x| + |P.B (g s) (f s) x| + |P.B (g s) (g s) x| ≤ D * ‖P.lift x‖)
    (init : v 0 = ε • k) (seed : W 0 = ε • h + ε^2 • z)
    (ht : t ∈ Icc 0 T) :
    ‖v t - W t‖ ≤ exp 6 * ε * ‖k - (h + ε • z)‖ + exp 6 * D * ε^3 := by
  have ep := hε.1
  have r := tests.forced (D := ε^3 * D) hT linear strain (by
    filter_upwards [size] with s hs
    intro x
    simp only [EnergyForms.jetResidual, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
      abs_mul, abs_neg, abs_of_nonneg (pow_nonneg ep 3), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg ep 3)
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg ep]
    exact (add_le_add (abs_add_le _ _) (mul_le_of_le_one_left (abs_nonneg _) hε.2)).trans
      (hs x)) ht
  rw [init, seed, sq ε, ← smul_smul, ← smul_add, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg ep] at r
  have hx : exp (12 * t) ≤ exp 6 ^ 2 := by
    rw [sq, ← exp_add]
    exact exp_le_exp.mpr (by linarith [ht.2])
  apply le_of_sq_le_sq _ (by positivity)
  refine r.trans ((mul_le_mul_of_nonneg_right hx (by positivity)).trans ?_)
  linarith only [show 0 ≤ exp 6 ^ 2 * D * ‖k - (h + ε • z)‖ * ε^4 by positivity]

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.EnergyForms.cancellation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.EnergyForms.cancellation

/-- info: 'Navier.Shear.Nonlinear.EnergyTests.adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.EnergyTests.adjoint

/-- info: 'Navier.Shear.Nonlinear.EnergyForms.jet_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.EnergyForms.jet_identity

/-- info: 'Navier.Shear.Nonlinear.EnergyTests.jet_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.EnergyTests.jet_bound
