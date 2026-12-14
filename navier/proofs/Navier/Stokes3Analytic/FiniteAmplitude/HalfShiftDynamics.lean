import Navier.Stokes3Analytic.FiniteAmplitude.EnergyDynamics

/-! Orthogonal parity projections and the splitting of a full real quadratic evolution. -/

namespace Navier.Stokes3Analytic.FiniteAmplitude

open Filter MeasureTheory Set
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The action of a half-period translation on the real energy space. -/
structure HalfShift (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  translate : H →ₗᵢ[ℝ] H
  involutive : Function.Involutive translate

namespace HalfShift

variable (J : HalfShift H)

/-- Projection onto the −1 eigenspace of the translation. -/
def odd (v : H) : H := (1 / 2 : ℝ) • (v - J.translate v)

/-- Projection onto the +1 eigenspace of the translation. -/
def even (v : H) : H := (1 / 2 : ℝ) • (v + J.translate v)

theorem translate_odd (v : H) : J.translate (J.odd v) = -J.odd v := by
  simp only [odd, map_smul, map_sub, J.involutive v]
  module

theorem translate_even (v : H) : J.translate (J.even v) = J.even v := by
  simp only [even, map_smul, map_add, J.involutive v, add_comm]

theorem odd_add_even (v : H) : J.odd v + J.even v = v := by
  unfold odd even
  module

theorem odd_of_odd {v : H} (hv : J.translate v = -v) : J.odd v = v := by
  rw [odd, hv]
  module

theorem odd_of_even {v : H} (hv : J.translate v = v) : J.odd v = 0 := by
  simp [odd, hv]

theorem even_of_even {v : H} (hv : J.translate v = v) : J.even v = v := by
  rw [even, hv]
  module

theorem even_of_odd {v : H} (hv : J.translate v = -v) : J.even v = 0 := by
  simp [even, hv]

theorem odd_idempotent (v : H) : J.odd (J.odd v) = J.odd v :=
  J.odd_of_odd (J.translate_odd v)

theorem even_idempotent (v : H) : J.even (J.even v) = J.even v :=
  J.even_of_even (J.translate_even v)

theorem orthogonal (v w : H) : ⟪J.odd v, J.even w⟫_ℝ = 0 := by
  have h := J.translate.inner_map_map (J.odd v) (J.even w)
  rw [J.translate_odd, J.translate_even, inner_neg_left] at h
  linarith only [h]

theorem norm_sq_decomposition (v : H) : ‖v‖ ^ 2 = ‖J.odd v‖ ^ 2 + ‖J.even v‖ ^ 2 := by
  conv_lhs => rw [← J.odd_add_even v]
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real (J.orthogonal v v)

private theorem translate_ac {v : ℝ → H} {T : ℝ} (hv : AbsolutelyContinuousOnInterval v 0 T) :
    AbsolutelyContinuousOnInterval (fun t => J.translate (v t)) 0 T := by
  simpa only [AbsolutelyContinuousOnInterval, J.translate.isometry.dist_eq] using hv

theorem odd_ac {v : ℝ → H} {T : ℝ} (hv : AbsolutelyContinuousOnInterval v 0 T) :
    AbsolutelyContinuousOnInterval (fun t => J.odd (v t)) 0 T :=
  (hv.fun_sub (J.translate_ac hv)).const_smul (1 / 2 : ℝ)

theorem even_ac {v : ℝ → H} {T : ℝ} (hv : AbsolutelyContinuousOnInterval v 0 T) :
    AbsolutelyContinuousOnInterval (fun t => J.even (v t)) 0 T :=
  (hv.fun_add (J.translate_ac hv)).const_smul (1 / 2 : ℝ)

end HalfShift

variable {nu S : ℝ} {forms : EnergyForms H nu S} {J : HalfShift H}

/-- Equivariance of the full operators. The lifted translation preserves the operator domain,
which need not be closed in the energy norm. -/
structure HalfShiftEquivariance (J : HalfShift H) (forms : EnergyForms H nu S) where
  onDomain : forms.domain →ₗ[ℝ] forms.domain
  coe_translate : ∀ v : forms.domain, (onDomain v : H) = J.translate (v : H)
  linear_translate : ∀ v : forms.domain, J.translate (forms.linear v) = forms.linear (onDomain v)
  advection_translate : ∀ v w : forms.domain,
    J.translate (forms.advection v w) = forms.advection (onDomain v) (onDomain w)

namespace HalfShiftEquivariance

variable (G : HalfShiftEquivariance J forms)

def oddDomain (v : forms.domain) : forms.domain := (1 / 2 : ℝ) • (v - G.onDomain v)

def evenDomain (v : forms.domain) : forms.domain := (1 / 2 : ℝ) • (v + G.onDomain v)

@[simp] theorem coe_oddDomain (v : forms.domain) : (G.oddDomain v : H) = J.odd (v : H) := by
  simp [oddDomain, HalfShift.odd, G.coe_translate]

@[simp] theorem coe_evenDomain (v : forms.domain) : (G.evenDomain v : H) = J.even (v : H) := by
  simp [evenDomain, HalfShift.even, G.coe_translate]

private theorem translate_oddDomain (v : forms.domain) : G.onDomain (G.oddDomain v) = -G.oddDomain v := by
  apply Subtype.ext
  simpa only [G.coe_translate, G.coe_oddDomain, Submodule.coe_neg] using J.translate_odd (v : H)

private theorem translate_evenDomain (v : forms.domain) : G.onDomain (G.evenDomain v) = G.evenDomain v := by
  apply Subtype.ext
  simpa only [G.coe_translate, G.coe_evenDomain] using J.translate_even (v : H)

/-- Projecting the full vector field retains exactly the mixed terms in the odd equation and
exactly the two self-interactions in the even equation. -/
theorem split_rhs (v : forms.domain) :
    let p := G.oddDomain v
    let q := G.evenDomain v
    let rhs := forms.linear v + forms.advection v v
    J.odd rhs = forms.linear p + forms.advection p q + forms.advection q p ∧
    J.even rhs = forms.linear q + forms.advection p p + forms.advection q q := by
  let p := G.oddDomain v
  let q := G.evenDomain v
  let oddRhs := forms.linear p + forms.advection p q + forms.advection q p
  let evenRhs := forms.linear q + forms.advection p p + forms.advection q q
  change J.odd _ = oddRhs ∧ J.even _ = evenRhs
  have sum : p + q = v := by
    apply Subtype.ext
    simpa [p, q] using J.odd_add_even (v : H)
  have split : forms.linear v + forms.advection v v = oddRhs + evenRhs := by
    conv_lhs => rw [← sum]
    simp only [oddRhs, evenRhs, map_add, LinearMap.add_apply]
    abel
  have translateOdd : J.translate oddRhs = -oddRhs := by
    simp only [oddRhs, map_add, G.linear_translate, G.advection_translate, p, q,
      G.translate_oddDomain, G.translate_evenDomain, map_neg, LinearMap.neg_apply]
    abel
  have translateEven : J.translate evenRhs = evenRhs := by
    simp only [evenRhs, map_add, G.linear_translate, G.advection_translate, p, q,
      G.translate_oddDomain, G.translate_evenDomain, map_neg, LinearMap.neg_apply, neg_neg]
  rw [split]
  simp only [HalfShift.odd, HalfShift.even, map_add, translateOdd, translateEven]
  constructor <;> module

/-- A derivative of the full perturbation gives both projected derivatives at the same time. -/
theorem split_hasDerivAt {w : ℝ → H} {t : ℝ} (v : forms.domain)
    (hw : HasDerivAt w (forms.linear v + forms.advection v v) t) :
    let p := G.oddDomain v
    let q := G.evenDomain v
    HasDerivAt (fun s => J.odd (w s)) (forms.linear p + forms.advection p q + forms.advection q p) t ∧
    HasDerivAt (fun s => J.even (w s)) (forms.linear q + forms.advection p p + forms.advection q q) t := by
  have hJ := J.translate.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hw
  have h := G.split_rhs v
  exact ⟨((hw.fun_sub hJ).fun_const_smul (1 / 2 : ℝ)).congr_deriv h.1,
    ((hw.fun_add hJ).fun_const_smul (1 / 2 : ℝ)).congr_deriv h.2⟩

end HalfShiftEquivariance

/-- A full unforced perturbation trajectory and its linear comparison in the energy space. -/
structure FullPerturbationTrajectory (forms : EnergyForms H nu S) (T a : ℝ) (f : H)
    (w u : ℝ → H) : Prop where
  unit_initial : ‖f‖ = 1
  initial : w 0 = a • f
  linear_initial : u 0 = f
  full_ac : AbsolutelyContinuousOnInterval w 0 T
  linear_ac : AbsolutelyContinuousOnInterval u 0 T
  equations : ∀ᵐ t, t ∈ Icc 0 T →
    ∃ W U : forms.domain, (W : H) = w t ∧ (U : H) = u t ∧
      HasDerivAt w (forms.linear W + forms.advection W W) t ∧
      HasDerivAt u (forms.linear U) t

/-- The parity energy theorem accepts a full trajectory through this adapter. The spatial
supremum bound is a separate input on the projected field. -/
theorem FullPerturbationTrajectory.toParityTrajectory {D lambda T a : ℝ} {f : H} {w u : ℝ → H}
    {oddSup : ℝ → ℝ} (h : FullPerturbationTrajectory forms T a f w u)
    (G : HalfShiftEquivariance J forms) (hf : J.translate f = -f)
    (hsup_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ oddSup t)
    (hsup_growth : ∀ t ∈ Icc 0 T, oddSup t ≤ D * |a| * Real.exp (lambda * t))
    (hsup : ∀ᵐ t, t ∈ Icc 0 T → ∀ v : forms.domain, (v : H) = w t →
      forms.spatialSup (G.oddDomain v) ≤ oddSup t) :
    ParityTrajectory forms D lambda T a f (fun t => J.odd (w t)) (fun t => J.even (w t)) u oddSup where
  unit_initial := h.unit_initial
  odd_initial := by
    rw [h.initial]
    apply J.odd_of_odd
    simp [hf]
  even_initial := by
    rw [h.initial]
    apply J.even_of_odd
    simp [hf]
  linear_initial := h.linear_initial
  orthogonal := fun t _ => J.orthogonal (w t) (w t)
  odd_ac := J.odd_ac h.full_ac
  even_ac := J.even_ac h.full_ac
  linear_ac := h.linear_ac
  sup_nonneg := hsup_nonneg
  sup_growth := hsup_growth
  equations := by
    filter_upwards [h.equations, hsup] with t he hg ht
    obtain ⟨W, U, hW, hU, dw, du⟩ := he ht
    obtain ⟨dp, dq⟩ := G.split_hasDerivAt W dw
    exact ⟨G.oddDomain W, G.evenDomain W, U, by rw [G.coe_oddDomain, hW],
      by rw [G.coe_evenDomain, hW], hU, hg ht W hW, dp, dq, du⟩

end

end Navier.Stokes3Analytic.FiniteAmplitude
