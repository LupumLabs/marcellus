import Navier.Analysis.ShearTangentSystem
import Navier.Analysis.ShearUniform
import Mathlib.Tactic.Module

/-!
# Amplitude derivatives of the stationary shear branch

At clock ratio one, the nonlinear terms have an explicit factor of the
amplitude. Each derivative of the adjoint is therefore available before
the corresponding forward derivative. Both second derivatives below are
unscaled. The factor of one half enters when reading the squared output.
-/

namespace Navier.Shear.Nonlinear

open Filter
open scoped ContDiff Topology InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem near_diff {f : ℝ → X} (hf : ContDiffAt ℝ ∞ f 0) :
    ∀ᶠ e in 𝓝 0, DifferentiableAt ℝ f e := by
  have h : ContDiffAt ℝ 1 f 0 :=
    hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)
  filter_upwards [h.eventually (by simp)] with e he
  exact he.differentiableAt_one

private theorem diff_twice {f : ℝ → X} (hf : ContDiffAt ℝ ∞ f 0) :
    HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
  ((hf.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt

private theorem step_deriv {f g h : ℝ → X} (hg : ContDiffAt ℝ ∞ g 0)
    (hh : ContDiffAt ℝ ∞ h 0) (heq : f =ᶠ[𝓝 0] fun e => g e + e • h e) :
    deriv f 0 = deriv g 0 + h 0 ∧
    deriv (deriv f) 0 = deriv (deriv g) 0 + (2 : ℝ) • deriv h 0 := by
  have hd : deriv f =ᶠ[𝓝 0] fun e => deriv g e + (e • deriv h e + h e) := by
    filter_upwards [heq.deriv, near_diff hg, near_diff hh] with e he hge hhe
    rw [he, (hge.hasDerivAt.fun_add ((hasDerivAt_id' e).fun_smul hhe.hasDerivAt)).deriv,
      one_smul]
  refine ⟨by simpa using hd.eq_of_nhds, ?_⟩
  have hh' := (hh.differentiableAt (by simp)).hasDerivAt
  rw [hd.deriv_eq, ((diff_twice hg).fun_add
    (((hasDerivAt_id' 0).fun_smul (diff_twice hh)).fun_add hh')).deriv]
  simp [two_smul]

private theorem bilinear_deriv (B : X →ₗ[ℝ] X →ₗ[ℝ] X) {C : ℝ}
    (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖)
    {w p : ℝ → X} (hw : ContDiffAt ℝ ∞ w 0) (hp : ContDiffAt ℝ ∞ p 0) :
    ContDiffAt ℝ ∞ (fun e => B (w e) (p e)) 0 ∧
    deriv (fun e => B (w e) (p e)) 0 = B (deriv w 0) (p 0) + B (w 0) (deriv p 0) := by
  let b := B.mkContinuous₂ C hB
  constructor
  · exact (b.contDiff.contDiffAt.comp 0 hw).clm_apply hp
  · exact ((b.hasFDerivAt.comp_hasDerivAt 0 (hw.differentiableAt (by simp)).hasDerivAt).clm_apply
      (hp.differentiableAt (by simp)).hasDerivAt).deriv

private theorem read_sq (ℓ : X →L[ℝ] ℝ) {w : ℝ → X} (hw : ContDiffAt ℝ ∞ w 0) :
    iteratedDeriv 2 (fun e => (ℓ (w e))^2) 0 / 2 =
      (ℓ (deriv w 0))^2 + ℓ (w 0) * ℓ (deriv (deriv w) 0) := by
  have hd : deriv (fun e => (ℓ (w e))^2) =ᶠ[𝓝 0] fun e => 2 * ℓ (w e) * ℓ (deriv w e) := by
    filter_upwards [near_diff hw] with e he
    simpa using! ((ℓ.hasFDerivAt.comp_hasDerivAt e he.hasDerivAt).pow 2).deriv
  have h₁ : HasDerivAt (fun e => ℓ (w e)) (ℓ (deriv w 0)) 0 :=
    ℓ.hasFDerivAt.comp_hasDerivAt 0 (hw.differentiableAt (by simp)).hasDerivAt
  have h₂ : HasDerivAt (fun e => ℓ (deriv w e)) (ℓ (deriv (deriv w) 0)) 0 :=
    ℓ.hasFDerivAt.comp_hasDerivAt 0 (diff_twice hw)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd.deriv_eq,
    ((h₁.const_mul 2).fun_mul h₂).deriv]
  ring

variable (P : Propagation X H)

/-- Second derivative of the launch along an adjoint curve with value
`x`, velocity `v` and acceleration `a`. -/
def launchCurvature (x v a : X) : X :=
  let n := ‖P.trace x‖
  let c := ⟪P.trace x, P.trace v⟫_ℝ
  let d := ⟪P.trace x, P.trace a⟫_ℝ + ⟪P.trace v, P.trace v⟫_ℝ
  n⁻¹ • P.free a - (2 * c / n^3) • P.free v + (3 * c^2 / n^5 - d / n^3) • P.free x

private theorem launchTangent_deriv {p v : ℝ → X} {a : X}
    (hp : HasDerivAt p (v 0) 0) (hv : HasDerivAt v a 0) (hn : ‖P.trace (p 0)‖ ≠ 0) :
    HasDerivAt (fun e => launchTangent P (p e) (v e))
      (launchCurvature P (p 0) (v 0) a) 0 := by
  let tr := P.trace.mkContinuous 1 (by simpa using P.trace_le)
  let fr := P.free.mkContinuous 18 P.free_le
  have ht : HasDerivAt (fun e => P.trace (p e)) (P.trace (v 0)) 0 :=
    tr.hasFDerivAt.comp_hasDerivAt 0 hp
  have ht' : HasDerivAt (fun e => P.trace (v e)) (P.trace a) 0 :=
    tr.hasFDerivAt.comp_hasDerivAt 0 hv
  have hf : HasDerivAt (fun e => P.free (p e)) (P.free (v 0)) 0 :=
    fr.hasFDerivAt.comp_hasDerivAt 0 hp
  have hf' : HasDerivAt (fun e => P.free (v e)) (P.free a) 0 :=
    fr.hasFDerivAt.comp_hasDerivAt 0 hv
  have dn := ht.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at dn
  have dc := (ht.inner ℝ ht').div (dn.pow 3) (pow_ne_zero 3 hn)
  have h := ((dn.inv hn).fun_smul hf').fun_sub (dc.fun_smul hf)
  simp only [Pi.inv_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat] at h
  unfold launchCurvature launchTangent
  dsimp
  convert h using 1
  match_scalars <;> field_simp <;> ring

private theorem launch_jet {p : ℝ → X} (hp : ContDiffAt ℝ ∞ p 0) (h0 : p 0 = P.p) :
    ContDiffAt ℝ ∞ (fun e => P.launch (p e)) 0 ∧
    deriv (fun e => P.launch (p e)) 0 = launchTangent P P.p (deriv p 0) ∧
    deriv (deriv (fun e => P.launch (p e))) 0 =
      launchCurvature P P.p (deriv p 0) (deriv (deriv p) 0) := by
  let tr := P.trace.mkContinuous 1 (by simpa using P.trace_le)
  let fr := P.free.mkContinuous 18 P.free_le
  have hn : 1 < ‖P.trace (p 0)‖ := by rw [h0]; linarith only [P.energy]
  have hn' : ‖tr (p 0)‖ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hn)
  have hc : ContDiffAt ℝ ∞ (fun e => ‖P.trace (p e)‖) 0 :=
    (tr.contDiff.contDiffAt.comp 0 hp).norm ℝ (norm_ne_zero_iff.mp hn')
  have hd : deriv (fun e => P.launch (p e)) =ᶠ[𝓝 0] fun e =>
      launchTangent P (p e) (deriv p e) := by
    filter_upwards [near_diff hp, hc.continuousAt.eventually (lt_mem_nhds hn)] with e he ht
    exact (launch_deriv P he.hasDerivAt (le_of_lt ht)).deriv
  refine ⟨(hc.inv hn').smul (fr.contDiff.contDiffAt.comp 0 hp), ?_, ?_⟩
  · rw [hd.eq_of_nhds, h0]
  · rw [hd.deriv_eq, (launchTangent_deriv P (hp.differentiableAt (by simp)).hasDerivAt
      (diff_twice hp) hn').deriv, h0]

variable (B A : X →ₗ[ℝ] X →ₗ[ℝ] X) (L R : X →L[ℝ] X) (ℓ : X →L[ℝ] ℝ)

/-- Forward and adjoint velocities at zero amplitude. -/
def amplitudeFirst : X × X :=
  let w := P.launch P.p
  let v := A w P.p
  (launchTangent P P.p v + B w w, v)

/-- Forward and adjoint accelerations at zero amplitude. -/
def amplitudeSecond : X × X :=
  let w := P.launch P.p
  let v := amplitudeFirst P B A
  let a := (2 : ℝ) • (A v.1 P.p + A w v.2)
  (launchCurvature P P.p v.2 a + (2 : ℝ) • (B v.1 w + B w v.1), a)

/-- The quadratic coefficient of the normalized squared observation. -/
def amplitudeCoeff : ℝ :=
  (ℓ (amplitudeFirst P B A).1)^2 + ℓ (P.launch P.p) * ℓ (amplitudeSecond P B A).1

variable (hB : ∀ x y, ‖B x y‖ ≤ 18 * ‖x‖ * ‖y‖)
  (hA : ∀ x y, ‖A x y‖ ≤ 36 * ‖x‖ * ‖y‖)
  {z : ℝ → X × X} (hz : ContDiffAt ℝ ∞ z 0)
  (hfix : ∀ᶠ e in 𝓝 0, clockStep P B A L R (1, e) (z e) = z e)

include hB hA hz hfix

/-- The zero-amplitude jet does not depend on the choice of local branch. -/
theorem amplitude_jet :
    let w := fun e => (z e).1
    let p := fun e => (z e).2
    z 0 = (P.launch P.p, P.p) ∧
    (deriv w 0, deriv p 0) = amplitudeFirst P B A ∧
    (deriv (deriv w) 0, deriv (deriv p) 0) = amplitudeSecond P B A := by
  intro w p
  have heq : ∀ᶠ e in 𝓝 0, w e = P.launch (p e) + e • B (w e) (w e) ∧
      p e = P.p + e • A (w e) (p e) := by
    filter_upwards [hfix] with e he
    simpa [clockStep, Prod.ext_iff, w, p] using he.symm
  have hp0 : p 0 = P.p := by simpa using heq.self_of_nhds.2
  have hw0 : w 0 = P.launch P.p := by simpa [hp0] using heq.self_of_nhds.1
  obtain ⟨ha, da⟩ := bilinear_deriv A hA hz.fst hz.snd
  obtain ⟨hb, db⟩ := bilinear_deriv B hB hz.fst hz.fst
  obtain ⟨hl, dl, ddl⟩ := launch_jet P hz.snd hp0
  obtain ⟨dp, ddp⟩ := step_deriv (f := p) (g := fun _ => P.p) contDiffAt_const ha
    (heq.mono fun _ he => he.2)
  obtain ⟨dw, ddw⟩ := step_deriv (f := w) hl hb (heq.mono fun _ he => he.1)
  have hp1 : deriv p 0 = (amplitudeFirst P B A).2 := by
    rw [dp]
    change deriv (fun _ : ℝ => P.p) 0 + A (w 0) (p 0) = _
    simp [hp0, hw0, amplitudeFirst]
  have hw1 : deriv w 0 = (amplitudeFirst P B A).1 := by
    rw [dw, dl]
    change launchTangent P P.p (deriv p 0) + B (w 0) (w 0) = _
    rw [hp1, hw0]
    rfl
  have hp2 : deriv (deriv p) 0 = (amplitudeSecond P B A).2 := by
    rw [ddp, da]
    change deriv (deriv (fun _ : ℝ => P.p)) 0 +
      (2 : ℝ) • (A (deriv w 0) (p 0) + A (w 0) (deriv p 0)) = _
    simp [hp0, hw0, hp1, hw1, amplitudeSecond]
  refine ⟨Prod.ext hw0 hp0, Prod.ext hw1 hp1, Prod.ext ?_ hp2⟩
  change deriv (deriv w) 0 = _
  rw [ddw, ddl, db]
  change launchCurvature P P.p (deriv p 0) (deriv (deriv p) 0) +
    (2 : ℝ) • (B (deriv w 0) (w 0) + B (w 0) (deriv w 0)) = _
  rw [hp2, hw1, hw0, hp1]
  rfl

theorem amplitudeCoeff_eq :
    iteratedDeriv 2 (fun e => (ℓ (z e).1)^2) 0 / 2 = amplitudeCoeff P B A ℓ := by
  obtain ⟨h₀, h₁, h₂⟩ := amplitude_jet P B A L R hB hA hz hfix
  rw [read_sq ℓ hz.fst, h₀, (Prod.mk.inj h₁).1, (Prod.mk.inj h₂).1]
  rfl

theorem shearCoeff_eq_amplitudeCoeff {F : ℝ × ℝ → ℝ} {t : ℝ}
    (hread : ∀ᶠ e in 𝓝 0, F (t, e) = (ℓ (z e).1)^2) :
    shearCoeff F t = amplitudeCoeff P B A ℓ := by
  unfold shearCoeff
  rw [EventuallyEq.iteratedDeriv_eq 2 (show (fun e => F (t, e)) =ᶠ[𝓝 0]
    (fun e => (ℓ (z e).1)^2) from hread)]
  exact amplitudeCoeff_eq P B A L R ℓ hB hA hz hfix

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.amplitude_jet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.amplitude_jet

/-- info: 'Navier.Shear.Nonlinear.amplitudeCoeff_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.amplitudeCoeff_eq

/-- info: 'Navier.Shear.Nonlinear.shearCoeff_eq_amplitudeCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.shearCoeff_eq_amplitudeCoeff
