import Navier.StepEnvelopeCapture.Axes
import Navier.StepLimit.Spectrum

/-! Combine both diffusion channels, advection, drag and driving on the
mesh of the frozen operators. -/

namespace Navier.StepEnvelopeCapture

open Aeneas Aeneas.Std Result WP NavierStepEnvelopeCapture
open Navier.StepReciprocalCapture Navier.StepLimit Navier.StaggeredCapture Navier.RK3Capture

set_option autoImplicit false
noncomputable section

/-- The three exits from `viscous_rate_scaled`. Missing scalar transport
and zero diffusivity both select the first branch. -/
inductive Diffusion (n : ℕ)
  | zero
  | active (k : Magnitude) (stencil : Fin n → Magnitude)
  | overflow (k : Magnitude)

variable {n : ℕ} {C : Type}

def Diffusion.coefficient : Diffusion n → ℝ
  | .zero => 0
  | .active k _ | .overflow k => k.value

def Diffusion.compute (h : Hints) (a : Fin n → Axis) : Diffusion n → Result Amount
  | .zero => ok .zero
  | .active k r => diffuse h a k r
  | .overflow _ => ok .overflow

theorem Diffusion.nonneg (v : Diffusion n) (m : Mesh (Fin n) C) :
    0 ≤ viscous m v.coefficient := by
  have pos : 0 ≤ v.coefficient := by
    cases v with
    | zero => exact le_rfl
    | active k _ | overflow k => exact k.nonneg
  exact Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (mul_nonneg pos (sq_nonneg _))

theorem Diffusion.spec (v : Diffusion n) (h : Hints) (m : Mesh (Fin n) C) (a : Fin n → Axis)
    (spacing : ∀ i, m.g i = 1 / (a i).spacing.value) :
    v.compute h a ⦃ b => Covers b (viscous m v.coefficient) ⦄ := by
  induction v with
  | zero => simp [compute, Covers, viscous, coefficient]
  | overflow => simp [compute, Covers]
  | active k r =>
    obtain ⟨v, run, bound⟩ := spec_imp_exists (diffuse_spec h a k r)
    rw [compute, run, spec_ok]
    exact bound.weaken (diffusion_bounds m a k r spacing).1

structure Fields (n : ℕ) where
  axes : Fin n → Axis
  speed : Fin n → Magnitude
  viscosity : Diffusion n
  diffusivity : Diffusion n

structure Driving where
  drag : Magnitude
  changeRoot : Magnitude
  flux : Magnitude

namespace Fields

variable (p : Fields n) (d : Driving) (m : Mesh (Fin n) C)

def damping : Damping :=
  ⟨viscous m p.viscosity.coefficient, viscous m p.diffusivity.coefficient, d.drag.value,
    p.viscosity.nonneg m, p.diffusivity.nonneg m, d.drag.nonneg⟩

def rates : Rates where
  damping := max (viscous m p.viscosity.coefficient + d.drag.value)
    (viscous m p.diffusivity.coefficient)
  advection := advective m (fun i => (p.speed i).value)
  change := d.changeRoot.value^2
  flux := d.flux.value
  damping_nonneg := (p.diffusivity.nonneg m).trans (le_max_right _ _)
  advection_nonneg := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (p.speed i).nonneg
  change_nonneg := sq_nonneg _
  flux_nonneg := d.flux.nonneg

def assemble (h : Hints) (drag change flux : Amount) : Result (envelope.Channels Amount) := do
  let u ← advect h p.axes p.speed
  let k ← p.diffusivity.compute h p.axes
  let v ← p.viscosity.compute h p.axes
  ok ⟨u, v, k, drag, change, flux⟩

def channels (h : Hints) : Result (envelope.Channels Amount) :=
  p.assemble h d.drag.stored d.changeRoot.stored d.flux.stored

theorem enclosed (h : Hints) (spacing : ∀ i, m.g i = 1 / (p.axes i).spacing.value) :
    p.channels d h ⦃ c => Encloses c (p.rates d m) (p.damping d m) ⦄ := by
  obtain ⟨u, run, adv⟩ := spec_imp_exists (advect_spec h p.axes p.speed)
  obtain ⟨k, spread, hk⟩ := spec_imp_exists (p.diffusivity.spec h m p.axes spacing)
  obtain ⟨v, damp, hv⟩ := spec_imp_exists (p.viscosity.spec h m p.axes spacing)
  simp only [channels, assemble, run, spread, damp, bind_tc_ok, spec_ok]
  refine ⟨le_rfl, hv, hk, d.drag.covers, ?_, ?_, d.flux.covers⟩
  · exact adv.weaken (transport_bounds m p.axes p.speed spacing).1
  · simp only [rates, Real.sqrt_sq d.changeRoot.nonneg]
    exact d.changeRoot.covers

def compute (h : Hints) : Result U64 := do
  let c ← p.channels d h
  step h c

theorem admitted (h : Hints) (spacing : ∀ i, m.g i = 1 / (p.axes i).spacing.value) :
    p.compute d h ⦃ b => ∀ dt : U64, dt.val < infinity → dt.val ≤ b.val →
      seconds dt * (p.rates d m).inverseLimit ≤ 1 ∧
      ∀ x y : ℝ,
        (InBox (viscous m p.viscosity.coefficient + d.drag.value) (p.rates d m).advection x y ∨
         InBox (viscous m p.diffusivity.coefficient) (p.rates d m).advection x y) →
          ∀ z : Mode, normSq (response (seconds dt*x) (seconds dt*y) z) ≤ normSq z ⦄ := by
  obtain ⟨c, build, bounds⟩ := spec_imp_exists (p.enclosed d m h spacing)
  obtain ⟨b, run, safe⟩ := spec_imp_exists (accepted h bounds)
  simp only [compute, build, run, bind_tc_ok, spec_ok]
  intro dt finite fits
  obtain ⟨limit, responseBound⟩ := safe dt finite fits
  refine ⟨limit, fun x y mode => ?_⟩
  obtain ⟨hx, re, im⟩ := within_limit (m := m) (fun i => (p.speed i).value)
    p.viscosity.coefficient (p.rates d m) p.diffusivity.coefficient d.drag.value x y
    le_rfl le_rfl mode
  exact responseBound x y hx re im

end Fields
end
/-- info: 'Navier.StepEnvelopeCapture.Fields.enclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fields.enclosed

/-- info: 'Navier.StepEnvelopeCapture.Fields.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fields.admitted

end Navier.StepEnvelopeCapture
