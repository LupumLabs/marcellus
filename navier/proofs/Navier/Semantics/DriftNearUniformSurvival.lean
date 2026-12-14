import Navier.Semantics.DriftDepthMonotoneMaximum
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Smooth cumulative comparison and survival bounds in normalized depth.
The surface forcing is the flux in the cumulative equation. -/

namespace Navier.Semantics.DriftNearUniformSurvival

open Set
open DriftDepthMonotone (slab_nonpos_mixed)

set_option autoImplicit false

noncomputable section

/-- A from-rest cumulative subsolution on the unit slab. The time derivative
at the final time and the depth derivative at the bed are one-sided. -/
structure SmoothCumulativeSubsolution (T : ℝ) (W Wt Wx Wxx : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ) (a : ℝ → ℝ → ℝ) : Prop where
  continuous : ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2) (Icc 0 T ×ˢ Icc 0 1)
  initial : ∀ x ∈ Icc 0 1, W 0 x = 0
  surface : ∀ t ∈ Icc 0 T, W t 0 = 0
  bed : ∀ t ∈ Ioc 0 T, HasDerivWithinAt (W t) 0 (Icc 0 1) 1
  timeDeriv : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 1, HasDerivWithinAt (fun s => W s x) (Wt t x) (Icc 0 t) t
  depthDeriv : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 1, HasDerivAt (W t) (Wx t x) x
  depthSecond : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 1, HasDerivAt (Wx t) (Wxx t x) x
  interior : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 1, Wt t x ≤ f t + a t x * Wxx t x

private def parabola (x : ℝ) : ℝ := x - x^2 / 2

private theorem parabola_nonneg {x : ℝ} (inside : x ∈ Icc 0 1) : 0 ≤ parabola x := by
  rw [parabola, show x - x^2 / 2 = x * (1 - x/2) by ring]
  exact mul_nonneg inside.1 (by linarith only [inside.2])

private theorem parabola_derivative (x : ℝ) : HasDerivAt parabola (1-x) x := by
  exact (((hasDerivAt_id' x).fun_sub (((hasDerivAt_id' x).pow 2).div_const 2)).congr_deriv (by ring))

/-- The quadratic mixed-boundary barrier for an upper envelope of the
original normalized flux. Only a positive lower bound on diffusivity enters. -/
theorem cumulative_le_flux_envelope {T κ : ℝ} {W Wt Wx Wxx a : ℝ → ℝ → ℝ} {f F F' : ℝ → ℝ}
    (profile : SmoothCumulativeSubsolution T W Wt Wx Wxx f a)
    (positive : 0 < κ) (elliptic : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 1, κ ≤ a t x)
    (fluxContinuous : ContinuousOn F (Icc 0 T)) (fluxRising : MonotoneOn F (Icc 0 T))
    (fluxNonnegative : ∀ t ∈ Icc 0 T, 0 ≤ F t)
    (fluxDeriv : ∀ t ∈ Ioc 0 T, HasDerivWithinAt F (F' t) (Icc 0 t) t)
    (dominates : ∀ t ∈ Ioc 0 T, f t ≤ F t) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 1, W t x ≤ (F t / κ) * (x-x^2/2) := by
  intro time htime depth hdepth
  have horizon : 0 ≤ T := htime.1.trans htime.2
  let D (t x : ℝ) := W t x - (F t / κ) * parabola x
  let Dt (t x : ℝ) := Wt t x - (F' t / κ) * parabola x
  let Dx (t x : ℝ) := Wx t x - (F t / κ) * (1-x)
  let Dxx (t x : ℝ) := Wxx t x + F t / κ
  have shapeContinuous : Continuous parabola := continuous_id.sub ((continuous_id.pow 2).div_const 2)
  have barrierContinuous : ContinuousOn (fun p : ℝ × ℝ => (F p.1 / κ) * parabola p.2)
      (Icc 0 T ×ˢ Icc 0 1) :=
    ((fluxContinuous.comp continuous_fst.continuousOn fun _ hp => hp.1).div_const κ).mul
      (shapeContinuous.comp continuous_snd).continuousOn
  have cont : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (Icc 0 T ×ˢ Icc 0 1) :=
    profile.continuous.sub barrierContinuous
  have initial (x : ℝ) (hx : x ∈ Icc 0 1) : D 0 x ≤ 0 := by
    simp only [D, profile.initial x hx, zero_sub, neg_nonpos]
    exact mul_nonneg (div_nonneg (fluxNonnegative _ ⟨le_rfl,horizon⟩) positive.le) (parabola_nonneg hx)
  have surface (t : ℝ) (ht : t ∈ Icc 0 T) : D t 0 ≤ 0 := by
    simp [D, parabola, profile.surface t ht]
  have bed (t : ℝ) (ht : t ∈ Ioc 0 T) : ∃ d ≤ 0, HasDerivWithinAt (D t) d (Icc 0 1) 1 := by
    refine ⟨0,le_rfl,?_⟩
    simpa only [D,sub_self,mul_zero] using
      (profile.bed t ht).fun_sub (((parabola_derivative 1).const_mul (F t / κ)).hasDerivWithinAt)
  have dt (t : ℝ) (ht : t ∈ Ioc 0 T) (x : ℝ) (hx : x ∈ Ioo 0 1) :
      HasDerivWithinAt (fun s => D s x) (Dt t x) (Icc 0 t) t :=
    (profile.timeDeriv t ht x hx).fun_sub (((fluxDeriv t ht).div_const κ).mul_const (parabola x))
  have dx (t : ℝ) (ht : t ∈ Ioc 0 T) (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt (D t) (Dx t x) x :=
    (profile.depthDeriv t ht x hx).fun_sub ((parabola_derivative x).const_mul (F t / κ))
  have dxx (t : ℝ) (ht : t ∈ Ioc 0 T) (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt (Dx t) (Dxx t x) x := by
    refine ((profile.depthSecond t ht x hx).fun_sub
      (((hasDerivAt_id' x).const_sub 1).const_mul (F t / κ))).congr_deriv ?_
    simp [Dxx]
  have interior (t : ℝ) (ht : t ∈ Ioc 0 T) (x : ℝ) (hx : x ∈ Ioo 0 1) :
      0 ≤ a t x ∧ Dt t x ≤ a t x * Dxx t x := by
    have aLower := elliptic t ht x hx
    have risingHere := fluxRising.mono (Icc_subset_Icc_right ht.2)
    have rate : 0 ≤ F' t := by
      rw [← (fluxDeriv t ht).derivWithin (uniqueDiffOn_Icc ht.1 _ ⟨ht.1.le,le_rfl⟩)]
      exact risingHere.derivWithin_nonneg
    have penalty : 0 ≤ (F' t / κ) * parabola x :=
      mul_nonneg (div_nonneg rate positive.le) (parabola_nonneg (Ioo_subset_Icc_self hx))
    have factor : 0 ≤ F t / κ := div_nonneg (fluxNonnegative _ ⟨ht.1.le,ht.2⟩) positive.le
    have slot : f t ≤ a t x * (F t / κ) := by
      calc
        f t ≤ F t := dominates t ht
        _ = κ * (F t / κ) := by field_simp
        _ ≤ a t x * (F t / κ) := mul_le_mul_of_nonneg_right aLower factor
    refine ⟨positive.le.trans aLower,?_⟩
    dsimp only [Dt,Dxx]
    rw [mul_add]
    linarith only [profile.interior t ht x hx,penalty,slot]
  exact sub_nonpos.mp (slab_nonpos_mixed zero_lt_one cont initial surface bed dt dx dxx interior
    time htime depth hdepth)

/-- At the absorbing bed the same profile's surviving integral is bounded
at every time in the original closed prefix. -/
theorem survival_le_flux_envelope {T κ : ℝ} {W Wt Wx Wxx a : ℝ → ℝ → ℝ} {f F F' : ℝ → ℝ}
    (profile : SmoothCumulativeSubsolution T W Wt Wx Wxx f a)
    (positive : 0 < κ) (elliptic : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 1, κ ≤ a t x)
    (fluxContinuous : ContinuousOn F (Icc 0 T)) (fluxRising : MonotoneOn F (Icc 0 T))
    (fluxNonnegative : ∀ t ∈ Icc 0 T, 0 ≤ F t)
    (fluxDeriv : ∀ t ∈ Ioc 0 T, HasDerivWithinAt F (F' t) (Icc 0 t) t)
    (dominates : ∀ t ∈ Ioc 0 T, f t ≤ F t) :
    ∀ t ∈ Icc 0 T, W t 1 ≤ F t / (2 * κ) := by
  intro t ht
  have atBed := cumulative_le_flux_envelope profile positive elliptic fluxContinuous fluxRising
    fluxNonnegative fluxDeriv dominates t ht 1 ⟨zero_le_one,le_rfl⟩
  convert atBed using 1
  ring

/-- An original zero-start affine normalized flux with terminal value `last`
supplies its own nondecreasing envelope. -/
theorem rising_ramp_survival_le {T κ last : ℝ} {W Wt Wx Wxx a : ℝ → ℝ → ℝ}
    (profile : SmoothCumulativeSubsolution T W Wt Wx Wxx (fun t => last * t / T) a)
    (horizon : 0 < T) (terminalFlux : 0 ≤ last)
    (positive : 0 < κ) (elliptic : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 1, κ ≤ a t x) :
    ∀ t ∈ Icc 0 T, W t 1 ≤ last * t / (2 * κ * T) := by
  have continued : ContinuousOn (fun t : ℝ => last * t / T) (Icc 0 T) :=
    ((continuous_id.const_mul last).div_const T).continuousOn
  have rising : MonotoneOn (fun t : ℝ => last * t / T) (Icc 0 T) :=
    fun _ _ _ _ order => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left order terminalFlux) horizon.le
  have nonneg (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ last * t / T :=
    div_nonneg (mul_nonneg terminalFlux ht.1) horizon.le
  have derivative (t : ℝ) (_ : t ∈ Ioc 0 T) :
      HasDerivWithinAt (fun s : ℝ => last * s / T) (last / T) (Icc 0 t) t := by
    simpa only [mul_one,id_eq] using (((hasDerivWithinAt_id t (Icc 0 t)).const_mul last).div_const T)
  intro t ht
  convert survival_le_flux_envelope profile positive elliptic continued rising nonneg derivative
    (fun _ _ => le_rfl) t ht using 1
  ring

end
end Navier.Semantics.DriftNearUniformSurvival

/-- info: 'Navier.Semantics.DriftNearUniformSurvival.cumulative_le_flux_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformSurvival.cumulative_le_flux_envelope

/-- info: 'Navier.Semantics.DriftNearUniformSurvival.survival_le_flux_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformSurvival.survival_le_flux_envelope

/-- info: 'Navier.Semantics.DriftNearUniformSurvival.rising_ramp_survival_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformSurvival.rising_ramp_survival_le
