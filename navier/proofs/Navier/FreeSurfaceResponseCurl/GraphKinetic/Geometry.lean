import Navier.FreeSurfaceResponseCurl.GraphKinetic.Column
import Navier.FreeSurfaceResponseCurl.GraphStress.Law
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Cartesian power, stress and flux densities on the Eulerian column. -/

namespace Navier.FreeSurfaceResponseCurl.GraphKinetic

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceHorizontalRealization Stretching Transport
open scoped BigOperators ContDiff

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev PeriodicSlab (p : Parameters) (f : SlabScalar) : Prop :=
  ∀ z x j, f z (x + p.period • Pi.single j 1) = f z x

abbrev PeriodicVelocity (p : Parameters) (v : SlabVelocity) : Prop :=
  ∀ z x i j, v z (x + p.period • Pi.single j 1) i = v z x i

def kineticDensity (density : ℝ) (v : SlabVelocity) (z : ℝ) (x : Horizontal) : ℝ :=
  density / 2 * ∑ i, v z x i ^ 2

def kineticPowerDensity (density : ℝ) (v vdot : SlabVelocity) (z : ℝ) (x : Horizontal) : ℝ :=
  density * ∑ i, v z x i * vdot z x i

def viscousStress (p : Parameters) (v : SlabVelocity) (z : ℝ) (x : Horizontal) : GraphStress.Stress :=
  GraphStress.newtonianViscousStress p.physical.1.viscosity (cartesianGradient v z x)

/-- Stress uses the hydrostatic-subtracted dynamic pressure, in pascals. -/
def stress (p : Parameters) (v : SlabVelocity) (pressure : SlabScalar) (z : ℝ)
    (x : Horizontal) (i j : Fin 3) : ℝ :=
  viscousStress p v z x i j - if i = j then pressure z x else 0

def dissipationDensity (p : Parameters) (v : SlabVelocity) (z : ℝ) (x : Horizontal) : ℝ :=
  p.physical.1.viscosity / 2 *
    ∑ i, ∑ j, (cartesianGradient v z x i j + cartesianGradient v z x j i) ^ 2

def laplacian (v : SlabVelocity) (z : ℝ) (x : Horizontal) (i : Fin 3) : ℝ :=
  ∑ j, derivative (fun d y => cartesianGradient v d y i j) j z x

def linearBulkDensity (p : Parameters) (v vdot : SlabVelocity) (pressure : SlabScalar)
    (z : ℝ) (x : Horizontal) : ℝ :=
  ∑ i, v z x i * (p.physical.1.density * vdot z x i + derivative pressure i z x -
    p.physical.1.viscosity * laplacian v z x i)

def advectiveBulkDensity (p : Parameters) (v : SlabVelocity) (z : ℝ) (x : Horizontal) : ℝ :=
  p.physical.1.density * ∑ i, v z x i * (∑ j, v z x j * cartesianGradient v z x i j)

def stressPowerFlux (p : Parameters) (v : SlabVelocity) (pressure : SlabScalar)
    (z : ℝ) (x : Horizontal) (j : Fin 3) : ℝ :=
  ∑ i, v z x i * stress p v pressure z x i j

def viscousPowerAtTop (p : Parameters) (v : SlabVelocity) (eta : Horizontal → ℝ)
    (x : Horizontal) : ℝ :=
  ∑ i, ∑ j, v (eta x) x i * viscousStress p v (eta x) x i j * GraphFlux.graphNormal eta x j

theorem kineticDensity_smooth {v : SlabVelocity} (hv : SmoothVelocity v) (density : ℝ) :
    ContDiff ℝ ∞ (packed (kineticDensity density v)) := by
  change ContDiff ℝ ∞ (fun q : SlabPoint => density / 2 * ∑ i, (packed (fun z x => v z x i) q)^2)
  exact contDiff_const.mul (ContDiff.sum fun i _ => (hv i).pow 2)

theorem kineticPowerDensity_continuous {v vdot : SlabVelocity} (hv : SmoothVelocity v)
    (hdot : ∀ i, Continuous (packed fun z x => vdot z x i)) (density : ℝ) :
    Continuous (packed (kineticPowerDensity density v vdot)) :=
  (continuous_finsetSum _ fun i _ => (hv i).continuous.mul (hdot i)).const_mul _

theorem viscousStress_smooth (p : Parameters) {v : SlabVelocity} (hv : SmoothVelocity v)
    (i j : Fin 3) : ContDiff ℝ ∞ (packed fun z x => viscousStress p v z x i j) := by
  change ContDiff ℝ ∞ (fun q : SlabPoint => p.physical.1.viscosity *
    (packed (fun z x => cartesianGradient v z x i j) q + packed (fun z x => cartesianGradient v z x j i) q))
  exact contDiff_const.mul ((gradient_smooth hv i j).add (gradient_smooth hv j i))

theorem stress_smooth (p : Parameters) {v : SlabVelocity} {pressure : SlabScalar}
    (hv : SmoothVelocity v) (hp : ContDiff ℝ ∞ (packed pressure)) (i j : Fin 3) :
    ContDiff ℝ ∞ (packed fun z x => stress p v pressure z x i j) := by
  by_cases h : i = j
  · simp only [stress, if_pos h]
    change ContDiff ℝ ∞ (fun q : SlabPoint => packed (fun z x => viscousStress p v z x i j) q - packed pressure q)
    exact (viscousStress_smooth p hv i j).sub hp
  · simpa only [stress, if_neg h, sub_zero] using viscousStress_smooth p hv i j

theorem dissipationDensity_smooth (p : Parameters) {v : SlabVelocity} (hv : SmoothVelocity v) :
    ContDiff ℝ ∞ (packed (dissipationDensity p v)) := by
  change ContDiff ℝ ∞ (fun q : SlabPoint => p.physical.1.viscosity / 2 *
    ∑ i, ∑ j, (packed (fun z x => cartesianGradient v z x i j) q +
      packed (fun z x => cartesianGradient v z x j i) q) ^ 2)
  exact contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ((gradient_smooth hv i j).add (gradient_smooth hv j i)).pow 2)

theorem linearBulkDensity_continuous (p : Parameters) {v vdot : SlabVelocity} {pressure : SlabScalar}
    (hv : SmoothVelocity v) (hdot : ∀ i, Continuous (packed fun z x => vdot z x i))
    (hp : ContDiff ℝ ∞ (packed pressure)) :
    Continuous (packed (linearBulkDensity p v vdot pressure)) := by
  unfold packed linearBulkDensity laplacian
  apply continuous_finsetSum
  intro i _
  refine (hv i).continuous.mul (((hdot i).const_mul p.physical.1.density |>.add
    (derivative_smooth hp i).continuous).sub ?_)
  exact (continuous_finsetSum _ (fun j _ => (derivative_smooth (gradient_smooth hv i j) j).continuous)).const_mul _

theorem viscousPowerAtTop_continuous (p : Parameters) {v : SlabVelocity} {eta : Horizontal → ℝ}
    (hv : SmoothVelocity v) (heta : ContDiff ℝ ∞ eta) : Continuous (viscousPowerAtTop p v eta) := by
  have normal (j : Fin 3) : Continuous (fun x => GraphFlux.graphNormal eta x j) := by
    fin_cases j
    · exact (horizontalPartial_smooth heta 0).continuous.neg
    · exact (horizontalPartial_smooth heta 1).continuous.neg
    · exact continuous_const
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((value_continuous (hv i).continuous heta.continuous).mul
      (value_continuous (viscousStress_smooth p hv i j).continuous heta.continuous)).mul (normal j)

theorem stressPowerFlux_smooth (p : Parameters) {v : SlabVelocity} {pressure : SlabScalar}
    (hv : SmoothVelocity v) (hp : ContDiff ℝ ∞ (packed pressure)) :
    SmoothVelocity (stressPowerFlux p v pressure) := by
  intro j
  unfold packed stressPowerFlux
  apply ContDiff.sum
  intro i _
  exact (hv i).mul (stress_smooth p hv hp i j)

theorem derivative_periodic (p : Parameters) {f : SlabScalar} (periodic : PeriodicSlab p f)
    (i : Fin 3) : PeriodicSlab p (fun z x => derivative f i z x) := by
  intro z x j
  let delta : Horizontal := p.period • Pi.single j 1
  let shift := position 0 delta
  have atPosition (y : Horizontal) (r : ℝ) : position r (y + delta) = position r y + shift := by
    simp [position, shift, Prod.mk_add_mk]
  have same : (fun q : SlabPoint => packed f (q + shift)) = packed f := by
    funext q
    rcases q with ⟨⟨x₀, x₁⟩, r⟩
    have repres : ((x₀, x₁), r) = position r ![x₀, x₁] := rfl
    rw [repres, ← atPosition, packed_position, packed_position]
    exact periodic r _ j
  have h := congrArg (fun g : SlabPoint → ℝ => fderiv ℝ g (position z x)) same
  change fderiv ℝ (fun q : SlabPoint => packed f (q + shift)) (position z x) = _ at h
  rw [fderiv_comp_add_right] at h
  change derivative f i z (x + delta) = _
  simp only [derivative, coordinateDerivative, atPosition, h]

theorem gradient_periodic (p : Parameters) {v : SlabVelocity} (hv : SmoothVelocity v)
    (periodic : PeriodicVelocity p v) (i j : Fin 3) :
    PeriodicSlab p (fun z x => cartesianGradient v z x i j) := by
  simp_rw [gradient_eq_derivative v i j _ _ ((hv i).differentiable (by simp))]
  exact derivative_periodic p (fun z x k => periodic z x i k) j

theorem stressPowerFlux_periodic (p : Parameters) {v : SlabVelocity} {pressure : SlabScalar}
    (hv : SmoothVelocity v) (pv : PeriodicVelocity p v) (pp : PeriodicSlab p pressure) :
    PeriodicVelocity p (stressPowerFlux p v pressure) := by
  intro z x i j
  simp only [stressPowerFlux, stress, viscousStress, GraphStress.newtonianViscousStress]
  simp_rw [pv, gradient_periodic p hv pv _ _ z x j, pp]

private theorem derivative_mul {f g : SlabScalar} (hf : Differentiable ℝ (packed f))
    (hg : Differentiable ℝ (packed g)) (j : Fin 3) (z : ℝ) (x : Horizontal) :
    derivative (fun d y => f d y * g d y) j z x =
      f z x * derivative g j z x + g z x * derivative f j z x := by
  simp only [derivative, coordinateDerivative]
  change fderiv ℝ (fun q => packed f q * packed g q) (position z x) (axisVector j) = _
  rw [fderiv_fun_mul (hf _) (hg _)]
  simp only [add_apply, smul_apply, packed_position, smul_eq_mul]

private theorem derivative_add {f g : SlabScalar} (hf : Differentiable ℝ (packed f))
    (hg : Differentiable ℝ (packed g)) (j : Fin 3) (z : ℝ) (x : Horizontal) :
    derivative (fun d y => f d y + g d y) j z x = derivative f j z x + derivative g j z x := by
  simp only [derivative, coordinateDerivative]
  change fderiv ℝ (fun q => packed f q + packed g q) (position z x) (axisVector j) = _
  rw [fderiv_fun_add (hf _) (hg _), add_apply]

private theorem derivative_sub {f g : SlabScalar} (hf : Differentiable ℝ (packed f))
    (hg : Differentiable ℝ (packed g)) (j : Fin 3) (z : ℝ) (x : Horizontal) :
    derivative (fun d y => f d y - g d y) j z x = derivative f j z x - derivative g j z x := by
  simp only [derivative, coordinateDerivative]
  change fderiv ℝ (fun q => packed f q - packed g q) (position z x) (axisVector j) = _
  rw [fderiv_fun_sub (hf _) (hg _), sub_apply]

private theorem derivative_const_mul {f : SlabScalar} (hf : Differentiable ℝ (packed f))
    (c : ℝ) (j : Fin 3) (z : ℝ) (x : Horizontal) :
    derivative (fun d y => c * f d y) j z x = c * derivative f j z x := by
  simp only [derivative, coordinateDerivative]
  change fderiv ℝ (fun q => c * packed f q) (position z x) (axisVector j) = _
  rw [fderiv_const_mul (hf _) c, smul_apply, smul_eq_mul]

private theorem derivative_sum {ι : Type*} [Fintype ι] (f : ι → SlabScalar)
    (hf : ∀ i, Differentiable ℝ (packed (f i))) (j : Fin 3) (z : ℝ) (x : Horizontal) :
    derivative (fun d y => ∑ i, f i d y) j z x = ∑ i, derivative (f i) j z x := by
  simp only [derivative, coordinateDerivative]
  change fderiv ℝ (fun q => ∑ i, packed (f i) q) (position z x) (axisVector j) = _
  rw [fderiv_fun_sum (fun i _ => hf i _), sum_apply]

theorem derivative_const (c : ℝ) (j : Fin 3) (z : ℝ) (x : Horizontal) :
    derivative (fun _ _ => c) j z x = 0 := by
  change (fderiv ℝ (fun _ : SlabPoint => c) (position z x)) (axisVector j) = 0
  simp

private theorem coordinateDerivative_commute {f : SlabPoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (j k : Fin 3) (q : SlabPoint) :
    coordinateDerivative (coordinateDerivative f j) k q =
      coordinateDerivative (coordinateDerivative f k) j q := by
  have diff : DifferentiableAt ℝ (fderiv ℝ f) q :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) q
  have app (a b : Fin 3) : coordinateDerivative (coordinateDerivative f a) b q =
      fderiv ℝ (fderiv ℝ f) q (axisVector b) (axisVector a) := by
    unfold coordinateDerivative
    rw [fderiv_clm_apply diff (differentiableAt_const (axisVector a))]
    simp
  rw [app, app]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
    (axisVector k) (axisVector j)

private theorem gradient_mixed {v : SlabVelocity} (hv : SmoothVelocity v)
    (i j k : Fin 3) (z : ℝ) (x : Horizontal) :
    derivative (fun d y => cartesianGradient v d y i j) k z x =
      derivative (fun d y => cartesianGradient v d y i k) j z x := by
  simp_rw [gradient_eq_derivative v i _ _ _ ((hv i).differentiable (by simp))]
  simp only [derivative]
  exact coordinateDerivative_commute (hv i) j k _

/-- Incompressibility removes the transposed-gradient divergence. -/
theorem stress_divergence (p : Parameters) {v : SlabVelocity} {pressure : SlabScalar}
    (hv : SmoothVelocity v) (hp : ContDiff ℝ ∞ (packed pressure))
    (divergence : ∀ z x, ∑ j, cartesianGradient v z x j j = 0)
    (i : Fin 3) (z : ℝ) (x : Horizontal) :
    (∑ j, derivative (fun d y => stress p v pressure d y i j) j z x) =
      p.physical.1.viscosity * laplacian v z x i - derivative pressure i z x := by
  classical
  have mixedZero : (∑ j, derivative (fun d y => cartesianGradient v d y j i) j z x) = 0 := by
    simp_rw [gradient_mixed hv _ i _ z x]
    rw [← derivative_sum (fun j d y => cartesianGradient v d y j j)
      (fun j => (gradient_smooth hv j j).differentiable (by simp)),
      show (fun d y => ∑ j, cartesianGradient v d y j j) = (fun _ _ => 0) from
        funext fun d => funext (divergence d), derivative_const]
  have entry (j : Fin 3) : derivative (fun d y => stress p v pressure d y i j) j z x =
      p.physical.1.viscosity * (derivative (fun d y => cartesianGradient v d y i j) j z x +
        derivative (fun d y => cartesianGradient v d y j i) j z x) -
        if i = j then derivative pressure j z x else 0 := by
    have sum : ContDiff ℝ ∞ (packed fun d y => cartesianGradient v d y i j + cartesianGradient v d y j i) :=
      (gradient_smooth hv i j).add (gradient_smooth hv j i)
    have visc := derivative_const_mul (sum.differentiable (by simp)) p.physical.1.viscosity j z x
    rw [derivative_add ((gradient_smooth hv i j).differentiable (by simp))
      ((gradient_smooth hv j i).differentiable (by simp))] at visc
    by_cases same : i = j
    · simp only [stress, if_pos same]
      rw [derivative_sub ((viscousStress_smooth p hv i j).differentiable (by simp)) (hp.differentiable (by simp))]
      change derivative (fun d y => p.physical.1.viscosity *
        (cartesianGradient v d y i j + cartesianGradient v d y j i)) j z x - derivative pressure j z x = _
      rw [visc]
    · simpa only [stress, if_neg same, sub_zero, viscousStress, GraphStress.newtonianViscousStress] using visc
  simp_rw [entry]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, mixedZero, add_zero]
  simp [laplacian, eq_comm (a := i)]

private theorem contraction_eq_dissipation (p : Parameters) (v : SlabVelocity) (pressure : SlabScalar)
    (z : ℝ) (x : Horizontal) (divergence : ∑ j, cartesianGradient v z x j j = 0) :
    (∑ i, ∑ j, stress p v pressure z x i j * cartesianGradient v z x i j) = dissipationDensity p v z x := by
  norm_num [stress, viscousStress, GraphStress.newtonianViscousStress, dissipationDensity,
    Fin.sum_univ_three]
  simp (disch := decide) only [if_neg, sub_zero]
  have h := congrArg (fun w : ℝ => pressure z x * w) divergence
  simp only [Fin.sum_univ_three, mul_zero] at h
  linear_combination -h

/-- Local stress work satisfies the product rule with the full symmetric
strain contraction. -/
theorem stressPowerFlux_divergence (p : Parameters) {v : SlabVelocity} {pressure : SlabScalar}
    (hv : SmoothVelocity v) (hp : ContDiff ℝ ∞ (packed pressure))
    (divergence : ∀ z x, ∑ j, cartesianGradient v z x j j = 0) (z : ℝ) (x : Horizontal) :
    (∑ j, derivative (fun d y => stressPowerFlux p v pressure d y j) j z x) =
      dissipationDensity p v z x +
        ∑ i, v z x i * (p.physical.1.viscosity * laplacian v z x i - derivative pressure i z x) := by
  have entry (j : Fin 3) : derivative (fun d y => stressPowerFlux p v pressure d y j) j z x =
      ∑ i, (v z x i * derivative (fun d y => stress p v pressure d y i j) j z x +
        stress p v pressure z x i j * cartesianGradient v z x i j) := by
    unfold stressPowerFlux
    rw [derivative_sum (fun i d y => v d y i * stress p v pressure d y i j)
      (fun i => ((hv i).mul (stress_smooth p hv hp i j)).differentiable (by simp))]
    apply Finset.sum_congr rfl
    intro i _
    rw [derivative_mul ((hv i).differentiable (by simp))
      ((stress_smooth p hv hp i j).differentiable (by simp)),
      ← gradient_eq_derivative v i j z x ((hv i).differentiable (by simp))]
  simp_rw [entry]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, stress_divergence p hv hp divergence]
  rw [contraction_eq_dissipation p v pressure z x (divergence z x), add_comm]

/-- Stress work on the upward area normal separates dynamic pressure and
viscous traction at the same graph point. -/
theorem stressPowerFlux_top (p : Parameters) (v : SlabVelocity) (pressure : SlabScalar)
    (eta : Horizontal → ℝ) (x : Horizontal) :
    GraphFlux.graphFlux (stressPowerFlux p v pressure) eta x =
      -pressure (eta x) x * GraphFlux.graphFlux v eta x + viscousPowerAtTop p v eta x := by
  rw [GraphFlux.graphFlux_eq_normal_dot, GraphFlux.graphFlux_eq_normal_dot]
  simp [stressPowerFlux, stress, viscousPowerAtTop, Fin.sum_univ_three]
  ring

theorem kineticDensity_derivative {v : SlabVelocity} (hv : SmoothVelocity v)
    (density : ℝ) (j : Fin 3) (z : ℝ) (x : Horizontal) :
    derivative (kineticDensity density v) j z x =
      density * ∑ i, v z x i * cartesianGradient v z x i j := by
  unfold kineticDensity
  have squares : ContDiff ℝ ∞ (packed fun d y => ∑ i, v d y i ^ 2) :=
    ContDiff.sum (fun i _ => (hv i).pow 2)
  rw [derivative_const_mul (squares.differentiable (by simp)),
    derivative_sum (fun i d y => v d y i ^ 2) (fun i => ((hv i).pow 2).differentiable (by simp))]
  have power (i : Fin 3) : derivative (fun d y => v d y i ^ 2) j z x =
      2 * (v z x i * cartesianGradient v z x i j) := by
    rw [show (fun d y => v d y i ^ 2) = (fun d y => v d y i * v d y i) by
      simp only [pow_two], derivative_mul ((hv i).differentiable (by simp)) ((hv i).differentiable (by simp)),
      ← gradient_eq_derivative v i j z x ((hv i).differentiable (by simp))]
    ring
  simp_rw [power, ← Finset.mul_sum]
  ring

def weightedFlux (f : SlabScalar) (v : SlabVelocity) : SlabVelocity :=
  fun z x i => f z x * v z x i

/-- In a solenoidal field, scalar transport is the divergence of the
corresponding weighted volume flux. -/
theorem weightedFlux_divergence {v : SlabVelocity} {f : SlabScalar}
    (hv : SmoothVelocity v) (hf : ContDiff ℝ ∞ (packed f))
    (divergence : ∀ z x, ∑ j, cartesianGradient v z x j j = 0) (z : ℝ) (x : Horizontal) :
    (∑ j, derivative (fun d y => weightedFlux f v d y j) j z x) =
      ∑ j, v z x j * derivative f j z x := by
  simp_rw [weightedFlux, derivative_mul (hf.differentiable (by simp)) ((hv _).differentiable (by simp)),
    ← gradient_eq_derivative v _ _ _ _ ((hv _).differentiable (by simp))]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, divergence, mul_zero, zero_add]

theorem weightedFlux_top (f : SlabScalar) (v : SlabVelocity) (eta : Horizontal → ℝ) (x : Horizontal) :
    GraphFlux.graphFlux (weightedFlux f v) eta x = f (eta x) x * GraphFlux.graphFlux v eta x := by
  simp only [GraphFlux.graphFlux, weightedFlux, mul_sub, Finset.mul_sum, mul_assoc]

end
end Navier.FreeSurfaceResponseCurl.GraphKinetic
