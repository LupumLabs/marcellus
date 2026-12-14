import Navier.Analysis.ShearColumnPhaseObstruction
import Navier.Analysis.ShearColumnPhaseFlow
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The drift witness in the physical Fourier convention

Undo the gauge and the scalar heat factor. The five velocity rows then
give the same direct source as the phased sector equation.
-/

namespace Navier.Shear.Nonlinear.Column.PhaseObstruction

open Set MeasureTheory Galerkin.Band.TwoRoll Complex
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {T t : ℝ}

def mode (p : Path T) (d u v : ℝ) (j : ℤ) (s : ℝ) :=
  (Real.exp (-s) : ℂ) * ((u:ℂ) - I*v) *
    (phase j * (↑(rot p 0 d j false s) + I * ↑(rot p 0 d j true s)))

theorem detector (p : Path T) (d u v : ℝ) (j : ℤ) :
    mode p d u v j 0 = if j = 1 then (u:ℂ) - I*v else 0 := by
  by_cases h : j = 1
  · subst j
    simp [mode,rot,p.start,seed,phase_seed.1]
  simp [mode,rot,p.start,seed,h]

private theorem action (T t d : ℝ) (x : ℤ → Bool → ℝ) (w : ℂ) (j : ℤ) :
    Phased.advection 1.65 (-0.38) 0.56 d (T-t)
      (fun i => w * (phase i * (↑(x i false) + I * ↑(x i true)))) j =
      w * (phase j * (↑(drive T t x j false - d*x j true) +
        I * ↑(drive T t x j true + d*x j false))) := by
  have e : Real.exp (-4*(T-t)) = Real.exp (t-T)^4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  simp only [Phased.advection, drive, e, neg_sub, phase, zpow_add₀ I_ne_zero,
    zpow_sub₀ I_ne_zero, zpow_ofNat, I_sq, div_eq_mul_inv, inv_neg, inv_one]
  norm_num
  ring_nf
  simp [I_sq]
  ring

theorem adjoint (p : Path T) (d u v : ℝ) (j : ℤ) (ht : t ∈ Icc 0 T) :
    HasDerivAt (mode p d u v j)
      (-((j:ℂ)^2+1) * mode p d u v j t +
        Phased.advection 1.65 (-0.38) 0.56 d (T-t) (fun i => mode p d u v i t) j) t := by
  have a := (drift_row p 0 d j false ht).ofReal_comp
  have b := (drift_row p 0 d j true ht).ofReal_comp
  refine ((((LadderPath.decay t).ofReal_comp.mul_const ((u:ℂ)-I*v)).mul
    ((a.add (b.const_mul I)).const_mul (phase j)))).congr_deriv ?_
  unfold mode
  rw [action T t d (fun i e => rot p 0 d i e t)]
  norm_num [sign]
  ring

theorem mode_mass (p : Path T) (d u v : ℝ) (h : u^2 + v^2 = 1) (j : ℤ) (t : ℝ) :
    ‖mode p d u v j t‖^2 = Real.exp (-t)^2 * modal p 0 d t j := by
  have unit : ‖(u:ℂ) - I*v‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simpa [sq] using h
  simp only [mode, norm_mul, phase_norm, one_mul, mul_pow, unit, mul_one, norm_real,
    Real.norm_eq_abs, sq_abs]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [modal, sq]

def rows : Finset ℤ := {-2,-1,0,1,2}

theorem forcing_off (d s : ℝ) (j : ℤ) (h : j ∉ rows) :
    Phased.forcing 1.65 (-0.38) 0.56 d s j = 0 := by
  simp [rows] at h
  simp [Phased.forcing, h.1, h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]

def direct (p : Path T) (d u v t : ℝ) :=
  ∑ j ∈ rows, (conj (mode p d u v j t) * (-6 * Phased.forcing 1.65 (-0.38) 0.56 d (T-t) j)).re

private theorem pairing (d s : ℝ) (w : ℤ → ℂ) :
    (∑ j ∈ rows, (conj (w j) * (-6 * Phased.forcing 1.65 (-0.38) 0.56 d s j)).re) =
      -6 * (Phased.advection 1.65 (-0.38) 0.56 d s w 0).im := by
  norm_num [rows,Phased.forcing,Phased.advection,-Complex.ofReal_exp]
  ring

private def center (p : Path T) (d u v s : ℝ) := -6 * (mode p d u v 0 s).im

private theorem center_eq (p : Path T) (d u v s : ℝ) :
    center p d u v s = u * reading p 0 d false s + v * reading p 0 d true s := by
  rw [reading_eq,reading_eq]
  norm_num [center,mode,phase_seed.2,-Complex.ofReal_exp]
  ring

private theorem center_d (p : Path T) (d u v : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivAt (center p d u v) (direct p d u v t - center p d u v t) t := by
  have h := imCLM.hasFDerivAt.comp_hasDerivAt t (adjoint p d u v 0 ht)
  refine (h.const_mul (-6)).congr_deriv ?_
  unfold direct center
  rw [pairing d (T-t) (fun j => mode p d u v j t)]
  norm_num
  ring

theorem source_integral (ht : 0 ≤ T) (p : Path T) (d u v : ℝ) :
    u * observed p 0 d false + v * observed p 0 d true =
      ∫ s in (0:ℝ)..T, direct p d u v s := by
  have cm (j : ℤ) : ContinuousOn (mode p d u v j) (Icc 0 T) :=
    fun _ h => (adjoint p d u v j h).continuousAt.continuousWithinAt
  have cd : ContinuousOn (direct p d u v) (Icc 0 T) := by
    unfold direct
    apply continuousOn_finsetSum
    intro j _
    unfold Phased.forcing
    fun_prop
  have cc : ContinuousOn (center p d u v) (Icc 0 T) :=
    fun _ h => (center_d p d u v h).continuousAt.continuousWithinAt
  have cr (b : Bool) : ContinuousOn (reading p 0 d b) (Icc 0 T) := by
    have := source_c p
    unfold reading
    fun_prop
  have di := cd.intervalIntegrable_of_Icc ht (μ := volume)
  have ci := cc.intervalIntegrable_of_Icc ht (μ := volume)
  have ri (b : Bool) := (cr b).intervalIntegrable_of_Icc ht (μ := volume)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs =>
    center_d p d u v (show s ∈ Icc 0 T by rwa [uIcc_of_le ht] at hs)) (di.sub ci)
  have z : center p d u v 0 = 0 := by simp [center,detector]
  rw [intervalIntegral.integral_sub di ci, z, center_eq p d u v T, funext (center_eq p d u v),
    intervalIntegral.integral_add ((ri false).const_mul u) ((ri true).const_mul v),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  unfold observed
  linarith only [h]

open scoped InnerProductSpace

/-- The scalar launch is free in the whole first sector. The pairing
uses the physical heat factor, already included in the mode. -/
def launchValue (p : Path T) (d u v : ℝ) (y z : Sector) :=
  (∫ s in (0:ℝ)..T, direct p d u v s) + ⟪y,z⟫_ℝ - 0.192 * (spend d + ‖z‖^2)

/-- The price is attained by a square-summable launch and bounds every
square-summable launch in this Fourier dual problem. -/
theorem launch (ht : 0 ≤ T) (p : Path T) (d u v : ℝ) (h : u^2 + v^2 = 1)
    (m : Summable (modal p 0 d T)) :
    ∃ y : Sector, (∀ j : ℤ, y j = mode p d u v j T) ∧
      IsGreatest (Set.range (launchValue p d u v y)) (price p 0 d u v) := by
  have hs : HasSum (fun j => ‖mode p d u v j T‖^2)
      (Real.exp (-T)^2 * ∑' j, modal p 0 d T j) := by
    simp only [mode_mass p d u v h]
    exact m.hasSum.mul_left _
  let y : Sector := ⟨fun j => mode p d u v j T, by
    apply (memℓp_gen_iff (by norm_num)).mpr
    simpa using hs.summable⟩
  have norm : ‖y‖^2 = Real.exp (-T)^2 * ∑' j, modal p 0 d T j := by
    have hy := lp.hasSum_inner (𝕜 := ℝ) y y
    simp only [real_inner_self_eq_norm_sq] at hy
    exact hy.unique hs
  refine ⟨y,fun _ => rfl, ⟨(1/0.384:ℝ) • y, ?_⟩, ?_⟩
  · rw [launchValue, price, source_integral ht, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,norm]
    ring
  rintro _ ⟨z,rfl⟩
  have a := sq_nonneg ‖y - (0.384:ℝ) • z‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm] at a
  rw [launchValue, price, source_integral ht]
  linear_combination a / 0.768

/-- With drift, one sector launch and phase beat every drift-free launch
at every phase, even with the extra kinetic energy charged. -/
theorem launch_gain (peak : LinearPeak T) :
    ∃ p : Path T, ∀ r ∈ Ioc (0:ℝ) 0.00005,
      ∃ (u v : ℝ) (y z : Sector), u^2 + v^2 = 1 ∧
        (∀ j, y j = mode p (-r) u v j T) ∧
        ∀ a b : ℝ, a^2 + b^2 = 1 → ∀ x w : Sector, (∀ j, x j = mode p 0 a b j T) →
          launchValue p 0 a b x w + 0.0005*r ≤ launchValue p (-r) u v y z := by
  obtain ⟨p,m,gain⟩ := drift_gain peak
  have q := m T (right_mem_Icc.mpr peak.mem.1)
  refine ⟨p,?_⟩
  intro r hr
  obtain ⟨u,v,h,g⟩ := (gain r hr).2
  obtain ⟨y,ey,⟨z,ez⟩,_⟩ := launch peak.mem.1 p (-r) u v h (q (-r))
  refine ⟨u,v,y,z,h,ey,?_⟩
  intro a b hab x w hx
  obtain ⟨x',e,_,best⟩ := launch peak.mem.1 p 0 a b hab (q 0)
  have eq : x = x' := Subtype.ext (funext (fun j => (hx j).trans (e j).symm))
  rw [eq, ez]
  exact (add_le_add_left (best ⟨w,rfl⟩) _).trans (g a b hab)

end
end Navier.Shear.Nonlinear.Column.PhaseObstruction

/-- info: 'Navier.Shear.Nonlinear.Column.PhaseObstruction.adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.PhaseObstruction.adjoint

/-- info: 'Navier.Shear.Nonlinear.Column.PhaseObstruction.launch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.PhaseObstruction.launch

/-- info: 'Navier.Shear.Nonlinear.Column.PhaseObstruction.launch_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.PhaseObstruction.launch_gain
