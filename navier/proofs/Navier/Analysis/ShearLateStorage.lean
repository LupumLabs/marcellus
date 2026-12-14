import Navier.Analysis.ShearObservable
import Navier.Analysis.ShearStorage
import Navier.Analysis.ShearStorageCell
import Navier.Analysis.ShearLateGain

/-!
#. The last tenth of the observation interval

Use the scalar growth envelope only for the linear defects. Charge the
quadratic stress once, against the radial loss at the initial time.
-/

namespace Navier.Shear.Nonlinear

open Real Set MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V H : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : EnergyForms V H} {S : Set (ℝ → H)} {C : H → ℂ} {ε t T : ℝ}
  {q : ResidualTrial S C ε t}

/-- A single price for all competitors at this terminal time. -/
structure LateStorage (a : ObservableTest P q) (p : ℝ → ℝ) : Prop where
  radial : q.a ≤ q.μ
  weight : StorageWeight p t
  price : ∀ s ∈ Icc 0 t, p s ∈ Icc (0:ℝ) 47
  cells : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ x : V,
    Joint.OnCell (t-s) (p s) (deriv p s) (P.L x x)
      (a.B s (P.lift x) (P.lift x)) (‖P.lift x‖^2)

private theorem exp_budget (ht : t ≤ 1) :
    (∫ s in (0:ℝ)..t, exp (3*s)) ≤ 7 := by
  have hi := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 3
  rw [← exp_nat_mul] at hi
  norm_num at hi
  rw [intervalIntegral.integral_comp_mul_left exp (by norm_num : (3:ℝ) ≠ 0),
    integral_exp, mul_zero, exp_zero, smul_eq_mul]
  linarith only [hi, exp_le_exp.mpr (show 3*t ≤ 3 by linarith)]

private theorem allowance {d μ p : ℝ} (he : ε ∈ Ioc (0:ℝ) 0.01)
    (hm : 1.3 ≤ μ) (hp : p ≤ 47) :
    1.47*ε + 14*ε^3 + 87*ε^5 + 308*ε^2*(ε*d + 8*ε^3) -
      ε*(μ/2 - ε*p)*d^2 ≤ 1.48*ε := by
  have ep := he.1.le
  have rate : 0.18 ≤ μ/2 - ε*p := by
    linarith only [hm, he.2, mul_le_mul_of_nonneg_left hp ep]
  have absorb : 308*ε^2*d ≤ 0.18*d^2 + 132000*ε^4 := by
    linarith only [sq_nonneg (18*d - 15400*ε^2), sq_nonneg (ε^2)]
  have margin : 14*ε^2 + (87+308*8+132000)*ε^4 ≤ 0.01 := by
    linarith only [pow_le_pow_left₀ ep he.2 2, pow_le_pow_left₀ ep he.2 4]
  linarith only [mul_le_mul_of_nonneg_left margin ep, mul_le_mul_of_nonneg_left absorb ep,
    mul_le_mul_of_nonneg_right rate (show 0 ≤ ε*d^2 by positivity)]

variable {a : ObservableTest P q} {p : ℝ → ℝ}

theorem LateStorage.amplitude (cert : LateStorage a p) (fourier : P.Fourier)
    (ht : t ∈ Icc (0:ℝ) 1) (late : 9/10 ≤ t) (he : ε ∈ Ioc (0:ℝ) 0.01)
    {v : ℝ → H} (hv : v ∈ S) : ‖C (v t)‖ ≤ 1.48*ε := by
  obtain ⟨y, hy, phase⟩ := q.align v hv
  obtain ⟨k, u, init, ball, reading, tests, test⟩ := a.paths y hy
  let d := ‖k - q.h‖
  have ep := he.1.le
  have hd : 0 ≤ d := norm_nonneg _
  have strain : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ x : V,
      P.B x (a.w s) x ≤ 0.085 * ‖P.lift x‖^2 := by
    filter_upwards [a.strain] with s hs
    intro x
    exact (hs x).trans (mul_le_mul_of_nonneg_right
      (by linarith only [he.2, pow_le_pow_left₀ ep he.2 2]) (sq_nonneg _))
  have force : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ x : V,
      |a.R s x| ≤ 23 * ε^3 * ‖P.lift x‖ := by
    filter_upwards [a.force] with s hs
    intro x
    exact (hs x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [he.2]) (by positivity)) (norm_nonneg _))
  let radius := fun s => exp (3*s) * (ε*d + 8*ε^3)
  have reach : ∀ᵐ s ∂volume.restrict (Icc 0 t), ‖y s - a.W s‖ ≤ radius s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have h := tests.forced_growth (κ := 3) (by norm_num) (by positivity : 0 ≤ 23*ε^3)
      (by
        filter_upwards [strain] with r h
        intro x
        linarith only [fourier.growth x, h x, sq_nonneg ‖P.lift x‖]) force hs
    rw [init, a.seed, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ep] at h
    unfold radius d
    linarith only [h, pow_nonneg ep 3, mul_nonneg (exp_pos (3*s)).le (pow_nonneg ep 3)]
  let cost := fun s => (44*ε^2*(ε*d + 8*ε^3)) * exp (3*s)
  have empty : TestCorrection y (fun _ _ => 0) (fun _ _ => 0) t :=
    ⟨intervalIntegrable_const, by simp⟩
  have upper := tests.storage_corrected test.balance ht.1 test.continuous test.rate cert.weight
    (c := cost) (Continuous.intervalIntegrable (by unfold cost; fun_prop) _ _) empty
    (region := fun s => {x | ‖x‖ ≤ radius s}) reach (by
      filter_upwards [cert.cells, strain, force, test.defect, tests.traces,
        ae_restrict_mem measurableSet_Icc] with s cells hs hf hz rep mem
      intro x hx
      have price := cert.price s mem
      have quad := (cells x).bound price.1 (hs x)
      have defect := (abs_le.mp (hz.2 (P.lift x))).2
      rw [← rep.2] at defect
      have coef : 20 + 17*ε + 2*p s*23*ε ≤ 44 := by
        linarith only [he.2, mul_le_mul_of_nonneg_right price.2 ep]
      have prim := mul_le_mul_of_nonneg_left (abs_le.mp (hf x)).1 price.1
      change ‖P.lift x‖ ≤ radius s at hx
      have h := mul_le_mul_of_nonneg_left hx (show 0 ≤ 44*ε^2 by positivity)
      unfold EnergyForms.storageRate cost
      unfold radius at h
      dsimp only
      linarith only [quad, defect, prim, h,
        mul_le_mul_of_nonneg_right coef (show 0 ≤ ε^2 * ‖P.lift x‖ by positivity)])
  simp only [add_zero] at upper
  have drop := (le_add_of_nonneg_right
    (mul_nonneg cert.weight.terminal (sq_nonneg ‖y t - a.W t‖))).trans upper
  rw [reading, init, a.seed, a.radial, a.center] at drop
  have charge := storage_calibration q.unit drop
  have paid : (∫ s in (0:ℝ)..t, cost s) ≤ 308*ε^2*(ε*d + 8*ε^3) := by
    unfold cost
    rw [intervalIntegral.integral_const_mul]
    linarith only [mul_le_mul_of_nonneg_left (exp_budget ht.2)
      (show 0 ≤ 44*ε^2*(ε*d + 8*ε^3) by positivity)]
  obtain ⟨lo, hi⟩ := late_gain ht late q.gain.1 q.linear
  have μ := lo.trans cert.radial
  have center := (residualCenter_bounds ep q.gain q.frozen q.tangent q.selfInteraction).2
  have beta : q.D + q.a/2*q.Z ≤ 14 := by
    linarith only [(abs_le.mp q.frozen).2, mul_le_mul q.gain.2 q.tangent.2 q.tangent.1 (by norm_num)]
  have slack := mul_nonneg (show 0 ≤ ε*q.μ/2 by
    exact div_nonneg (mul_nonneg ep (by linarith only [μ])) (by norm_num))
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) ball (n := 2)))
  rw [phase]
  have cap := allowance (d := d) he μ (cert.price 0 (left_mem_Icc.mpr ht.1)).2
  unfold d at paid cap
  linarith only [cap, charge, slack, paid, center, mul_le_mul_of_nonneg_left hi ep,
    mul_le_mul_of_nonneg_left beta (pow_nonneg ep 3)]

/-- The short-time comparison and the signed late certificate may use
different trials. Both must cover the same set of weak continuations. -/
theorem LinearPeak.one_percent (peak : LinearPeak T) (fourier : P.Fourier)
    (he : ε ∈ Ioc (0:ℝ) 0.01)
    (early : ∀ t ∈ Icc (0:ℝ) (9/10), ∀ v ∈ S,
      ‖C (v t)‖ ≤ ε*√(G T) - 0.03*ε^3)
    (late : ∀ t ∈ Icc (9/10:ℝ) 1, ∃ (q : ResidualTrial S C ε t)
      (a : ObservableTest P q) (p : ℝ → ℝ), LateStorage a p) :
    sSup ((fun t => sSup (energies S C t)) '' Icc (0:ℝ) 1) ≤
      ε^2*G T - 0.09215*ε^4 := by
  have ep := he.1.le
  have lo : 1.5359 ≤ √(G T) := by
    rw [Real.le_sqrt (by norm_num) (by linarith only [peak.height.1])]
    linarith only [peak.height.1]
  have small := pow_le_pow_left₀ ep he.2 2
  obtain ⟨q, _⟩ := late 1 (by norm_num)
  obtain ⟨v, hv, _⟩ := q.witness
  refine csSup_le ⟨_, mem_image_of_mem _ peak.mem⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  refine csSup_le ⟨_, mem_image_of_mem _ hv⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  have amp : ‖C (y t)‖ ≤ ε*√(G T) - 0.03*ε^3 := by
    rcases le_total t (9/10) with short | long
    · exact early t ⟨ht.1, short⟩ y hy
    obtain ⟨_, _, _, cert⟩ := late t ⟨long, ht.2⟩
    refine (cert.amplitude fourier ht long he hy).trans ?_
    linarith only [mul_le_mul_of_nonneg_left lo ep, mul_le_mul_of_nonneg_left small ep, ep]
  refine (pow_le_pow_left₀ (norm_nonneg _) amp 2).trans ?_
  have quart : 0 ≤ ε^4 := by positivity
  linarith only [mul_le_mul_of_nonneg_left lo quart, mul_le_mul_of_nonneg_left small quart,
    quart, congrArg (fun x => ε^2*x) (Real.sq_sqrt (by linarith only [peak.height.1] : 0 ≤ G T))]

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.LateStorage.amplitude' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LateStorage.amplitude

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.one_percent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.one_percent
