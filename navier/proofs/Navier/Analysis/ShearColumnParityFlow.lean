import Navier.Analysis.ShearColumnParityDrift

/-!
#. Undoing the drift phase in the mixed witness

The transverse velocity is (0, velocity b d s y), independent of z.
Pressure is constant. Its only nonzero equation is the heat equation in y.
At vertical frequency +1 the detector starts at j = 1. The coefficients
at frequency -1 are recovered by real conjugacy. The direct source uses
all three active coefficients of -12 B_z cos z at frequency +1, including
the drift. The same adjoint supplies its squared norm and the source integral.
-/

namespace Navier.Shear.Nonlinear.Column.RollLadder.OddRoll

open Real Set LadderPath

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] {c : Response H} {T t b d : ℝ}

def velocity (b d s y : ℝ) := -2*b*exp (-s)*sin y - d

/-- B_y = 0, ∂_z B_z = 0, so the transport and divergence terms vanish.
The sign of the velocity under R includes the reversal of the vector. -/
theorem flow (b d s y z : ℝ) :
    HasDerivAt (fun _ : ℝ => velocity b d s y) 0 z ∧
    HasDerivAt (fun u => velocity b d u y) (deriv (deriv (velocity b d s)) y) s ∧
    velocity b d s (y + 2*π) = velocity b d s y ∧
    (velocity b d s y + -(velocity b d s (π-y))) / 2 = 0 := by
  refine ⟨hasDerivAt_const _ _, ?_, by simp [velocity, sin_add_two_pi], ?_⟩
  · have dy : deriv (velocity b d s) = fun u => -2*b*exp (-s)*cos u := by
      funext u
      exact (((hasDerivAt_sin u).const_mul _).sub_const d).deriv
    rw [dy, ((hasDerivAt_cos y).const_mul (-2*b*exp (-s))).deriv]
    exact ((((decay s).const_mul (-2*b)).mul_const (sin y)).sub_const d).congr_deriv (by ring)
  simp [velocity, sin_pi_sub]
  ring

theorem launch_spend (r : OddRoll c T b d) :
    (∫ y in (0:ℝ)..2*π, velocity b d 0 y ^ 2) / (4*π) = c.spend := by
  let A := fun y => (2*b^2+d^2)*y - b^2*sin (2*y) - 4*b*d*cos y
  have rate (y : ℝ) : HasDerivAt A (velocity b d 0 y ^ 2) y := by
    refine ((((hasDerivAt_id' y).const_mul (2*b^2+d^2)).sub
      (((hasDerivAt_id' y).const_mul 2).sin.const_mul (b^2))).sub
        ((hasDerivAt_cos y).const_mul (4*b*d))).congr_deriv ?_
    simp only [velocity, neg_zero, exp_zero, cos_two_mul']
    linarith only [congrArg (fun z => b^2*z) (sin_sq_add_cos_sq y)]
  have smooth : Continuous (fun y => velocity b d 0 y ^ 2) := by unfold velocity; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => rate y)
    (smooth.intervalIntegrable _ _), r.spend]
  simp only [A, sin_zero, cos_zero, cos_two_pi, sin_two_mul, sin_pi]
  field_simp
  ring

/-- A conjugate pair with positive vertical-frequency coefficient x + i u. -/
def wave (j : ℤ) (x u y z : ℝ) :=
  2 * (x * cos ((j:ℝ)*y + z) - u * sin ((j:ℝ)*y + z))

def strength (b s : ℝ) := b * exp (-s)

/-- Pointwise decomposition fixing the signs and factors of the three
coefficients in the direct pairing. -/
theorem forcing_waves (b d s y z : ℝ) :
    -12 * velocity b d s y * cos z =
      wave 0 (6*d) 0 y z + wave 1 0 (-6*strength b s) y z +
        wave (-1) 0 (6*strength b s) y z := by
  simp [wave, velocity, strength, sin_add, sin_neg]
  ring

/-- Pointwise transport of one real conjugate pair. Its contributions
to the two adjacent rows have opposite signs. -/
theorem transport_wave (b d s : ℝ) (j : ℤ) (x u y z : ℝ) :
    velocity b d s y * deriv (wave j x u y) z =
      wave j (d*u) (-d*x) y z +
        wave (j-1) (strength b s*x) (strength b s*u) y z -
        wave (j+1) (strength b s*x) (strength b s*u) y z := by
  have a := (hasDerivAt_id' z).const_add ((j:ℝ)*y)
  have h : HasDerivAt (wave j x u y)
      (2 * (x * (-sin ((j:ℝ)*y + z)) - u * cos ((j:ℝ)*y + z))) z := by
    exact (((a.cos.const_mul x).sub (a.sin.const_mul u)).const_mul 2).congr_deriv (by ring)
  rw [h.deriv]
  unfold velocity wave strength
  push_cast
  rw [show ((j:ℝ)-1)*y+z = ((j:ℝ)*y+z)-y by ring,
    show ((j:ℝ)+1)*y+z = ((j:ℝ)*y+z)+y by ring,
    cos_sub, sin_sub, cos_add ((j:ℝ)*y+z), sin_add ((j:ℝ)*y+z)]
  ring

/-- Real and imaginary parts before removing drift or scalar diffusion. -/
def re (r : OddRoll c T b d) (j : ℤ) (t : ℝ) :=
  exp (-t) * cos (d*t) * r.ladder.q j t

def im (r : OddRoll c T b d) (j : ℤ) (t : ℝ) :=
  -(exp (-t) * sin (d*t) * r.ladder.q j t)

theorem detector (r : OddRoll c T b d) (j : ℤ) :
    r.re j 0 = (if j = 1 then 1 else 0) ∧ r.im j 0 = 0 := by
  simp [re, im, r.ladder.seed]

/-- At reverse time t the two horizontal shift coefficients of i B_z
are ±strength b (T-t) and the diagonal coefficient is -i d. -/
theorem adjoint (r : OddRoll c T b d) (j : ℤ) (ht : t ∈ Icc 0 T) :
    HasDerivAt (r.re j) (-((j:ℝ)^2 + 1)*r.re j t + d*r.im j t +
      strength b (T-t) * (r.re (j+1) t - r.re (j-1) t)) t ∧
    HasDerivAt (r.im j) (-((j:ℝ)^2 + 1)*r.im j t - d*r.re j t +
      strength b (T-t) * (r.im (j+1) t - r.im (j-1) t)) t := by
  have a : strength b (T-t) = exp (-T)*b*exp t := by
    rw [strength, show -(T-t) = -T+t by ring, exp_add]
    ring
  have u := (hasDerivAt_id' t).const_mul d
  have row := r.ladder.row j t ht
  rw [a]
  constructor
  · refine (((decay t).mul u.cos).mul row).congr_deriv ?_
    simp only [Pi.mul_apply, re, im]
    ring
  refine (((decay t).mul u.sin).mul row).neg.congr_deriv ?_
  simp only [Pi.mul_apply, re, im]
  ring

def mass (r : OddRoll c T b d) (j : ℤ) (t : ℝ) := r.re j t ^ 2 + r.im j t ^ 2

theorem passive_mass (r : OddRoll c T b d) :
    ‖c.passive‖^2 = r.mass 0 T +
      ∑' n : ℕ, (r.mass (n+1) T + r.mass (-(n+1)) T) := by
  have m (j : ℤ) : r.mass j T = exp (-T)^2 * r.ladder.q j T ^ 2 := by
    unfold mass re im
    linarith only [congrArg (fun z => exp (-T)^2 * r.ladder.q j T ^ 2 * z)
      (sin_sq_add_cos_sq (d*T))]
  rw [r.ladder.passive, mul_add, m, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun n => by rw [m,m,mul_add]

/-- The positive vertical-frequency forcing has entries 6d at 0,
-6i times the strength at 1 and +6i times the strength at -1. -/
def direct (r : OddRoll c T b d) (t : ℝ) :=
  6*d*r.re 0 t + 6*strength b (T-t)*(r.im (-1) t - r.im 1 t)

/-- Direct signed Duhamel pairing, with no moving phase in the observation. -/
theorem forced_integral (r : OddRoll c T b d) (hT : 0 ≤ T) :
    c.forced = ∫ t in (0:ℝ)..T, r.direct t := by
  let A := fun s => r.ladder.W s - 6*r.im 0 s
  have rate (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt A (r.direct s) s := by
    have e := r.ladder.source s hs
    rw [r.phase, cos_pi_div_two_sub] at e
    refine (e.sub (((r.adjoint 0 hs).2).const_mul 6)).congr_deriv ?_
    norm_num [direct, im]
    ring
  have cont : Continuous r.direct := by
    have h (j : ℤ) := (r.ladder.smooth j).continuous
    unfold direct strength re im
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := A)
    (fun s hs => rate s (by rwa [uIcc_of_le hT] at hs)) (cont.intervalIntegrable _ _)]
  rw [r.ladder.forced, r.phase, cos_pi_div_two_sub]
  simp [A, r.ladder.start, im]
  ring

end
end Navier.Shear.Nonlinear.Column.RollLadder.OddRoll

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.OddRoll.flow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.OddRoll.flow

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.OddRoll.launch_spend' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.OddRoll.launch_spend

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.OddRoll.adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.OddRoll.adjoint

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.OddRoll.passive_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.OddRoll.passive_mass

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.OddRoll.forced_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.OddRoll.forced_integral

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.OddRoll.forcing_waves' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.OddRoll.forcing_waves

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.OddRoll.transport_wave' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.OddRoll.transport_wave
