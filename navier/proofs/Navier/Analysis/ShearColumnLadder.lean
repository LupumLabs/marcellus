import Navier.Analysis.ShearColumnRollPrice
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Reflected passive ladder of a real roll

For the roll 2 b exp(-s) sin y, remove uniform translations and work at
vertical frequency one. In reverse time t scale the adjoint by exp(t).
Then qⱼ' = -j² qⱼ + k exp(t) (qⱼ₊₁ - qⱼ₋₁), k = b exp(-T).
The detector starts at j = 1. Reflection qⱼ ↦ (-1)ʲ q₋ⱼ commutes with
this equation. Set y = q₀, x = q₁ - q₋₁, z = -(q₂ + q₋₂), v = q₃ - q₋₃.
E is twice the energy in the reflection-even sector, initially one.
The other sector has no j = 0 and decays at least as exp(-2t) in energy.

The interface below requires only the first three exact rows and the
energy inequalities, allowing all outer modes. Uniform drift phases in
the source pairing cost at most the absolute value of y. As in PassivePath
we take the Fourier identities and endpoint identifications as hypotheses.
-/

namespace Navier.Shear.Nonlinear.Column

open Real Set

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H]

/-- Smooth scalar traces. Derivatives at the endpoints may use any C¹ extension. -/
structure LadderPath (c : Response H) (T k : ℝ) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  z : ℝ → ℝ
  v : ℝ → ℝ
  E : ℝ → ℝ
  W : ℝ → ℝ
  coupling : k = exp (-T) * c.roll
  initial : x 0 = 1 ∧ y 0 = 0 ∧ z 0 = 0 ∧ E 0 = 1 ∧ W 0 = 0
  modes : ∀ t ∈ Icc 0 T, x t ^ 2 + 2 * y t ^ 2 + z t ^ 2 + v t ^ 2 ≤ E t
  dx : ∀ t ∈ Icc 0 T, HasDerivAt x (-x t - k * exp t * (2 * y t + z t)) t
  dy : ∀ t ∈ Icc 0 T, HasDerivAt y (k * exp t * x t) t
  dz : ∀ t ∈ Icc 0 T, HasDerivAt z (-4 * z t + k * exp t * (x t - v t)) t
  de : ∀ t ∈ Icc 0 T, ∃ e, HasDerivAt E e t ∧ e ≤ -2 * (E t - 2 * y t ^ 2) - 6 * z t ^ 2
  dw : ∀ t ∈ Icc 0 T, ∃ w, HasDerivAt W w t ∧ w ≤ 6 * exp (-t) * |y t|
  passive : ‖c.passive‖^2 ≤ exp (-T)^2 / 2 * (E T + exp (-T)^2)
  forced : c.forced ≤ W T + 6 * exp (-T) * |y T|

namespace LadderPath

variable {c : Response H} {T k t u : ℝ}

theorem nonneg (p : LadderPath c T k) : 0 ≤ k :=
  p.coupling.symm ▸ mul_nonneg (exp_pos _).le c.nonneg

theorem dec {f : ℝ → ℝ} (hu : u ≤ t)
    (h : ∀ s ∈ Icc u t, ∃ d, HasDerivAt f d s ∧ d ≤ 0) : f t ≤ f u := by
  have diff : DifferentiableOn ℝ f (Icc u t) :=
    fun s hs => (h s hs).choose_spec.1.differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) diff.continuousOn
    (diff.mono interior_subset) ?_ (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  intro s hs
  obtain ⟨d, hd, hd'⟩ := h s (interior_subset hs)
  rwa [hd.deriv]

theorem compare {f g : ℝ → ℝ} (ht : t ∈ Icc 0 T) (start : f 0 ≤ g 0)
    (h : ∀ s ∈ Icc 0 T, ∃ a b, HasDerivAt f a s ∧ HasDerivAt g b s ∧ a ≤ b) :
    f t ≤ g t := by
  suffices f t - g t ≤ f 0 - g 0 by linarith
  apply dec (f := fun s => f s - g s) ht.1
  intro s hs
  obtain ⟨a,b,ha,hb,hab⟩ := h s ⟨hs.1, hs.2.trans ht.2⟩
  exact ⟨_, ha.sub hb, sub_nonpos.mpr hab⟩

theorem decay (s : ℝ) : HasDerivAt (fun y => exp (-y)) (-exp (-s)) s := by
  simpa using (hasDerivAt_id' s).neg.exp

theorem cancel (s : ℝ) : exp s * exp (-s) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

/-- Free detector and first-order sidebands. -/
def side (s : ℝ) := (1 - exp (-s)^4) / 4

theorem side_d (s : ℝ) : HasDerivAt side (1 - 4 * side s) s := by
  refine ((((decay s).fun_pow 4).const_sub 1).div_const 4).congr_deriv ?_
  norm_num [side]
  ring

theorem side_le (hs : 0 ≤ t) : 0 ≤ side t ∧ side t ≤ t := by
  constructor
  · exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ (exp_pos _).le
      (exp_le_one_iff.mpr (by linarith)))) (by norm_num)
  apply compare (g := id) (right_mem_Icc.mpr hs) (by simp [side])
  intro s hs
  exact ⟨_, _, side_d s, hasDerivAt_id s, by
    unfold side
    linarith only [pow_le_one₀ (exp_pos (-s)).le
      (exp_le_one_iff.mpr (show -s ≤ 0 from neg_nonpos.mpr hs.1)) (n := 4)]⟩

def radius (s : ℝ) := s * exp s - exp s + 1
def primitive (s : ℝ) := s * exp s ^ 2 / 2 - 3 * exp s ^ 2 / 4 + exp s - 1 / 4

theorem radius_d (s : ℝ) : HasDerivAt radius (s * exp s) s := by
  have e := hasDerivAt_exp s
  exact ((((hasDerivAt_id' s).mul e).sub e).add_const 1).congr_deriv (by ring)

theorem primitive_d (s : ℝ) : HasDerivAt primitive (exp s * radius s) s := by
  have e := hasDerivAt_exp s
  have d := e.fun_pow 2
  refine ((((((hasDerivAt_id' s).mul d).div_const 2).sub
    ((d.const_mul 3).div_const 4)).add e).sub_const (1/4)).congr_deriv ?_
  norm_num [radius]
  ring

/-- Squared distance from (x,y,z) = (exp(-t), kt, k side(t)),
including the full energy outside these three coordinates. -/
def err (p : LadderPath c T k) (s : ℝ) :=
  p.E s - 2 * exp (-s) * p.x s + exp (-s)^2 -
  4 * k * s * p.y s + 2 * (k*s)^2 - 2 * k * side s * p.z s + (k * side s)^2

theorem err_modes (p : LadderPath c T k) (ht : t ∈ Icc 0 T) :
    (p.x t - exp (-t))^2 + p.v t ^ 2 ≤ p.err t := by
  unfold err
  linarith only [p.modes t ht, sq_nonneg (p.y t - k*t), sq_nonneg (p.z t - k * side t)]

private theorem forcing {s w x v r : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w) (hu : w ≤ s)
    (hr : x^2 + v^2 ≤ r) :
    -(2*s+w)*x + w*v ≤ 3.17*s*√r := by
  have nr : 0 ≤ r := le_trans (by positivity) hr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt nr]
  have coeff : (2*s+w)^2 + w^2 ≤ (3.17*s)^2 := by
    linarith only [pow_le_pow_left₀ hw hu 2, mul_le_mul_of_nonneg_left hu hs, sq_nonneg s]
  linarith only [mul_le_mul coeff hr (by positivity) (sq_nonneg _),
    sq_nonneg (w*x + (2*s+w)*v)]

private theorem err_d (p : LadderPath c T k) (ht : t ∈ Icc 0 T) :
    ∃ d, HasDerivAt p.err d t ∧ d ≤ 2 * (3.17 * k^2 * (t * exp t)) * √(p.err t) := by
  obtain ⟨e, he, h⟩ := p.de t ht
  have r := decay t
  have s := side_d t
  have i := hasDerivAt_id' t
  have y := p.dy t ht
  have z := p.dz t ht
  refine ⟨_, (((((he.sub ((r.const_mul 2).mul (p.dx t ht))).add (r.fun_pow 2)).sub
    ((i.const_mul (4*k)).mul y)).add (((i.const_mul k).fun_pow 2).const_mul 2)).sub
    ((s.const_mul (2*k)).mul z)).add ((s.const_mul k).fun_pow 2), ?_⟩
  norm_num
  have cap := forcing ht.1 (side_le ht.1).1 (side_le ht.1).2 (p.err_modes ht)
  have eq := congrArg (fun a => 2*k*(2*p.y t + p.z t)*a) (cancel t)
  linarith only [eq, congrArg (fun a => 2*k^2*(2*t+side t)*a) (cancel t), h, p.modes t ht, sq_nonneg (p.x t - exp (-t)), sq_nonneg (p.v t),
    sq_nonneg (p.z t - k * side t), mul_le_mul_of_nonneg_left cap
      (show 0 ≤ 2*k^2*exp t by positivity)]

theorem error_bound (p : LadderPath c T k) (ht : t ∈ Icc 0 T) :
    √(p.err t) ≤ 3.17 * k^2 * radius t := by
  have start : p.err 0 = 0 := by
    norm_num [err, side, p.initial.1, p.initial.2.1, p.initial.2.2.1, p.initial.2.2.2.1]
  apply le_of_forall_pos_le_add
  intro ε hε
  refine (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))).trans ?_
  apply compare (f := fun s => √(p.err s + ε^2)) (g := fun s => 3.17*k^2*radius s + ε)
    ht (by simp [start, radius, sqrt_sq hε.le])
  intro s hs
  obtain ⟨d,hd,b⟩ := p.err_d hs
  have he : 0 ≤ p.err s := le_trans (by positivity) (p.err_modes hs)
  have hp : 0 < p.err s + ε^2 := by positivity
  refine ⟨_, _, (hd.add_const _).sqrt hp.ne', ((radius_d s).const_mul (3.17*k^2)).add_const ε, ?_⟩
  apply (div_le_iff₀ (by positivity)).mpr
  have := hs.1
  linarith only [b, mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε) : p.err s ≤ _))
    (show 0 ≤ 2 * (3.17*k^2*(s*exp s)) by positivity)]

end LadderPath
end
end Navier.Shear.Nonlinear.Column

/-- info: 'Navier.Shear.Nonlinear.Column.LadderPath.error_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LadderPath.error_bound
