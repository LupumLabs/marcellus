import Navier.Analysis.ShearColumnLadder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two parallel harmonics invisible to the first return

Use the sine convention for both detector and velocity. For the parallel
roll B_z = -2 a sin(4 y) - 2 b sin(7 y), advection of B vanishes. The two
amplitudes follow the heat equation independently. At vertical frequency
one, the reverse transport on the sine coefficients is K below.

The projection keeps j = -1, 0, 1. All twelve outgoing edges have distinct
endpoints. Even arbitrary diagonal propagation between two coupling
samples therefore loses the relative sign. The path 1, -3, -7, 0 uses an
exterior edge as well. All three possible orderings have the same sign.
-/

namespace Navier.Shear.Nonlinear.Column.Interference

open Real Set
set_option autoImplicit false
noncomputable section

/-- Reverse-time value of a unit launch with squared frequency d. -/
def heat (T d t : ℝ) := exp (d * (t-T))

theorem heat_d (T d t : ℝ) : HasDerivAt (heat T d) (d * heat T d t) t :=
  (((hasDerivAt_id' t).sub_const T).const_mul d).exp.congr_deriv (by unfold heat; ring)

theorem forward_heat (T d a s : ℝ) :
    HasDerivAt (fun r => a * heat T d (T-r)) (-d * (a * heat T d (T-s))) s := by
  refine (((heat_d T d (T-s)).comp s ((hasDerivAt_id' s).const_sub T)).const_mul a).congr_deriv ?_
  ring

/-- Product with the vertical derivative of a sine atom. -/
theorem sine_link (a y z : ℝ) (m j : ℤ) :
    (-2*a*sin (m*y)) * (2*cos (j*y+z)) =
      2*a*sin (((j-m:ℤ):ℝ)*y+z) - 2*a*sin (((j+m:ℤ):ℝ)*y+z) := by
  push_cast
  rw [show ((j:ℝ)-m)*y+z = j*y+z-m*y by ring,
    show ((j:ℝ)+m)*y+z = j*y+z+m*y by ring, sin_add, sin_sub]
  ring

def K (a b : ℝ) (q : ℤ → ℝ) (j : ℤ) :=
  a * (q (j+4) - q (j-4)) + b * (q (j+7) - q (j-7))

def P (q : ℤ → ℝ) (j : ℤ) := if |j| ≤ 1 then q j else 0

def C (a b : ℝ) (q : ℤ → ℝ) (j : ℤ) :=
  if |j| ≤ 1 then 0 else K a b (P q) j

theorem compression (a b : ℝ) (q : ℤ → ℝ) (j : ℤ) :
    K a b (P q) j = C a b q j := by
  unfold C
  split
  · rename_i h
    rw [abs_le] at h
    rcases show j = -1 ∨ j = 0 ∨ j = 1 by omega with rfl | rfl | rfl <;> norm_num [K, P]
  rfl

/-- The transpose has the opposite sign by the four skew links. -/
def gram (a b c d : ℝ) (w q : ℤ → ℝ) (j : ℤ) :=
  -P (K a b (fun i => w i * C c d q i)) j

theorem gram_diagonal (a b c d : ℝ) (w q : ℤ → ℝ) (j : ℤ) :
    gram a b c d w q j =
      (a*c*(w (j+4)+w (j-4)) + b*d*(w (j+7)+w (j-7))) * P q j := by
  by_cases h : |j| ≤ 1
  · rw [abs_le] at h
    rcases show j = -1 ∨ j = 0 ∨ j = 1 by omega with rfl | rfl | rfl <;> norm_num [gram, P, K, C] <;> ring
  simp [gram, P, h]

/-- Arbitrary time pairs and arbitrary diagonal multipliers, including
the exact exterior heat kernel. -/
theorem gram_flip (a b c d : ℝ) (w q : ℤ → ℝ) :
    gram a (-b) c (-d) w q = gram a b c d w q := by
  ext j
  rw [gram_diagonal, gram_diagonal]
  ring

def seed (j : ℤ) : ℝ := if j = 1 then 1 else 0

/-- The first term with one internal transport link, retaining two arbitrary
diagonal propagations. The inner launch uses amplitudes e and f. -/
theorem third_link (a b c d e f : ℝ) (w v : ℤ → ℝ) :
    -K a b (fun j => w j * K c d (fun i => v i * C e f seed i) j) 0 =
      a*c*f*w 4*v 8 + a*d*e*w 4*v (-3) + b*c*e*w (-7)*v (-3) := by
  norm_num [K, C, P, seed]
  ring

/-- Flip the sign of every even coefficient. This preserves the seed and
the entire modal energy history while reversing the center. -/
def phase (j : ℤ) : ℝ := if j % 2 = 0 then -1 else 1

theorem phase_sq (j : ℤ) : phase j ^ 2 = 1 := by unfold phase; split <;> norm_num

theorem phase_K (a b : ℝ) (q : ℤ → ℝ) (j : ℤ) :
    K a (-b) (fun i => phase i * q i) j = phase j * K a b q j := by
  have f (i : ℤ) (h : i % 2 = j % 2) : phase i = phase j := by simp [phase, h]
  have g (i : ℤ) (h : i % 2 ≠ j % 2) : phase i = -phase j := by
    unfold phase
    split_ifs <;> first | norm_num1; done | omega
  rw [K, f (j+4) (by omega), f (j-4) (by omega), g (j+7) (by omega), g (j-7) (by omega)]
  unfold K
  ring

/-- All signed rows on the whole integer ladder. -/
structure Path (T a b : ℝ) where
  q : ℤ → ℝ → ℝ
  start : ∀ j, q j 0 = seed j
  row : ∀ j t, t ∈ Icc 0 T → HasDerivAt (q j)
    (-(j:ℝ)^2 * q j t + K (a * heat T 16 t) (b * heat T 49 t) (fun i => q i t) j) t

def Path.flip {T a b : ℝ} (p : Path T a b) : Path T a (-b) where
  q j t := phase j * p.q j t
  start j := by
    rw [p.start]
    by_cases h : j = 1
    · norm_num [h, phase]
    simp [seed, h]
  row j t h := by
    refine ((p.row j t h).const_mul (phase j)).congr_deriv ?_
    rw [neg_mul b, phase_K _ _ (fun i => p.q i t)]
    ring

theorem Path.same_mass {T a b : ℝ} (p : Path T a b) (t : ℝ) (j : ℤ) :
    p.flip.q j t ^ 2 = p.q j t ^ 2 := by
  simp only [flip, mul_pow, phase_sq, one_mul]

end
end Navier.Shear.Nonlinear.Column.Interference

/-- info: 'Navier.Shear.Nonlinear.Column.Interference.gram_flip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Interference.gram_flip

/-- info: 'Navier.Shear.Nonlinear.Column.Interference.third_link' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Interference.third_link
