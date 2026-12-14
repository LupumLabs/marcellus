import Max.Whitney.StationaryRelation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Leapfrog energy and the sharp step bound

The leapfrog scheme for a mass form `M` and a stiffness form `K` with squared step `c` is
`M (u (n+2) - 2 u (n+1) + u n) + c K (u (n+1)) = ρ n` in weak form. This file fixes the exact
identities a certified wave layer can rest on. Nothing here uses a norm, a limit or a square
root.

* `energy_step`: for symmetric forms the discrete energy changes by the residual paired with the
  centered displacement. With no residual it is conserved. With a port load this is the discrete
  power balance, and with a rounding residual it is an exact defect ledger.
* `four_energy`: four times the energy is the slack form `4M - cK` on the step plus `cK` on the
  sum. Without a residual, a positive semidefinite slack bounds `cK` on every consecutive sum by
  the initial energy (`sum_bound`), and a slack margin `ε` bounds `ε M` on every step
  (`step_bound`).
* `field_bound`: for residual-free trajectories of symmetric forms with nonnegative mass, a slack
  margin `ε ≥ 0` and a coercivity constant `κ ≥ 0` bound `ε κ` times the mass of two consecutive
  fields by the initial energy. This bounds the field for all time when `ε κ > 0`.
  `Static.coercivity_necessary`: in one coordinate with zero stiffness the slack has margin `4`,
  no positive coercivity constant exists, and a residual-free trajectory of energy one at every
  step is unbounded.
* `gauss` and `drift`: pairings with a static field that the residual does not load move linearly
  in time, at a rate fixed by the initial step. `drift_mass`: for positive semidefinite `M` the
  square of that pairing is at most `M (u n) (u n) M g g`.
* `unbounded_at_cfl`: on an eigenvector `v` with `0 ≤ M v v` and `c λ ≥ 4` one residual-free
  trajectory has initial energy `M v v` and mass at least `n^2 M v v` at step `n`.
  `Marginal.unbounded` is the case `c λ = 4` in one coordinate: the slack is zero, the energy is
  one at every step, and the field is unbounded. A semidefinite slack therefore does not bound
  the field.
* `oscillator_bounded` and `amp_bounded`: over an ordered field every scalar oscillator with
  parameter `m` satisfies `m (4 - m) a_n^2 ≤ 4 I` with `I` its invariant, which bounds it when
  `0 < m < 4`. `mode_bounded` transfers this to every mode trajectory on an eigenvector.
  `mode_dichotomy`: over an Archimedean field the mode started from `0, v` on an eigenvector of
  positive mass is bounded if and only if `0 < c λ < 4`. `slack_on_mode_iff`: on such an
  eigenvector a slack with a positive margin exists if and only if `c λ < 4`.
* `harmonic_lift`: a stationary port pair of the pencil at shift `ω` is an exact forced leapfrog
  trajectory whose scalar amplitude oscillates at the warped parameter `c ω`.
-/

namespace Max.LeapfrogEnergy

set_option autoImplicit false

open LinearMap (BilinForm)
open Module (Dual)
open StationaryRelation (pencil pencil_apply)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Leapfrog in weak form with squared step `c` and residual covector `ρ n` at step `n`. -/
def Steps (M Kf : BilinForm K V) (c : K) (u : ℕ → V) (ρ : ℕ → Dual K V) : Prop :=
  ∀ n w, M (u (n + 2) - u (n + 1) - (u (n + 1) - u n)) w + c * Kf (u (n + 1)) w = ρ n w

/-- The modified leapfrog energy between steps `n` and `n + 1`: the mass of the step plus `c`
times the stiffness pairing of the two consecutive fields. For `c > 0`, dividing by `2 c` gives
the usual normalization. The stiffness term is a cross-step pairing and not the stiffness energy
of either field, so this invariant differs from kinetic plus potential energy and can stay
constant while the mass of the step grows (`Marginal.unbounded`). -/
def energy (M Kf : BilinForm K V) (c : K) (u : ℕ → V) (n : ℕ) : K :=
  M (u (n + 1) - u n) (u (n + 1) - u n) + c * Kf (u (n + 1)) (u n)

section Identities

variable {M Kf : BilinForm K V} {c : K} {u : ℕ → V} {ρ : ℕ → Dual K V}

/-- The three-level identity behind conservation, for any three vectors. -/
theorem energy_identity (hM : M.IsSymm) (hK : Kf.IsSymm) (c : K) (a b d : V) :
    (M (d - b) (d - b) + c * Kf d b) - (M (b - a) (b - a) + c * Kf b a) =
      M (d - b - (b - a)) (d - a) + c * Kf b (d - a) := by
  simp only [map_sub, LinearMap.sub_apply, hM.eq a b, hM.eq a d, hM.eq b d, hK.eq b d]
  ring

/-- Energy balance of one step. The change is the residual on the centered displacement. -/
theorem energy_step (hM : M.IsSymm) (hK : Kf.IsSymm) (h : Steps M Kf c u ρ) (n : ℕ) :
    energy M Kf c u (n + 1) - energy M Kf c u n = ρ n (u (n + 2) - u n) := by
  rw [← h n]
  exact energy_identity hM hK c (u n) (u (n + 1)) (u (n + 2))

/-- Without a residual the energy is conserved. -/
theorem energy_conserved (hM : M.IsSymm) (hK : Kf.IsSymm) (h : Steps M Kf c u 0) (n : ℕ) :
    energy M Kf c u n = energy M Kf c u 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := energy_step hM hK h n
    rw [Pi.zero_apply, LinearMap.zero_apply, sub_eq_zero] at this
    rw [this, ih]

/-- The defect ledger. The total energy change is the sum of the residual pairings. -/
theorem energy_telescope (hM : M.IsSymm) (hK : Kf.IsSymm) (h : Steps M Kf c u ρ) (N : ℕ) :
    energy M Kf c u N - energy M Kf c u 0 =
      ∑ n ∈ Finset.range N, ρ n (u (n + 2) - u n) := by
  rw [← Finset.sum_range_sub (energy M Kf c u) N]
  exact Finset.sum_congr rfl fun n _ => energy_step hM hK h n

/-- Discrete power balance. A load applied through a port trace changes the energy by the load
on the centered port displacement. -/
theorem port_power {P : Type*} [AddCommGroup P] [Module K P] (hM : M.IsSymm) (hK : Kf.IsSymm)
    {T : V →ₗ[K] P} {f : ℕ → Dual K P} (h : Steps M Kf c u fun n => f n ∘ₗ T) (n : ℕ) :
    energy M Kf c u (n + 1) - energy M Kf c u n = f n (T (u (n + 2)) - T (u n)) := by
  rw [energy_step hM hK h n, LinearMap.comp_apply, map_sub]

/-- Four times the energy is the slack form on the step plus the stiffness on the sum. -/
theorem four_energy (hK : Kf.IsSymm) (M : BilinForm K V) (c : K) (u : ℕ → V) (n : ℕ) :
    4 * energy M Kf c u n =
      (4 * M (u (n + 1) - u n) (u (n + 1) - u n) -
          c * Kf (u (n + 1) - u n) (u (n + 1) - u n)) +
        c * Kf (u (n + 1) + u n) (u (n + 1) + u n) := by
  simp only [energy, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
    hK.eq (u n) (u (n + 1))]
  ring

/-- The parallelogram law, relating two consecutive fields to their sum and step. -/
theorem parallelogram (M : BilinForm K V) (a b : V) :
    2 * (M b b + M a a) = M (b + a) (b + a) + M (b - a) (b - a) := by
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
  ring

/-- Pairings of the step with a static field are constant when the residual does not load it. -/
theorem gauss (h : Steps M Kf c u ρ) {g : V} (static : ∀ x, Kf x g = 0)
    (free : ∀ n, ρ n g = 0) (n : ℕ) : M (u (n + 1) - u n) g = M (u 1 - u 0) g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := h n g
    rw [static, mul_zero, add_zero, free, map_sub, LinearMap.sub_apply, sub_eq_zero] at this
    rw [this, ih]

/-- A static component moves linearly in time at the rate set by the initial step. -/
theorem drift (h : Steps M Kf c u ρ) {g : V} (static : ∀ x, Kf x g = 0)
    (free : ∀ n, ρ n g = 0) (n : ℕ) : M (u n) g = M (u 0) g + n * M (u 1 - u 0) g := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := gauss h static free n
    rw [map_sub, LinearMap.sub_apply] at this
    push_cast
    linear_combination this + ih

end Identities

section Stability

variable [LinearOrder K] [IsStrictOrderedRing K] {M Kf : BilinForm K V} {c : K} {u : ℕ → V}

/-- Without a residual, for symmetric forms, a semidefinite slack bounds the scaled stiffness of
every consecutive sum by four times the initial energy. -/
theorem sum_bound (hM : M.IsSymm) (hK : Kf.IsSymm) (h : Steps M Kf c u 0)
    (slack : ∀ x, 0 ≤ 4 * M x x - c * Kf x x) (n : ℕ) :
    c * Kf (u (n + 1) + u n) (u (n + 1) + u n) ≤ 4 * energy M Kf c u 0 := by
  have four := four_energy hK M c u n
  rw [energy_conserved hM hK h n] at four
  linarith [slack (u (n + 1) - u n)]

/-- Without a residual, for symmetric forms with nonnegative scaled stiffness, a slack with margin
`ε` bounds `ε` times the mass of every step by four times the initial energy. -/
theorem step_bound (hM : M.IsSymm) (hK : Kf.IsSymm) (h : Steps M Kf c u 0)
    (stiff : ∀ x, 0 ≤ c * Kf x x) {ε : K} (slack : ∀ x, ε * M x x ≤ 4 * M x x - c * Kf x x)
    (n : ℕ) : ε * M (u (n + 1) - u n) (u (n + 1) - u n) ≤ 4 * energy M Kf c u 0 := by
  have four := four_energy hK M c u n
  rw [energy_conserved hM hK h n] at four
  linarith [slack (u (n + 1) - u n), stiff (u (n + 1) + u n)]

/-- All-time field bound. Without a residual, for symmetric forms and nonnegative mass, a slack
margin `ε ≥ 0` and a coercivity constant `κ ≥ 0` of the scaled stiffness bound `ε κ` times the
mass of every pair of consecutive fields by `ε + κ` times four times the initial energy. -/
theorem field_bound (hM : M.IsSymm) (hK : Kf.IsSymm) (h : Steps M Kf c u 0) {ε κ : K}
    (hε : 0 ≤ ε) (hκ : 0 ≤ κ) (slack : ∀ x, ε * M x x ≤ 4 * M x x - c * Kf x x)
    (coercive : ∀ x, κ * M x x ≤ c * Kf x x) (mass : ∀ x, 0 ≤ M x x) (n : ℕ) :
    ε * κ * (2 * (M (u (n + 1)) (u (n + 1)) + M (u n) (u n))) ≤
      (ε + κ) * (4 * energy M Kf c u 0) := by
  have stiff : ∀ x, 0 ≤ c * Kf x x := fun x => (mul_nonneg hκ (mass x)).trans (coercive x)
  have slack₀ : ∀ x, 0 ≤ 4 * M x x - c * Kf x x := fun x =>
    (mul_nonneg hε (mass x)).trans (slack x)
  have step := mul_le_mul_of_nonneg_left (step_bound hM hK h stiff slack n) hκ
  have sum := mul_le_mul_of_nonneg_left
    ((coercive _).trans (sum_bound hM hK h slack₀ n)) hε
  rw [parallelogram]
  linarith

/-- The mass side of `drift`. For positive semidefinite `M` the Cauchy-Schwarz bound turns the
linear motion of the pairing with a static field `g`, which the residual does not load, into
`(M (u 0) g + n M (u 1 - u 0) g)^2 ≤ M (u n) (u n) M g g`. -/
theorem drift_mass {ρ : ℕ → Dual K V} (hM : M.IsPosSemidef) (h : Steps M Kf c u ρ) {g : V}
    (static : ∀ x, Kf x g = 0) (free : ∀ n, ρ n g = 0) (n : ℕ) :
    (M (u 0) g + n * M (u 1 - u 0) g) ^ 2 ≤ M (u n) (u n) * M g g := by
  rw [← drift h static free n]
  exact WorkCurlBudget.pairing_sq_le_energy hM (u n) g

end Stability

section Static

variable {M Kf : BilinForm K V} {c : K} {g : V}

/-- For symmetric `K` a static field `g` drifts at unit rate: `n • g` is a residual-free
trajectory. -/
theorem static_steps (hK : Kf.IsSymm) (static : ∀ x, Kf x g = 0) :
    Steps M Kf c (fun n => (n : K) • g) 0 := by
  intro n w
  have zero : Kf g w = 0 := by rw [hK.eq]; exact static w
  simp only [← sub_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, zero, Pi.zero_apply,
    LinearMap.zero_apply]
  push_cast
  ring

/-- The drift of a static field has energy `M g g` at every step. -/
theorem static_energy (static : ∀ x, Kf x g = 0) (n : ℕ) :
    energy M Kf c (fun n => (n : K) • g) n = M g g := by
  simp only [energy, ← sub_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, static]
  push_cast
  ring

/-- The drift of a static field has mass `n^2 M g g` at step `n`. -/
theorem static_mass (n : ℕ) : M ((n : K) • g) ((n : K) • g) = (n : K) ^ 2 * M g g := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

end Static

/-! ## One mode -/

/-- A scalar leapfrog oscillator with parameter `m`, the squared step times an eigenvalue. -/
def Oscillates (m : K) (a : ℕ → K) : Prop :=
  ∀ n, a (n + 2) - a (n + 1) - (a (n + 1) - a n) + m * a (n + 1) = 0

/-- The scalar energy of an oscillator between steps `n` and `n + 1`. -/
def invariant (m : K) (a : ℕ → K) (n : ℕ) : K :=
  (a (n + 1) - a n) ^ 2 + m * (a (n + 1) * a n)

/-- An oscillator keeps its scalar energy. -/
theorem invariant_const {m : K} {a : ℕ → K} (osc : Oscillates m a) :
    ∀ n, invariant m a n = invariant m a 0
  | 0 => rfl
  | n + 1 => by
    rw [← invariant_const osc n]
    have step := osc n
    unfold invariant
    have next : a (n + 2) = (2 - m) * a (n + 1) - a n := by linear_combination step
    rw [next]
    ring

/-- Over an ordered field every oscillator satisfies `m (4 - m) a_n^2 ≤ 4 I` with `I` its scalar
energy, for every `m`. With `s` and `d` the sum and difference of two consecutive values,
`16 I` minus `4 m (4 - m) a_n^2` is the square `(m s + (4 - m) d)^2`. -/
theorem oscillator_bounded [LinearOrder K] [IsStrictOrderedRing K] {m : K} {a : ℕ → K}
    (osc : Oscillates m a) (n : ℕ) : m * (4 - m) * a n ^ 2 ≤ 4 * invariant m a 0 := by
  rw [← invariant_const osc n]
  unfold invariant
  nlinarith [sq_nonneg (m * (a (n + 1) + a n) + (4 - m) * (a (n + 1) - a n))]

/-- Amplitude of one mode started from `0, 1`, with `m` the squared step times the eigenvalue. -/
def amp (m : K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | n + 2 => (2 - m) * amp m (n + 1) - amp m n

/-- The amplitude with its alternating sign removed. -/
def mag (m : K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | n + 2 => (m - 2) * mag m (n + 1) - mag m n

/-- The amplitude is a scalar leapfrog oscillator. -/
theorem amp_oscillates (m : K) : Oscillates m (amp m) := fun n => by
  change (2 - m) * amp m (n + 1) - amp m n - amp m (n + 1) - (amp m (n + 1) - amp m n) +
    m * amp m (n + 1) = 0
  ring

theorem amp_eq_mag (m : K) : ∀ n, amp m n = (-1) ^ (n + 1) * mag m n
  | 0 => by simp [amp, mag]
  | 1 => by simp [amp, mag]
  | n + 2 => by
    change (2 - m) * amp m (n + 1) - amp m n =
      (-1) ^ (n + 2 + 1) * ((m - 2) * mag m (n + 1) - mag m n)
    rw [amp_eq_mag m (n + 1), amp_eq_mag m n]
    ring

theorem amp_sq (m : K) (n : ℕ) : amp m n ^ 2 = mag m n ^ 2 := by
  rw [amp_eq_mag, mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The scalar energy of the mode is one at every step. -/
theorem amp_invariant (m : K) (n : ℕ) :
    (amp m (n + 1) - amp m n) ^ 2 + m * (amp m (n + 1) * amp m n) = 1 := by
  have := invariant_const (amp_oscillates m) n
  unfold invariant at this
  rw [this]
  simp [amp]

/-- Any oscillator with parameter `c λ` along an eigenvector `v` is a residual-free trajectory. -/
theorem oscillator_steps {M Kf : BilinForm K V} {c lam : K} {v : V} {a : ℕ → K}
    (eig : ∀ w, Kf v w = lam * M v w) (osc : Oscillates (c * lam) a) :
    Steps M Kf c (fun n => a n • v) 0 := by
  intro n w
  have step := osc n
  simp only [← sub_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, eig, Pi.zero_apply,
    LinearMap.zero_apply]
  linear_combination M v w * step

/-- A mode on an eigenvector is a leapfrog trajectory. -/
theorem mode_steps {M Kf : BilinForm K V} {c lam : K} {v : V}
    (eig : ∀ w, Kf v w = lam * M v w) :
    Steps M Kf c (fun n => amp (c * lam) n • v) 0 :=
  oscillator_steps eig (amp_oscillates (c * lam))

section Sharp

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem mag_growth {m : K} (hm : 4 ≤ m) : ∀ n, 0 ≤ mag m n ∧ mag m n + 1 ≤ mag m (n + 1)
  | 0 => by simp [mag]
  | n + 1 => by
    obtain ⟨nonneg, inc⟩ := mag_growth hm n
    have next : 0 ≤ mag m (n + 1) := by linarith
    refine ⟨next, ?_⟩
    change mag m (n + 1) + 1 ≤ (m - 2) * mag m (n + 1) - mag m n
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) next]

/-- At or above the step bound the magnitude grows at least linearly. -/
theorem le_mag {m : K} (hm : 4 ≤ m) (n : ℕ) : (n : K) ≤ mag m n := by
  induction n with
  | zero => simp [mag]
  | succ n ih =>
    push_cast
    linarith [(mag_growth hm n).2]

theorem amp_growth {m : K} (hm : m ≤ 0) : ∀ n, 0 ≤ amp m n ∧ amp m n + 1 ≤ amp m (n + 1)
  | 0 => by simp [amp]
  | n + 1 => by
    obtain ⟨nonneg, inc⟩ := amp_growth hm n
    have next : 0 ≤ amp m (n + 1) := by linarith
    refine ⟨next, ?_⟩
    change amp m (n + 1) + 1 ≤ (2 - m) * amp m (n + 1) - amp m n
    nlinarith [mul_nonneg (neg_nonneg.mpr hm) next]

/-- With a nonpositive parameter the amplitude grows at least linearly. -/
theorem le_amp_of_nonpos {m : K} (hm : m ≤ 0) (n : ℕ) : (n : K) ≤ amp m n := by
  induction n with
  | zero => simp [amp]
  | succ n ih =>
    push_cast
    linarith [(amp_growth hm n).2]

/-- For every `m` the mode satisfies `m (4 - m) a_n^2 ≤ 4`. For `0 < m < 4` this bounds the
amplitude for all time. -/
theorem amp_bounded (m : K) (n : ℕ) : m * (4 - m) * amp m n ^ 2 ≤ 4 := by
  have := oscillator_bounded (amp_oscillates m) n
  rwa [show invariant m (amp m) 0 = 1 by simp [invariant, amp], mul_one] at this

/-- Sharpness of the step bound. On an eigenvector `v` with `0 ≤ M v v` and `c λ ≥ 4` there is a
residual-free trajectory with initial energy `M v v` whose mass at step `n` is at least
`n^2 M v v`. For symmetric forms the energy stays `M v v` by `energy_conserved`. The lower
bound says nothing when `M v v = 0`; `mode_dichotomy` derives unboundedness for positive mass
over an Archimedean field. -/
theorem unbounded_at_cfl {M Kf : BilinForm K V} {c lam : K} {v : V}
    (eig : ∀ w, Kf v w = lam * M v w) (mass : 0 ≤ M v v) (violated : 4 ≤ c * lam) :
    ∃ u, Steps M Kf c u 0 ∧ energy M Kf c u 0 = M v v ∧
      ∀ n : ℕ, (n : K) ^ 2 * M v v ≤ M (u n) (u n) := by
  refine ⟨fun n => amp (c * lam) n • v, mode_steps eig, ?_, fun n => ?_⟩
  · simp [energy, amp]
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← sq, amp_sq]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg n) (le_mag violated n) 2) mass

/-- Mode trajectories. For an eigenvector `v` with `0 ≤ M v v` and an oscillator `a` with
parameter `m = c λ`, the trajectory `a n • v` is residual-free and satisfies
`m (4 - m) M (u n) (u n) ≤ 4 I M v v`, with `I` the scalar energy of `a`. For `0 < m < 4` this
bounds the mass for all time. -/
theorem mode_bounded {M Kf : BilinForm K V} {c lam : K} {v : V} {a : ℕ → K}
    (eig : ∀ w, Kf v w = lam * M v w) (osc : Oscillates (c * lam) a) (mass : 0 ≤ M v v) :
    Steps M Kf c (fun n => a n • v) 0 ∧ ∀ n, c * lam * (4 - c * lam) * M (a n • v) (a n • v) ≤
      4 * invariant (c * lam) a 0 * M v v := by
  refine ⟨oscillator_steps eig osc, fun n => ?_⟩
  have bound := mul_le_mul_of_nonneg_right (oscillator_bounded osc n) mass
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  linarith

/-- On an eigenvector of positive mass, a strict slack `ε M v v ≤ 4 M v v - c K v v` with
`ε > 0` exists if and only if `c λ < 4`. -/
theorem slack_on_mode_iff {M Kf : BilinForm K V} {c lam : K} {v : V}
    (eig : ∀ w, Kf v w = lam * M v w) (mass : 0 < M v v) :
    (∃ ε, 0 < ε ∧ ε * M v v ≤ 4 * M v v - c * Kf v v) ↔ c * lam < 4 := by
  rw [eig]
  constructor
  · rintro ⟨ε, hε, slack⟩
    nlinarith
  · intro lt
    exact ⟨4 - c * lam, sub_pos.mpr lt, by nlinarith⟩

/-- Step-size dichotomy on one mode. Over an Archimedean field, on an eigenvector of positive
mass, the mode `amp (c λ) n • v` started from `0, v` is a residual-free trajectory, and it is
bounded for all time if and only if `0 < c λ < 4`. The bound is `4 M v v / (c λ (4 - c λ))` by
`mode_bounded`; outside the interval the mass is at least `n^2 M v v`. -/
theorem mode_dichotomy [Archimedean K] {M Kf : BilinForm K V} {c lam : K} {v : V}
    (eig : ∀ w, Kf v w = lam * M v w) (mass : 0 < M v v) :
    Steps M Kf c (fun n => amp (c * lam) n • v) 0 ∧
      ((∃ C, ∀ n, M (amp (c * lam) n • v) (amp (c * lam) n • v) ≤ C) ↔
        0 < c * lam ∧ c * lam < 4) := by
  refine ⟨mode_steps eig, ?_⟩
  have grow : (∀ n : ℕ, (n : K) ^ 2 * M v v ≤ M (amp (c * lam) n • v) (amp (c * lam) n • v)) →
      ¬ ∃ C, ∀ n, M (amp (c * lam) n • v) (amp (c * lam) n • v) ≤ C := by
    rintro growth ⟨C, bound⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (C / M v v)
    have square : (n : K) ≤ (n : K) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    have := (div_lt_iff₀ mass).mp hn
    nlinarith [growth n, bound n]
  constructor
  · intro bounded
    by_contra outside
    refine grow (fun n => ?_) bounded
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← sq]
    refine mul_le_mul_of_nonneg_right ?_ mass.le
    rcases le_or_gt (c * lam) 0 with nonpos | pos
    · exact pow_le_pow_left₀ (Nat.cast_nonneg n) (le_amp_of_nonpos nonpos n) 2
    · rw [amp_sq]
      exact pow_le_pow_left₀ (Nat.cast_nonneg n)
        (le_mag (not_lt.mp fun lt => outside ⟨pos, lt⟩) n) 2
  · rintro ⟨pos, lt⟩
    refine ⟨4 * M v v / (c * lam * (4 - c * lam)), fun n => ?_⟩
    have weight : 0 < c * lam * (4 - c * lam) := mul_pos pos (sub_pos.mpr lt)
    have := (mode_bounded eig (amp_oscillates (c * lam)) mass.le).2 n
    rw [show invariant (c * lam) (amp (c * lam)) 0 = 1 by simp [invariant, amp], mul_one] at this
    rw [le_div_iff₀ weight]
    linarith

end Sharp

section Harmonic

variable {P : Type*} [AddCommGroup P] [Module K P]

/-- Harmonic lift. A stationary port pair of the pencil at shift `ω`, multiplied by any scalar
oscillator with parameter `c ω`, is a leapfrog trajectory driven through the port. The warp
between the oscillator's angle and `ω` is the dispersion of the scheme, and it is exact. -/
theorem harmonic_lift {M Kf : BilinForm K V} {c ω : K} {T : V →ₗ[K] P} {v : V} {φ : Dual K P}
    (stationary : ∀ w, pencil Kf M ω v w = φ (T w)) {a : ℕ → K}
    (oscillates : Oscillates (c * ω) a) :
    Steps M Kf c (fun n => a n • v) fun n => (c * a (n + 1)) • (φ ∘ₗ T) := by
  intro n w
  have stat := stationary w
  have step := oscillates n
  rw [pencil_apply] at stat
  simp only [← sub_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply]
  linear_combination M v w * step + c * a (n + 1) * stat

/-- The mode amplitude drives a harmonic lift at shift `ω`. `amp_bounded` bounds it when
`0 < c ω < 4`, and `le_mag` with `amp_sq` shows growth when `c ω ≥ 4`. -/
theorem harmonic_mode {M Kf : BilinForm K V} {c ω : K} {T : V →ₗ[K] P} {v : V} {φ : Dual K P}
    (stationary : ∀ w, pencil Kf M ω v w = φ (T w)) :
    Steps M Kf c (fun n => amp (c * ω) n • v) fun n => (c * amp (c * ω) (n + 1)) • (φ ∘ₗ T) :=
  harmonic_lift stationary (amp_oscillates (c * ω))

end Harmonic

/-! ## The marginal step

One coordinate with unit mass and unit stiffness at squared step `4`. The slack `4M - cK` is
identically zero, hence positive semidefinite, and the energy is conserved and equal to one. The
field still grows without bound. `field_bound` needs a strict margin for this reason. -/

namespace Marginal

/-- Unit form on one rational coordinate. -/
def unit : BilinForm ℚ ℚ := LinearMap.BilinForm.linMulLin LinearMap.id LinearMap.id

theorem unit_apply (a b : ℚ) : unit a b = a * b := rfl

theorem slack_semidefinite (x : ℚ) : 0 ≤ 4 * unit x x - 4 * unit x x := by
  rw [sub_self]

/-- Counterexample to stability under a semidefinite slack. -/
theorem unbounded :
    ∃ u : ℕ → ℚ, Steps unit unit 4 u 0 ∧ (∀ n, energy unit unit 4 u n = 1) ∧
      ∀ n : ℕ, (n : ℚ) ^ 2 ≤ u n ^ 2 := by
  have symm : unit.IsSymm := ⟨fun a b => by rw [unit_apply, unit_apply, mul_comm]⟩
  obtain ⟨u, steps, initial, growth⟩ := unbounded_at_cfl (M := unit) (Kf := unit) (c := 4)
    (lam := 1) (v := 1) (fun w => by rw [one_mul]) (by rw [unit_apply]; norm_num) (by norm_num)
  refine ⟨u, steps, fun n => ?_, fun n => ?_⟩
  · rw [energy_conserved symm symm steps n, initial, unit_apply, mul_one]
  · have := growth n
    rwa [unit_apply, mul_one, mul_one, unit_apply, ← sq] at this

end Marginal

/-! ## A static mode

One coordinate with unit mass and zero stiffness at unit squared step. The slack `4M - cK` is
`4M`, so the margin `ε = 4` holds, but no positive coercivity constant exists. The static
coordinate drifts at unit rate. -/

namespace Static

open Marginal (unit unit_apply)

/-- Counterexample to `field_bound` without coercivity. Both forms are positive semidefinite, the
slack has margin `4`, no `κ > 0` has `κ M ≤ c K`, and the residual-free drift `u n = n` has energy
one at every step and unbounded mass. -/
theorem coercivity_necessary :
    unit.IsPosSemidef ∧ (0 : BilinForm ℚ ℚ).IsPosSemidef ∧
      (∀ x, 4 * unit x x ≤ 4 * unit x x - 1 * (0 : BilinForm ℚ ℚ) x x) ∧
      (¬ ∃ κ : ℚ, 0 < κ ∧ ∀ x, κ * unit x x ≤ 1 * (0 : BilinForm ℚ ℚ) x x) ∧
      ∃ u : ℕ → ℚ, Steps unit 0 1 u 0 ∧ (∀ n, energy unit 0 1 u n = 1) ∧
        ∀ C : ℚ, ∃ n, C < unit (u n) (u n) := by
  have symm : unit.IsSymm := ⟨fun a b => by rw [unit_apply, unit_apply, mul_comm]⟩
  have static : ∀ x : ℚ, (0 : BilinForm ℚ ℚ) x 1 = 0 := fun _ => rfl
  refine ⟨⟨symm, ⟨fun x => by rw [unit_apply]; exact mul_self_nonneg x⟩⟩,
    LinearMap.BilinForm.isPosSemidef_zero, fun x => by simp, ?_, ?_⟩
  · rintro ⟨κ, hκ, coercive⟩
    have := coercive 1
    rw [unit_apply, LinearMap.zero_apply, LinearMap.zero_apply] at this
    linarith
  · refine ⟨fun n => (n : ℚ) • 1, static_steps LinearMap.BilinForm.isSymm_zero static,
      fun n => by rw [static_energy static, unit_apply, one_mul], fun C => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    refine ⟨n, ?_⟩
    rw [static_mass, unit_apply, mul_one, mul_one]
    have square : (n : ℚ) ≤ (n : ℚ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    linarith

end Static

/--
info: 'Max.LeapfrogEnergy.energy_telescope' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms energy_telescope

/--
info: 'Max.LeapfrogEnergy.field_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms field_bound

/--
info: 'Max.LeapfrogEnergy.unbounded_at_cfl' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unbounded_at_cfl

/--
info: 'Max.LeapfrogEnergy.harmonic_lift' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms harmonic_lift

/--
info: 'Max.LeapfrogEnergy.Marginal.unbounded' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Marginal.unbounded

/--
info: 'Max.LeapfrogEnergy.mode_dichotomy' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mode_dichotomy

/--
info: 'Max.LeapfrogEnergy.Static.coercivity_necessary' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Static.coercivity_necessary

end Max.LeapfrogEnergy
