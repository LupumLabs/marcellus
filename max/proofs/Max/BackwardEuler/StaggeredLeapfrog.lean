import Max.BackwardEuler.LeapfrogEnergy

/-! # Staggered leapfrog on a discrete complex

Edge fields `e n` live at integer steps and face fields `h n` at the half steps before them.
Faraday's law is imposed strongly on faces and Ampere's law weakly on edges, with step `τ`, a
curl `curl : E → H`, an edge mass `Mε` and a face mass `Mμ`. Eliminating the face field leaves
the squared-curl stiffness `Mμ (curl x) (curl y)` on edges.

* `second_order`: a staggered trajectory satisfies `LeapfrogEnergy.Steps` with squared step
  `τ * τ`, the squared-curl stiffness and the difference of consecutive loads as residual.
* `staggered_of_steps`: conversely, a load-free second-order trajectory with a Faraday orbit
  that satisfies Ampere's law at the first step is staggered.
* `gauss` and `charge_conserved`: for any `grad` with `curl ∘ grad = 0` and a load that does not
  act on gradients, the pairing of the edge field with every gradient is constant in time.
  Compare `LeapfrogEnergy.drift`, where a second-order trajectory may drift linearly.
* `flux_conserved`: any `div` with `div ∘ curl = 0` is constant on the face field.
* `poynting`: for symmetric masses the staggered energy changes by the load on the sum of
  consecutive edge fields.
* `four_energy`: for symmetric `Mμ` four times the energy is the face mass of the sum of
  consecutive face fields plus the slack form `4 Mε - τ τ K` on the edge field.
* `electric_bound`: without a load, for symmetric masses, a slack with margin `ε` and a
  nonnegative face mass bound `ε Mε (e n) (e n)` by four times the initial energy. No coercivity
  of the stiffness is used.
* `unbounded_at_cfl`: on an eigenvector `v` with `0 ≤ Mε v v` and `τ τ λ ≥ 4` the staggered
  scheme has a load-free trajectory whose edge mass at step `n` is at least `n^2 Mε v v`.
* `energy_neg_of_slack_fails`: for symmetric masses, if the slack form is negative at `e 0` and
  `h 1 + h 0 = 0`, the load-free energy is negative at every step. `Negative.energy_eq` exhibits
  such a trajectory in one coordinate, with energy `-3` at every step.
-/

namespace Max.StaggeredLeapfrog

set_option autoImplicit false

open LinearMap (BilinForm)
open Module (Dual)
open LeapfrogEnergy (Steps amp)

variable {K E H : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup H] [Module K H]

/-- The squared-curl stiffness on edge fields. -/
def stiffness (Mμ : BilinForm K H) (curl : E →ₗ[K] H) : BilinForm K E := Mμ.compl₁₂ curl curl

theorem stiffness_apply (Mμ : BilinForm K H) (curl : E →ₗ[K] H) (x y : E) :
    stiffness Mμ curl x y = Mμ (curl x) (curl y) := rfl

theorem stiffness_isSymm {Mμ : BilinForm K H} (hμ : Mμ.IsSymm) (curl : E →ₗ[K] H) :
    (stiffness Mμ curl).IsSymm :=
  ⟨fun x y => by rw [stiffness_apply, stiffness_apply, hμ.eq]⟩

/-- Staggered leapfrog with step `τ` and edge load covector `j n`. -/
structure Staggered (Mε : BilinForm K E) (Mμ : BilinForm K H) (curl : E →ₗ[K] H) (τ : K)
    (e : ℕ → E) (h : ℕ → H) (j : ℕ → Dual K E) : Prop where
  /-- Faraday's law, strongly on faces. -/
  faraday : ∀ n, h (n + 1) = h n - τ • curl (e n)
  /-- Ampere's law, weakly on edges. -/
  ampere : ∀ n w, Mε (e (n + 1) - e n) w = τ * Mμ (h (n + 1)) (curl w) + j n w

/-- The staggered energy at step `n`: edge mass plus the face mass across the step. -/
def energy (Mε : BilinForm K E) (Mμ : BilinForm K H) (e : ℕ → E) (h : ℕ → H) (n : ℕ) : K :=
  Mε (e n) (e n) + Mμ (h (n + 1)) (h n)

section Identities

variable {Mε : BilinForm K E} {Mμ : BilinForm K H} {curl : E →ₗ[K] H} {τ : K} {e : ℕ → E}
  {h : ℕ → H} {j : ℕ → Dual K E}

/-- Eliminating the face field gives the second-order scheme with the squared-curl stiffness.
Its residual is the difference of consecutive loads. -/
theorem second_order (s : Staggered Mε Mμ curl τ e h j) :
    Steps Mε (stiffness Mμ curl) (τ * τ) e fun n => j (n + 1) - j n := by
  intro n w
  have a₁ : Mε (e (n + 2) - e (n + 1)) w = τ * Mμ (h (n + 2)) (curl w) + j (n + 1) w :=
    s.ampere (n + 1) w
  have a₀ := s.ampere n w
  have f : h (n + 2) = h (n + 1) - τ • curl (e (n + 1)) := s.faraday (n + 1)
  rw [f] at a₁
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    stiffness_apply] at a₁ a₀ ⊢
  linear_combination a₁ - a₀

/-- A load-free second-order trajectory with a Faraday orbit that satisfies Ampere's law at the
first step is a staggered trajectory. -/
theorem staggered_of_steps (steps : Steps Mε (stiffness Mμ curl) (τ * τ) e 0)
    (faraday : ∀ n, h (n + 1) = h n - τ • curl (e n))
    (start : ∀ w, Mε (e 1 - e 0) w = τ * Mμ (h 1) (curl w)) :
    Staggered Mε Mμ curl τ e h 0 := by
  refine ⟨faraday, fun n w => ?_⟩
  induction n with
  | zero => rw [Pi.zero_apply, LinearMap.zero_apply, add_zero]; exact start w
  | succ n ih =>
    have st := steps n w
    have f : h (n + 2) = h (n + 1) - τ • curl (e (n + 1)) := faraday (n + 1)
    change Mε (e (n + 2) - e (n + 1)) w = τ * Mμ (h (n + 2)) (curl w) + (0 : Dual K E) w
    rw [f]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      stiffness_apply, Pi.zero_apply, LinearMap.zero_apply, add_zero] at st ih ⊢
    linear_combination st + ih

/-- Discrete Gauss law. Against a gradient the edge field changes only by the load. -/
theorem gauss {Φ : Type*} [AddCommGroup Φ] [Module K Φ] (s : Staggered Mε Mμ curl τ e h j)
    {grad : Φ →ₗ[K] E} (complex : curl ∘ₗ grad = 0) (n : ℕ) (φ : Φ) :
    Mε (e (n + 1) - e n) (grad φ) = j n (grad φ) := by
  have := s.ampere n (grad φ)
  have zero : curl (grad φ) = 0 := LinearMap.congr_fun complex φ
  rwa [zero, map_zero, mul_zero, zero_add] at this

/-- Charge conservation. If the load does not act on gradients, the pairing of the edge field
with every gradient keeps its initial value. -/
theorem charge_conserved {Φ : Type*} [AddCommGroup Φ] [Module K Φ]
    (s : Staggered Mε Mμ curl τ e h j) {grad : Φ →ₗ[K] E} (complex : curl ∘ₗ grad = 0)
    (free : ∀ n φ, j n (grad φ) = 0) (n : ℕ) (φ : Φ) :
    Mε (e n) (grad φ) = Mε (e 0) (grad φ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := gauss s complex n φ
    rw [free, map_sub, LinearMap.sub_apply, sub_eq_zero] at this
    rw [this, ih]

/-- Flux conservation. A divergence that annihilates the curl is constant on the face field. -/
theorem flux_conserved {Q : Type*} [AddCommGroup Q] [Module K Q]
    (s : Staggered Mε Mμ curl τ e h j) {div : H →ₗ[K] Q} (complex : div ∘ₗ curl = 0) (n : ℕ) :
    div (h n) = div (h 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have zero : div (curl (e n)) = 0 := LinearMap.congr_fun complex (e n)
    rw [s.faraday n, map_sub, map_smul, zero, smul_zero, sub_zero, ih]

/-- The energy identity of one step, for any vectors. -/
theorem energy_identity (hε : Mε.IsSymm) (hμ : Mμ.IsSymm) (curl : E →ₗ[K] H) (τ : K) (a b : E)
    (g : H) (load : K)
    (ampere : Mε (b - a) (b + a) = τ * Mμ (g - τ • curl a) (curl (b + a)) + load) :
    (Mε b b + Mμ (g - τ • curl a - τ • curl b) (g - τ • curl a)) -
      (Mε a a + Mμ (g - τ • curl a) g) = load := by
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hε.eq a b, hμ.eq (curl a) g, hμ.eq (curl b) g, hμ.eq (curl b) (curl a)] at ampere ⊢
  linear_combination ampere

/-- Discrete Poynting balance. For symmetric masses the energy changes by the load on the sum of
the two edge fields. -/
theorem poynting (hε : Mε.IsSymm) (hμ : Mμ.IsSymm) (s : Staggered Mε Mμ curl τ e h j) (n : ℕ) :
    energy Mε Mμ e h (n + 1) - energy Mε Mμ e h n = j n (e (n + 1) + e n) := by
  have f₀ := s.faraday n
  have f₁ : h (n + 2) = h (n + 1) - τ • curl (e (n + 1)) := s.faraday (n + 1)
  have key := energy_identity hε hμ curl τ (e n) (e (n + 1)) (h n) (j n (e (n + 1) + e n))
    (by rw [← f₀]; exact s.ampere n _)
  change (Mε (e (n + 1)) (e (n + 1)) + Mμ (h (n + 2)) (h (n + 1))) -
    (Mε (e n) (e n) + Mμ (h (n + 1)) (h n)) = _
  rw [f₁, f₀]
  exact key

/-- Without a load, for symmetric masses, the staggered energy is conserved. -/
theorem energy_conserved (hε : Mε.IsSymm) (hμ : Mμ.IsSymm) (s : Staggered Mε Mμ curl τ e h 0)
    (n : ℕ) : energy Mε Mμ e h n = energy Mε Mμ e h 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := poynting hε hμ s n
    rw [Pi.zero_apply, LinearMap.zero_apply, sub_eq_zero] at this
    rw [this, ih]

/-- For symmetric `Mμ`, four times the energy is the face mass of the sum of the two face fields
plus the slack form on the edge field. -/
theorem four_energy (hμ : Mμ.IsSymm) (s : Staggered Mε Mμ curl τ e h j) (n : ℕ) :
    4 * energy Mε Mμ e h n =
      Mμ (h (n + 1) + h n) (h (n + 1) + h n) +
        (4 * Mε (e n) (e n) - τ * τ * stiffness Mμ curl (e n) (e n)) := by
  unfold energy
  rw [s.faraday n, stiffness_apply]
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hμ.eq (curl (e n)) (h n)]
  ring

/-- For symmetric `Mμ` and any load, a start with opposite consecutive face fields has as initial
energy a quarter of the slack form at the edge field. -/
theorem energy_of_start (hμ : Mμ.IsSymm)
    (s : Staggered Mε Mμ curl τ e h j) (start : h 1 + h 0 = 0) :
    4 * energy Mε Mμ e h 0 = 4 * Mε (e 0) (e 0) - τ * τ * stiffness Mμ curl (e 0) (e 0) := by
  rw [four_energy hμ s 0, zero_add, start]
  simp

end Identities

section Stability

variable [LinearOrder K] [IsStrictOrderedRing K] {Mε : BilinForm K E} {Mμ : BilinForm K H}
  {curl : E →ₗ[K] H} {τ : K} {e : ℕ → E} {h : ℕ → H}

/-- Without a load, for symmetric masses, a slack with margin `ε` and a nonnegative face mass
bound `ε Mε (e n) (e n)` by four times the initial energy at every step. -/
theorem electric_bound (hε : Mε.IsSymm) (hμ : Mμ.IsSymm) (s : Staggered Mε Mμ curl τ e h 0)
    (magnetic : ∀ x, 0 ≤ Mμ x x) {ε : K}
    (slack : ∀ x, ε * Mε x x ≤ 4 * Mε x x - τ * τ * stiffness Mμ curl x x) (n : ℕ) :
    ε * Mε (e n) (e n) ≤ 4 * energy Mε Mμ e h 0 := by
  have four := four_energy hμ s n
  rw [energy_conserved hε hμ s n] at four
  linarith [slack (e n), magnetic (h (n + 1) + h n)]

/-- Without a load, for symmetric masses, a semidefinite slack bounds the face mass of every sum
of consecutive face fields by four times the initial energy. -/
theorem magnetic_bound (hε : Mε.IsSymm) (hμ : Mμ.IsSymm) (s : Staggered Mε Mμ curl τ e h 0)
    (slack : ∀ x, 0 ≤ 4 * Mε x x - τ * τ * stiffness Mμ curl x x) (n : ℕ) :
    Mμ (h (n + 1) + h n) (h (n + 1) + h n) ≤ 4 * energy Mε Mμ e h 0 := by
  have four := four_energy hμ s n
  rw [energy_conserved hε hμ s n] at four
  linarith [slack (e n)]

/-- Without the slack the energy can be negative. For symmetric masses, if the slack form is
negative at `e 0` and `h 1 + h 0 = 0`, the load-free energy is negative at every step. -/
theorem energy_neg_of_slack_fails (hε : Mε.IsSymm) (hμ : Mμ.IsSymm)
    (s : Staggered Mε Mμ curl τ e h 0) (start : h 1 + h 0 = 0)
    (fails : 4 * Mε (e 0) (e 0) - τ * τ * stiffness Mμ curl (e 0) (e 0) < 0) (n : ℕ) :
    energy Mε Mμ e h n < 0 := by
  rw [energy_conserved hε hμ s n]
  linarith [energy_of_start hμ s start]

end Stability

/-- The face fields generated by Faraday's law from an initial face field. -/
def faradayOrbit (curl : E →ₗ[K] H) (τ : K) (e : ℕ → E) (h₀ : H) : ℕ → H
  | 0 => h₀
  | n + 1 => faradayOrbit curl τ e h₀ n - τ • curl (e n)

section Sharp

variable [LinearOrder K] [IsStrictOrderedRing K] {Mε : BilinForm K E} {Mμ : BilinForm K H}
  {curl : E →ₗ[K] H} {τ lam : K} {v : E}

/-- Sharpness of the step bound for the staggered scheme. On an eigenvector `v` of the
squared-curl stiffness with `0 ≤ Mε v v` and `τ τ λ ≥ 4` there is a load-free staggered
trajectory whose edge mass at step `n` is at least `n^2 Mε v v`. Its face fields are the Faraday
orbit of `(τ λ)⁻¹ curl v`. The lower bound says nothing when `Mε v v = 0`. -/
theorem unbounded_at_cfl (eig : ∀ w, stiffness Mμ curl v w = lam * Mε v w) (mass : 0 ≤ Mε v v)
    (violated : 4 ≤ τ * τ * lam) :
    ∃ (e : ℕ → E) (h : ℕ → H), Staggered Mε Mμ curl τ e h 0 ∧
      ∀ n : ℕ, (n : K) ^ 2 * Mε v v ≤ Mε (e n) (e n) := by
  have scale : τ * lam ≠ 0 := by
    intro zero
    have : τ * τ * lam = 0 := by rw [mul_assoc, zero, mul_zero]
    linarith
  let e : ℕ → E := fun n => amp (τ * τ * lam) n • v
  let h : ℕ → H := faradayOrbit curl τ e ((τ * lam)⁻¹ • curl v)
  refine ⟨e, h, staggered_of_steps (LeapfrogEnergy.mode_steps eig) (fun n => rfl) fun w => ?_,
    fun n => ?_⟩
  · have first : h 1 = (τ * lam)⁻¹ • curl v := by
      change (τ * lam)⁻¹ • curl v - τ • curl ((0 : K) • v) = _
      rw [zero_smul, map_zero, smul_zero, sub_zero]
    have step : e 1 - e 0 = v := by
      change (1 : K) • v - (0 : K) • v = v
      rw [one_smul, zero_smul, sub_zero]
    have eigen := eig w
    have hτ : τ ≠ 0 := left_ne_zero_of_mul scale
    have hlam : lam ≠ 0 := right_ne_zero_of_mul scale
    rw [stiffness_apply] at eigen
    rw [first, step, map_smul, LinearMap.smul_apply, smul_eq_mul, eigen]
    field_simp
  · change (n : K) ^ 2 * Mε v v ≤ Mε (amp (τ * τ * lam) n • v) (amp (τ * τ * lam) n • v)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← sq, LeapfrogEnergy.amp_sq]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg n) (LeapfrogEnergy.le_mag violated n) 2) mass

end Sharp

/-! ## A negative energy

One coordinate with unit edge and face mass, the identity curl and step `4`. The slack form is
`4 - 16 = -12` times the square, and the start `e 0 = 1`, `h 0 = 2` has `h 1 = -2`. -/

namespace Negative

open LeapfrogEnergy.Marginal (unit unit_apply)

/-- Edge and face values. Faraday's law updates the face, then Ampere's law the edge. -/
def orbit : ℕ → ℚ × ℚ
  | 0 => (1, 2)
  | n + 1 => ((orbit n).1 + 4 * ((orbit n).2 - 4 * (orbit n).1), (orbit n).2 - 4 * (orbit n).1)

theorem staggered :
    Staggered unit unit LinearMap.id 4 (fun n => (orbit n).1) (fun n => (orbit n).2) 0 where
  faraday n := by simp [orbit, smul_eq_mul]
  ampere n w := by
    simp only [orbit, unit_apply, LinearMap.id_apply, Pi.zero_apply, LinearMap.zero_apply,
      add_zero]
    ring

/-- The load-free energy is `-3` at every step, a quarter of the slack form `-12` at `e 0 = 1`. -/
theorem energy_eq (n : ℕ) :
    energy unit unit (fun n => (orbit n).1) (fun n => (orbit n).2) n = -3 := by
  have symm : unit.IsSymm := ⟨fun a b => by rw [unit_apply, unit_apply, mul_comm]⟩
  rw [energy_conserved symm symm staggered n]
  norm_num [energy, orbit, unit_apply]

end Negative

/--
info: 'Max.StaggeredLeapfrog.second_order' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms second_order

/--
info: 'Max.StaggeredLeapfrog.charge_conserved' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms charge_conserved

/--
info: 'Max.StaggeredLeapfrog.poynting' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms poynting

/--
info: 'Max.StaggeredLeapfrog.electric_bound' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms electric_bound

/--
info: 'Max.StaggeredLeapfrog.unbounded_at_cfl' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unbounded_at_cfl

/--
info: 'Max.StaggeredLeapfrog.energy_neg_of_slack_fails' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms energy_neg_of_slack_fails

/--
info: 'Max.StaggeredLeapfrog.Negative.energy_eq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Negative.energy_eq

end Max.StaggeredLeapfrog
