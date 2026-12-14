import Max.BackwardEuler.RecurrentStepCertificate
import Max.Remeshing.RemeshingObservationMemory

/-!
# Observations of a declared original trajectory

A path carries the original actions and their checked factors on reachable
coordinates. An affine charge includes the energy of the stationary base.
-/

namespace Max.RemeshingScheduledObservation

open LinearMap (BilinForm)
open RecurrentStepCertificate (Path)
open RemeshingObservationMemory (residualKernel residualKernel_val)
open WorkCurlCondensation (StationarySection)

set_option autoImplicit false

variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X]

section Schedule

variable {V : Type*} {S : V → Type*} [∀ v, AddCommGroup (S v)] [∀ v, Module K (S v)]

/-- All actions use direction coordinates of the same reference fiber. -/
structure Edge (encoder : ∀ v, X →ₗ[K] S v) (v w : V) where
  original : X →ₗ[K] X
  update : (encoder v).range →ₗ[K] (encoder w).range
  factor : update.comp (encoder v).rangeRestrict = (encoder w).rangeRestrict.comp original

namespace Schedule

variable {encoder : ∀ v, X →ₗ[K] S v} {v w : V}

def original : {w : V} → Path (Edge encoder) v w → X →ₗ[K] X
  | _, .nil => LinearMap.id
  | _, .snoc p e => e.original.comp (original p)
termination_by structural _ p => p

def update : {w : V} → Path (Edge encoder) v w → (encoder v).range →ₗ[K] (encoder w).range
  | _, .nil => LinearMap.id
  | _, .snoc p e => e.update.comp (update p)
termination_by structural _ p => p

/-- Re-encoding along any certified path preserves the actual reference word. -/
theorem factor (p : Path (Edge encoder) v w) (x : X) :
    update p ((encoder v).rangeRestrict x) = (encoder w).rangeRestrict (original p x) := by
  induction p with
  | nil => rfl
  | snoc p e ih =>
    change e.update (update p ((encoder v).rangeRestrict x)) = _
    rw [ih]
    exact LinearMap.congr_fun e.factor (original p x)

end Schedule

end Schedule

section Affine

variable {B : BilinForm K X} {W : Submodule K X}

/-- The representative orthogonal to all directions of the admissible fiber. -/
structure MinimumBase (B : BilinForm K X) (W : Submodule K X) where
  point : X
  orthogonal : ∀ w : W, B point w = 0

namespace MinimumBase

variable (base : MinimumBase B W)

/-- A terminal factor on direction coordinates reads the physical affine
field after restoring the row's value on the fixed reference base. -/
theorem affine_read {V T : Type*} [AddCommGroup T] [Module K T]
    {S : V → Type*} [∀ v, AddCommGroup (S v)] [∀ v, Module K (S v)]
    {encode : ∀ v, W →ₗ[K] S v} {v w : V} (p : Path (Edge encode) v w)
    (row : X →ₗ[K] T) (read : (encode w).range →ₗ[K] T)
    (readFactor : read.comp (encode w).rangeRestrict = row.domRestrict W) (x : W) :
    row base.point + read (Schedule.update p ((encode v).rangeRestrict x)) =
      row (base.point + (Schedule.original p x : W)) := by
  rw [Schedule.factor, map_add]
  exact congrArg (row base.point + ·) (LinearMap.congr_fun readFactor (Schedule.original p x))

/-- Any skew generator tangent to this fiber fixes its minimum representative
when the original form is positive definite. -/
theorem stationary (generator : X →ₗ[K] X)
    (skew : ∀ x y, B (generator x) y = - B x (generator y))
    (preserves : ∀ w : W, generator w ∈ W) (tangent : generator base.point ∈ W)
    (definite : ∀ x, B x x = 0 → x = 0) : generator base.point = 0 := by
  apply definite
  rw [skew]
  exact neg_eq_zero.mpr (base.orthogonal ⟨_, preserves ⟨_, tangent⟩⟩)

theorem energy_split (symm : B.IsSymm) (w : W) :
    B (base.point + w) (base.point + w) = B base.point base.point + B.restrict W w w := by
  have backward : B (w : X) base.point = 0 :=
    (symm.eq _ _).trans (base.orthogonal w)
  simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right, base.orthogonal w,
    backward, add_zero, zero_add, LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply]

variable {S : Type*} [AddCommGroup S] [Module K S] {encoder : W →ₗ[K] S}

/-- The least total energy for the reachable, centered encoded value. -/
def charge (lift : StationarySection (B.restrict W) encoder.rangeRestrict) (s : encoder.range) : K :=
  B base.point base.point + lift.reducedForm s s

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem charge_isLeast (lift : StationarySection (B.restrict W) encoder.rangeRestrict)
    (psd : (B.restrict W).IsPosSemidef) (symm : B.IsSymm) (s : encoder.range) :
    IsLeast {e : K | ∃ w : W, encoder.rangeRestrict w = s ∧
      B (base.point + w) (base.point + w) = e} (base.charge lift s) := by
  refine ⟨⟨lift.lift s, lift.project s, base.energy_split symm _⟩, ?_⟩
  rintro e ⟨w, reaches, rfl⟩
  rw [base.energy_split symm w, charge]
  exact add_le_add (le_refl _) (by simpa only [reaches] using lift.minimal psd w)

/-- Square the error in the requested original-history row, using only the
energy still available in the fiber of the retained value. -/
theorem signed_error_le (lift : StationarySection (B.restrict W) encoder.rangeRestrict)
    (psd : (B.restrict W).IsPosSemidef) (symm : B.IsSymm)
    (row : W →ₗ[K] K) (dual : encoder.ker)
    (represents : ∀ k : encoder.ker, row k = B.restrict W (dual : W) k)
    {w : W} {budget : K} (energy : B (base.point + w) (base.point + w) ≤ budget) :
    let s := encoder.rangeRestrict w
    (row w - row (lift.lift s)) ^ 2 ≤ B.restrict W (dual : W) dual *
      (budget - base.charge lift s) := by
  let s := encoder.rangeRestrict w
  let k : encoder.ker := residualKernel lift w
  have cost : B (base.point + w) (base.point + w) =
      base.charge lift s + B.restrict W (k : W) k := by
    rw [base.energy_split symm, charge, residualKernel_val, lift.energy_split psd.isSymm w]
    ring
  have hidden : B.restrict W (k : W) k ≤ budget - base.charge lift s := by
    apply le_sub_iff_add_le.mpr
    rw [add_comm _ (base.charge lift s), ← cost]
    exact energy
  have cauchy := (B.restrict W).apply_sq_le_of_symm psd.isNonneg.nonneg
    (BilinForm.isSymm_iff.mp psd.isSymm) (dual : W) (k : W)
  change (row w - row (lift.lift s)) ^ 2 ≤ _
  rw [← map_sub, ← show (k : W) = w - lift.lift s from residualKernel_val lift w,
    represents k]
  exact cauchy.trans (mul_le_mul_of_nonneg_left hidden (psd.isNonneg.nonneg _))

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A representable scalar multiple of the hidden dual vector saturates the
bound at a prescribed total energy. -/
theorem signed_error_attained (lift : StationarySection (B.restrict W) encoder.rangeRestrict)
    (symm : B.IsSymm) (row : W →ₗ[K] K) (dual : encoder.ker)
    (represents : ∀ k : encoder.ker, row k = B.restrict W (dual : W) k)
    (s : encoder.range) (a : K) :
    ∃ w : W, encoder.rangeRestrict w = s ∧
      B (base.point + w) (base.point + w) =
        base.charge lift s + a ^ 2 * B.restrict W (dual : W) dual ∧
      (row w - row (lift.lift s)) ^ 2 =
        B.restrict W (dual : W) dual * (a ^ 2 * B.restrict W (dual : W) dual) := by
  have hidden : encoder.rangeRestrict (dual : W) = 0 :=
    LinearMap.mem_ker.mp (by simpa only [LinearMap.ker_rangeRestrict] using dual.property)
  let w := lift.lift s + a • (dual : W)
  have reaches : encoder.rangeRestrict w = s := by
    simp only [w, map_add, map_smul, lift.project, hidden, smul_zero, add_zero]
  refine ⟨w, reaches, ?_, ?_⟩
  · have residual : w - lift.lift s = a • (dual : W) := by simp [w]
    rw [base.energy_split symm, lift.energy_split (by
      refine ⟨fun x y => ?_⟩
      exact symm.eq (x : X) (y : X)) w, reaches, residual, charge,
      BilinForm.smul_left, BilinForm.smul_right]
    ring
  · rw [show row w - row (lift.lift s) = a * row (dual : W) by
      simp [w, map_add, map_smul], represents dual]
    ring

end MinimumBase

end Affine

section Sampling

variable [LinearOrder K] [IsStrictOrderedRing K]

private theorem signed_read_step_le (row : X →ₗ[K] K) (generator : X →ₗ[K] X)
    {before after : X} {h speed : K} (time : 0 ≤ h)
    (midpoint : after - before = (h / 2) • generator (after + before))
    (beforeSpeed : |row (generator before)| ≤ speed)
    (afterSpeed : |row (generator after)| ≤ speed) :
    |row after - row before| ≤ h * speed := by
  have update := congrArg row midpoint
  simp only [map_sub, map_smul, smul_eq_mul, map_add] at update
  have halfTime := div_nonneg time (show (0 : K) ≤ 2 by norm_num)
  rw [update, abs_mul, abs_of_nonneg halfTime]
  calc
    _ ≤ (h / 2) * (speed + speed) :=
      mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add afterSpeed beforeSpeed)) halfTime
    _ = h * speed := by ring

/-- A stored read from the same original history serves subsequent reads in
its time window when the observed derivative is uniformly bounded. -/
theorem signed_read_window_le (row : X →ₗ[K] K) (generator : X →ₗ[K] X)
    (state : ℕ → X) (duration : ℕ → K) (speed : K)
    (time : ∀ j, 0 ≤ duration j)
    (midpoint : ∀ j, state (j + 1) - state j =
      (duration j / 2) • generator (state (j + 1) + state j))
    (speedBound : ∀ j, |row (generator (state j))| ≤ speed) (start steps : ℕ) :
    |row (state (start + steps)) - row (state start)| ≤
      speed * ∑ j ∈ Finset.range steps, duration (start + j) := by
  induction steps with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Finset.sum_range_succ, mul_add]
    calc
      _ = |(row (state (start + n)) - row (state start)) +
          (row (state (start + n + 1)) - row (state (start + n)))| := by
        congr 1
        ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add ih (by
        rw [mul_comm speed]
        exact signed_read_step_le row generator (time (start + n)) (midpoint (start + n))
          (speedBound (start + n)) (speedBound (start + n + 1))))

/-- The unit-material right-isosceles cell energy bounds its signed curl.
The three coefficients use the face's oriented edges, with the hypotenuse first. -/
theorem right_isosceles_curl_le {a b c total radius : K} (radiusNonneg : 0 ≤ radius)
    (cellLower : (a ^ 2 + b ^ 2 + c ^ 2 + (b - c) ^ 2) / 6 ≤ total)
    (energyBudget : total ≤ radius ^ 2) : |a + b + c| ≤ 5 * radius := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (by norm_num) radiusNonneg)
  have curl : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  nlinarith only [curl, cellLower, energyBudget, sq_nonneg (b - c), sq_nonneg radius]

end Sampling

namespace Controls

private def rotate (x : ℚ × ℚ) : ℚ × ℚ :=
  ((3 * x.1 - 4 * x.2) / 5, (4 * x.1 + 3 * x.2) / 5)

private def project (x : ℚ × ℚ) : ℚ × ℚ := (x.1, 0)

private def energy (x : ℚ × ℚ) : ℚ := x.1 ^ 2 + x.2 ^ 2

theorem rotate_midpoint (x : ℚ × ℚ) :
    (rotate x).1 - x.1 = -((rotate x).2 + x.2) / 2 ∧
      (rotate x).2 - x.2 = ((rotate x).1 + x.1) / 2 := by
  constructor <;> simp only [rotate] <;> ring

theorem rotate_isometry (x : ℚ × ℚ) : energy (rotate x) = energy x := by
  simp only [energy, rotate]
  ring

/-- Scaling the generator by the rate and taking its reciprocal duration
keeps the same energy-preserving step. -/
theorem rotate_scaled_midpoint (x : ℚ × ℚ) {rate : ℚ} (nonzero : rate ≠ 0) :
    (rotate x).1 - x.1 = (rate⁻¹ / 2) * (-rate * ((rotate x).2 + x.2)) ∧
      (rotate x).2 - x.2 = (rate⁻¹ / 2) * (rate * ((rotate x).1 + x.1)) := by
  obtain ⟨electric, magnetic⟩ := rotate_midpoint x
  constructor
  · rw [electric]
    field_simp
  · rw [magnetic]
    field_simp

theorem no_uniform_read_speed_under_generator_scaling :
    ¬ ∃ speed : ℚ, ∀ rate : ℚ, 0 < rate → |(rotate (1, 0)).2| ≤ rate⁻¹ * speed := by
  rintro ⟨speed, bound⟩
  let rate := 2 * (|speed| + 1)
  have positive : 0 < rate := by dsimp [rate]; positivity
  have step := bound rate positive
  rw [inv_mul_eq_div, le_div_iff₀ positive] at step
  norm_num [rotate, rate] at step
  linarith [le_abs_self speed, abs_nonneg speed]

/-- The squared error of a single signed output already exceeds the lost
energy after two original midpoint steps and repeated reconstruction. -/
theorem signed_error_exceeds_projection_loss :
    let start : ℚ × ℚ := (1, 0)
    let original := rotate (rotate start)
    let reconstructed := project (rotate (project (rotate start)))
    (original.2 - reconstructed.2) ^ 2 = 576 / 625 ∧
      energy start - energy reconstructed = 544 / 625 ∧
      energy start - energy reconstructed < (original.2 - reconstructed.2) ^ 2 := by
  norm_num [rotate, project, energy]

end Controls

end Max.RemeshingScheduledObservation

/-- info: 'Max.RemeshingScheduledObservation.MinimumBase.affine_read' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScheduledObservation.MinimumBase.affine_read

/-- info: 'Max.RemeshingScheduledObservation.MinimumBase.charge_isLeast' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScheduledObservation.MinimumBase.charge_isLeast

/-- info: 'Max.RemeshingScheduledObservation.MinimumBase.signed_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScheduledObservation.MinimumBase.signed_error_le

/-- info: 'Max.RemeshingScheduledObservation.MinimumBase.signed_error_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScheduledObservation.MinimumBase.signed_error_attained

/-- info: 'Max.RemeshingScheduledObservation.signed_read_window_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScheduledObservation.signed_read_window_le

/-- info: 'Max.RemeshingScheduledObservation.right_isosceles_curl_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScheduledObservation.right_isosceles_curl_le

/-- info: 'Max.RemeshingScheduledObservation.Controls.signed_error_exceeds_projection_loss' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScheduledObservation.Controls.signed_error_exceeds_projection_loss

/-- info: 'Max.RemeshingScheduledObservation.Controls.no_uniform_read_speed_under_generator_scaling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScheduledObservation.Controls.no_uniform_read_speed_under_generator_scaling
