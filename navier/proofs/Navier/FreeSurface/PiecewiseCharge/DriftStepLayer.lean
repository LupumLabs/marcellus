import Navier.Semantics.DriftStepProfile
import Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight

/-! The physical layer words of the laminar step on the no-slip slab as checked closed-form rows
via `physicalLayerAt_step`.

At time `0 < t ≤ t1` of a sharp cell with `256 ν t1 ≤ h²` (so `A = h / (2 δ) ≥ 8`), root
`σ⁴ ≥ ν t1` and the basis words `ψ² π_lo ≥ 1`, the step profile (`profileCoefficients`) has, in
the layer variable `a = A (1 - s)` with `S erfc a ≤ g ≤ S (erfc a + erfc (2 A - a))` and
`0 ≤ U ≤ 2 S δ ierfc a`:
* speed `∫ (1 - s) U² ≤ (4 - π) S² δ⁴ / (π h²)` (`∫ a ierfc² ≤ (4 - π) / (16 π)`);
* shear `∫ (1 - s)³ g² ≤ (3 - 8 / π + 12 A⁴ exp (-A²)) S² δ⁴ / h⁴`, the slab excess
  `(erfc + e)² ≤ erfc² + 3 e`, `e ≤ exp (-A²)`;
* weight `‖U + h (1 - s) g‖² ≤ (8 S² δ³ / h) (c / (2 √2) + A⁴ exp (-A²))`, since
  `0 ≤ U + y g ≤ 2 S δ (c exp (-a²) + a e)`;
* far speed `∫_0^s0 (1 - s) U² ≤ S² δ⁴ exp (-2 a0²) / (π a0⁴ h²)`, far shear
  `∫_0^s0 (1 - s)³ g² ≤ (4 S² δ⁴ / h⁴) (exp (-2 a0²) / π + 3 A⁴ exp (-A²))`, `a0 = A (1 - s0)`;
* mass `∫ U √(1 - s) ≤ 16 √2 c S δ^(5/2) / (15 h^(3/2))` (`∫ √a ierfc ≤ 4 c / 15`);
* surface `|U_s| ≤ 2 S δ c`.
`A^(2n) exp (-A²) ≤ 64^n exp (-64) ≤ 64^n 2^-92` for `A ≥ 8`, `n ≤ 64`. The slab excesses of
the weight, shear and far shear words are absorbed by the gap between the pi words and `π`,
which needs a strictly separated row (`PiSeparated`: `π_lo ≤ 3.1415926535897932`,
`3.1415926535897933 ≤ π_hi`, true of the binary64 neighbours of `π`), giving
`1 / π_lo - 1 / π ≥ 3 · 10^-18` and `1 / π - 1 / π_hi ≥ 6 · 10^-18`. The closed-form rows
(`LayerClosedRows`) are those of the test-side proposer (`sharp_allowance.rs`, `layer_words`),
with the new root words `r ≥ 2^(-1/2)`, `s2 ≥ √2`, `ih ≥ h^(-1/2)` and `rw ≥ √weight`. -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftStepLayer

open Real Set Filter MeasureTheory
open Navier.Semantics.FreeSurfaceVertical Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily Navier.Semantics.DriftKernel Navier.Semantics.DriftLoad
open Navier.Semantics.DriftPort Navier.Semantics.DriftAllowanceBound
open Navier.Semantics.DriftSharpMeaning
open Navier.Semantics.Erfc Navier.Semantics.ErfcShape Navier.Semantics.ErfcIntegrals
open Navier.Semantics.DriftStepProfile
open DriftAllowanceRows DriftCheckedHeight

set_option autoImplicit false

noncomputable section

attribute [local fun_prop] continuous_ierfc continuous_erfc

/-! ### Decay and the pi gap -/

/-- `exp (-64) ≤ 2^-92`, from `e > 2.7182818283`. -/
theorem exp_neg_64_le : exp (-64) ≤ (2 ^ 92 : ℝ)⁻¹ := by
  rw [exp_neg]
  apply inv_anti₀ (by positivity)
  have e1 : (2.7182818283 : ℝ) ≤ exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  calc (2 : ℝ) ^ 92 ≤ 2.7182818283 ^ 64 := by norm_num
    _ ≤ exp 1 ^ 64 := pow_le_pow_left₀ (by norm_num) e1 64
    _ = exp 64 := by rw [← exp_nat_mul]; norm_num

/-- `A^(2n) exp (-A²) ≤ 64^n exp (-64)` for `A ≥ 8`, `n ≤ 64`: with `A² = 64 + w`,
`(1 + w / 64)^n ≤ exp (n w / 64) ≤ exp w`. -/
theorem pow_mul_gauss_le {A : ℝ} (hA : 8 ≤ A) {n : ℕ} (hn : n ≤ 64) :
    A ^ (2 * n) * exp (-A ^ 2) ≤ 64 ^ n * exp (-64) := by
  set w := A ^ 2 - 64 with hw
  have w0 : 0 ≤ w := by nlinarith
  have base : A ^ 2 = 64 * (1 + w / 64) := by rw [hw]; ring
  have one : 1 + w / 64 ≤ exp (w / 64) := by linarith [add_one_le_exp (w / 64)]
  have pow : (1 + w / 64) ^ n ≤ exp w := by
    calc (1 + w / 64) ^ n ≤ exp (w / 64) ^ n := pow_le_pow_left₀ (by positivity) one n
      _ = exp (n * (w / 64)) := by rw [← exp_nat_mul]
      _ ≤ exp w := exp_le_exp.mpr (by
          have : (n : ℝ) ≤ 64 := by exact_mod_cast hn
          nlinarith)
  have split : exp (-A ^ 2) = exp (-64) * exp (-w) := by
    rw [← exp_add]
    congr 1
    rw [hw]
    ring
  rw [pow_mul, split, base, mul_pow]
  have e := exp_pos (-64 : ℝ)
  calc (64 : ℝ) ^ n * (1 + w / 64) ^ n * (exp (-64) * exp (-w)) ≤
        64 ^ n * exp w * (exp (-64) * exp (-w)) := by gcongr
    _ = 64 ^ n * exp (-64) * (exp w * exp (-w)) := by ring
    _ = 64 ^ n * exp (-64) := by rw [← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- `A⁴ exp (-A²) ≤ 4096 / 2^92` for `A ≥ 8`. -/
theorem fourth_gauss_le {A : ℝ} (hA : 8 ≤ A) : A ^ 4 * exp (-A ^ 2) ≤ 4096 * (2 ^ 92 : ℝ)⁻¹ := by
  have := pow_mul_gauss_le hA (n := 2) (by norm_num)
  have e := exp_neg_64_le
  norm_num at this ⊢
  nlinarith

/-- `A^10 exp (-A²) ≤ 64⁵ / 2^92` for `A ≥ 8`. -/
theorem tenth_gauss_le {A : ℝ} (hA : 8 ≤ A) :
    A ^ 10 * exp (-A ^ 2) ≤ 64 ^ 5 * (2 ^ 92 : ℝ)⁻¹ := by
  have := pow_mul_gauss_le hA (n := 5) (by norm_num)
  have e := exp_neg_64_le
  norm_num at this ⊢
  nlinarith

/-- The pi words separated from `π` by binary64 decimals: `π_lo ≤ 3.1415926535897932` and
`3.1415926535897933 ≤ π_hi` (a kernel row on the basis words). -/
def PiSeparated (b : SharpBasis) : Prop :=
  b.piLower ≤ 3.1415926535897932 ∧ 3.1415926535897933 ≤ b.piUpper

/-- Separated pi words enclose `π`. -/
theorem PiSeparated.pi {b : SharpBasis} (sep : PiSeparated b) :
    b.piLower ≤ π ∧ π ≤ b.piUpper :=
  ⟨sep.1.trans (by have := Real.pi_gt_d20; norm_num at this ⊢; linarith),
    (by have := Real.pi_lt_d20; norm_num at this ⊢; linarith : π ≤ 3.1415926535897933).trans sep.2⟩

/-- **The lower pi gap.** `1 / π_lo - 1 / π ≥ 3 · 10^-18`. -/
theorem PiSeparated.lowerGap {b : SharpBasis} (sep : PiSeparated b) (pos : 0 < b.piLower) :
    3 / 10 ^ 18 ≤ 1 / b.piLower - 1 / π := by
  have one : 1 / 3.1415926535897932 ≤ 1 / b.piLower := one_div_le_one_div_of_le pos sep.1
  have two : 1 / π ≤ 1 / 3.14159265358979323846 :=
    one_div_le_one_div_of_le (by norm_num) Real.pi_gt_d20.le
  have three : (3 : ℝ) / 10 ^ 18 ≤ 1 / 3.1415926535897932 - 1 / 3.14159265358979323846 := by
    norm_num
  linarith

/-- **The upper pi gap.** `1 / π - 1 / π_hi ≥ 6 · 10^-18`. -/
theorem PiSeparated.upperGap {b : SharpBasis} (sep : PiSeparated b) :
    6 / 10 ^ 18 ≤ 1 / π - 1 / b.piUpper := by
  have one : 1 / b.piUpper ≤ 1 / 3.1415926535897933 :=
    one_div_le_one_div_of_le (by norm_num) sep.2
  have two : 1 / 3.14159265358979323847 ≤ 1 / π :=
    one_div_le_one_div_of_le Real.pi_pos Real.pi_lt_d20.le
  have three : (6 : ℝ) / 10 ^ 18 ≤ 1 / 3.14159265358979323847 - 1 / 3.1415926535897933 := by
    norm_num
  linarith

/-! ### Native functionals of the step profile -/

section Native

variable {p : Point} {S t : ℝ}

/-- A pointwise bound in the layer variable bounds the native integral. -/
theorem integral_le_layer {F g : ℝ → ℝ} {A s0 : ℝ} (hA : 0 < A) (h0 : 0 ≤ s0) (h1 : s0 ≤ 1)
    (hF : Continuous F) (hg : Continuous g) (bound : ∀ s ∈ Icc (0 : ℝ) 1, F s ≤ g (A * (1 - s))) :
    ∫ s in (0 : ℝ)..s0, F s ≤ A⁻¹ * ∫ a in A * (1 - s0)..A, g a := by
  rw [← integral_layer g hA.ne' s0]
  exact intervalIntegral.integral_mono_on h0 (hF.intervalIntegrable _ _)
    ((hg.comp (by fun_prop : Continuous fun s : ℝ => A * (1 - s))).intervalIntegrable _ _)
    fun s hs => bound s ⟨hs.1, hs.2.trans h1⟩

/-- `(1 - s) = a / A`. -/
theorem one_sub_eq {A : ℝ} (hA : 0 < A) (s : ℝ) : 1 - s = A * (1 - s) / A := by
  field_simp

/-- **Speed.** `∫_0^s0 (1 - s) U² ≤ (4 S² δ² / A²) ∫_{A (1 - s0)}^A a ierfc²`. -/
theorem speed_native (hS : 0 ≤ S) (ht : 0 < t) {s0 : ℝ} (h0 : 0 ≤ s0) (h1 : s0 ≤ 1) :
    ∫ s in (0 : ℝ)..s0, (1 - s) * stepSpeed p S t s ^ 2 ≤
      4 * S ^ 2 * stepScale p t ^ 2 / stepHalf p t ^ 2 *
        ∫ a in stepHalf p t * (1 - s0)..stepHalf p t, a * ierfc a ^ 2 := by
  have hA := stepHalf_pos p ht
  have cont : Continuous fun s => (1 - s) * stepSpeed p S t s ^ 2 :=
    (continuous_const.sub continuous_id).mul ((continuous_stepSpeed p S t).pow 2)
  have bound := integral_le_layer (F := fun s => (1 - s) * stepSpeed p S t s ^ 2)
    (g := fun a => 4 * S ^ 2 * stepScale p t ^ 2 / stepHalf p t * (a * ierfc a ^ 2)) hA h0 h1 cont
    (by fun_prop) (fun s hs => by
      obtain ⟨u0, u1⟩ := stepSpeed_bounds hS ht hs (p := p)
      have w : 0 ≤ 1 - s := by linarith [hs.2]
      have sq : stepSpeed p S t s ^ 2 ≤ (2 * S * stepScale p t * ierfc (stepHalf p t * (1 - s))) ^ 2 :=
        pow_le_pow_left₀ u0 u1 2
      calc (1 - s) * stepSpeed p S t s ^ 2 ≤
            (1 - s) * (2 * S * stepScale p t * ierfc (stepHalf p t * (1 - s))) ^ 2 :=
            mul_le_mul_of_nonneg_left sq w
        _ = _ := by
            rw [one_sub_eq hA s]
            field_simp
            ring)
  rw [intervalIntegral.integral_const_mul] at bound
  calc _ ≤ _ := bound
    _ = _ := by field_simp

/-- `erfc (2 A - a) ≤ exp (-A²)` for `0 ≤ a ≤ A`. -/
theorem image_le {A a : ℝ} (ha : a ≤ A) (hA : 0 ≤ A) : erfc (2 * A - a) ≤ exp (-A ^ 2) :=
  (erfc_antitone (by linarith : A ≤ 2 * A - a)).trans (erfc_le_exp hA)

/-- **Shear.** `∫_0^s0 (1 - s)³ g² ≤ (S² / A⁴) ∫_{A (1 - s0)}^A (a³ erfc² + 3 a³ exp (-A²))`. -/
theorem shear_native (hS : 0 ≤ S) (ht : 0 < t) {s0 : ℝ} (h0 : 0 ≤ s0) (h1 : s0 ≤ 1) :
    ∫ s in (0 : ℝ)..s0, (1 - s) ^ 3 * stepShear p S t s ^ 2 ≤
      S ^ 2 / stepHalf p t ^ 4 * ∫ a in stepHalf p t * (1 - s0)..stepHalf p t,
        (a ^ 3 * erfc a ^ 2 + 3 * a ^ 3 * exp (-stepHalf p t ^ 2)) := by
  have hA := stepHalf_pos p ht
  set A := stepHalf p t
  have cont : Continuous fun s => (1 - s) ^ 3 * stepShear p S t s ^ 2 :=
    ((continuous_const.sub continuous_id).pow 3).mul ((continuous_stepShear p S t).pow 2)
  have bound := integral_le_layer (F := fun s => (1 - s) ^ 3 * stepShear p S t s ^ 2)
    (g := fun a => S ^ 2 / A ^ 3 * (a ^ 3 * erfc a ^ 2 + 3 * a ^ 3 * exp (-A ^ 2))) hA h0 h1 cont
    (by fun_prop) (fun s hs => by
      obtain ⟨g0, g1⟩ := stepShear_bounds hS ht hs (p := p)
      have w : 0 ≤ 1 - s := by linarith [hs.2]
      set a := A * (1 - s) with ha
      have a0 : 0 ≤ a := mul_nonneg hA.le w
      have aA : a ≤ A := by nlinarith [hs.1]
      have r0 := erfc_nonneg a
      have r1 := erfc_le_one a0
      have e0 := erfc_nonneg (2 * A - a)
      have e1 := image_le aA hA.le
      have e2 : exp (-A ^ 2) ≤ 1 := gauss_le_one A
      have gpos : 0 ≤ stepShear p S t s := (mul_nonneg hS r0).trans g0
      have sq : stepShear p S t s ^ 2 ≤ S ^ 2 * (erfc a ^ 2 + 3 * exp (-A ^ 2)) := by
        have := pow_le_pow_left₀ gpos g1 2
        have inner : (erfc a + erfc (2 * A - a)) ^ 2 ≤ erfc a ^ 2 + 3 * exp (-A ^ 2) := by
          nlinarith
        calc stepShear p S t s ^ 2 ≤ (S * (erfc a + erfc (2 * A - a))) ^ 2 := this
          _ = S ^ 2 * (erfc a + erfc (2 * A - a)) ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left inner (sq_nonneg S)
      calc (1 - s) ^ 3 * stepShear p S t s ^ 2 ≤
            (1 - s) ^ 3 * (S ^ 2 * (erfc a ^ 2 + 3 * exp (-A ^ 2))) :=
            mul_le_mul_of_nonneg_left sq (pow_nonneg w 3)
        _ = _ := by
            rw [one_sub_eq hA s]
            field_simp
            ring)
  rw [intervalIntegral.integral_const_mul] at bound
  calc _ ≤ _ := bound
    _ = _ := by field_simp

/-- **Weight.** `∫_0^1 (U + h (1 - s) g)² ≤ (4 S² δ² / A) ∫_0^A (c² exp (-2 a²) +
(2 c A + A²) exp (-A²))`. -/
theorem weight_native (hS : 0 ≤ S) (ht : 0 < t) :
    ∫ s in (0 : ℝ)..1, (stepSpeed p S t s + p.1.depth * (1 - s) * stepShear p S t s) ^ 2 ≤
      4 * S ^ 2 * stepScale p t ^ 2 / stepHalf p t * ∫ a in (0 : ℝ)..stepHalf p t,
        (rootPi ^ 2 * exp (-2 * a ^ 2) +
          (2 * rootPi * stepHalf p t + stepHalf p t ^ 2) * exp (-stepHalf p t ^ 2)) := by
  have hA := stepHalf_pos p ht
  set A := stepHalf p t
  have cont : Continuous fun s => (stepSpeed p S t s + p.1.depth * (1 - s) *
      stepShear p S t s) ^ 2 := by
    have := continuous_stepSpeed p S t
    have := continuous_stepShear p S t
    fun_prop
  have bound := integral_le_layer (s0 := 1) (F := fun s => (stepSpeed p S t s +
      p.1.depth * (1 - s) * stepShear p S t s) ^ 2)
    (g := fun a => 4 * S ^ 2 * stepScale p t ^ 2 * (rootPi ^ 2 * exp (-2 * a ^ 2) +
      (2 * rootPi * A + A ^ 2) * exp (-A ^ 2))) hA zero_le_one le_rfl cont
    (by fun_prop) (fun s hs => by
      obtain ⟨w0, w1⟩ := stepWeight_bounds hS ht hs (p := p)
      have one : 0 ≤ 1 - s := by linarith [hs.2]
      set a := A * (1 - s) with ha
      have a0 : 0 ≤ a := mul_nonneg hA.le one
      have aA : a ≤ A := by nlinarith [hs.1]
      have E0 := exp_pos (-a ^ 2)
      have E1 := gauss_le_one a
      have e0 := erfc_nonneg (2 * A - a)
      have e1 := image_le aA hA.le
      have e2 : erfc (2 * A - a) ≤ 1 := e1.trans (gauss_le_one A)
      have c0 := rootPi_pos
      have sq := pow_le_pow_left₀ w0 w1 2
      have two : exp (-2 * a ^ 2) = exp (-a ^ 2) ^ 2 := by
        rw [← exp_nat_mul]
        congr 1
        push_cast
        ring
      have inner : (rootPi * exp (-a ^ 2) + a * erfc (2 * A - a)) ^ 2 ≤
          rootPi ^ 2 * exp (-2 * a ^ 2) + (2 * rootPi * A + A ^ 2) * exp (-A ^ 2) := by
        rw [two]
        have t1 : rootPi * exp (-a ^ 2) * (a * erfc (2 * A - a)) ≤ rootPi * A * exp (-A ^ 2) := by
          have : exp (-a ^ 2) * (a * erfc (2 * A - a)) ≤ 1 * (A * exp (-A ^ 2)) := by
            apply mul_le_mul E1 (mul_le_mul aA e1 e0 hA.le) (by positivity) zero_le_one
          nlinarith
        have t2 : (a * erfc (2 * A - a)) ^ 2 ≤ A ^ 2 * exp (-A ^ 2) := by
          have : erfc (2 * A - a) ^ 2 ≤ exp (-A ^ 2) := by nlinarith
          have : a ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ a0 aA 2
          rw [mul_pow]
          exact mul_le_mul this (by assumption) (sq_nonneg _) (sq_nonneg _)
        nlinarith
      calc _ ≤ (2 * S * stepScale p t * (rootPi * exp (-a ^ 2) + a * erfc (2 * A - a))) ^ 2 := sq
        _ = 4 * S ^ 2 * stepScale p t ^ 2 * (rootPi * exp (-a ^ 2) + a * erfc (2 * A - a)) ^ 2 := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left inner (by positivity))
  simp only [sub_self, mul_zero] at bound
  rw [intervalIntegral.integral_const_mul] at bound
  calc _ ≤ _ := bound
    _ = _ := by field_simp

/-- **Mass.** `∫_0^1 U √(1 - s) ≤ (2 S δ / √A) A⁻¹ ∫_0^A √a ierfc`. -/
theorem mass_native (hS : 0 ≤ S) (ht : 0 < t) :
    ∫ s in (0 : ℝ)..1, stepSpeed p S t s * Real.sqrt (1 - s) ≤
      2 * S * stepScale p t / Real.sqrt (stepHalf p t) * (stepHalf p t)⁻¹ *
        ∫ a in (0 : ℝ)..stepHalf p t, Real.sqrt a * ierfc a := by
  have hA := stepHalf_pos p ht
  set A := stepHalf p t
  have cont : Continuous fun s => stepSpeed p S t s * Real.sqrt (1 - s) :=
    (continuous_stepSpeed p S t).mul (by fun_prop)
  have bound := integral_le_layer (s0 := 1) (F := fun s => stepSpeed p S t s * Real.sqrt (1 - s))
    (g := fun a => 2 * S * stepScale p t / Real.sqrt A * (Real.sqrt a * ierfc a)) hA zero_le_one
    le_rfl cont (by fun_prop) (fun s hs => by
      obtain ⟨u0, u1⟩ := stepSpeed_bounds hS ht hs (p := p)
      have one : 0 ≤ 1 - s := by linarith [hs.2]
      have root : Real.sqrt (1 - s) = Real.sqrt (A * (1 - s)) / Real.sqrt A := by
        rw [Real.sqrt_mul hA.le, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hA).ne']
      have rA := Real.sqrt_pos.2 hA
      calc stepSpeed p S t s * Real.sqrt (1 - s) ≤
            2 * S * stepScale p t * ierfc (A * (1 - s)) * Real.sqrt (1 - s) :=
            mul_le_mul_of_nonneg_right u1 (Real.sqrt_nonneg _)
        _ = _ := by
            rw [root]
            field_simp)
  simp only [sub_self, mul_zero] at bound
  rw [intervalIntegral.integral_const_mul] at bound
  calc _ ≤ _ := bound
    _ = _ := by ring

end Native

/-! ### The classes of the profile -/

section Classes

variable (p : Point) (k0 : ℝ) (k : Frequency) (S t : ℝ)

/-- `tail 1 = 1 - s` on `[0, 1]`. -/
theorem tail_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : tail one s = 1 - s := by
  rw [tail, trace_one, primitive_one hs]

/-- The squared norm of a class is the interval integral of the square of a representative. -/
theorem norm_sq_of_ae {F : L2} {f : ℝ → ℝ} (h : (F : ℝ → ℝ) =ᵐ[unitMeasure] f) :
    ‖F‖ ^ 2 = ∫ s in (0 : ℝ)..1, f s ^ 2 := by
  rw [norm_sq_eq_integral, ← unitIntegral_eq_interval]
  exact integral_congr_ae (by filter_upwards [h] with s hs using by rw [hs])

/-- The speed functional over `[0, s0]` in native depth. -/
theorem speedPart_eq {s0 : ℝ} (h0 : 0 ≤ s0) (h1 : s0 ≤ 1) :
    ∫ s in Icc 0 s0, (1 - s) * speed (profileCoefficients p k0 k S t) s ^ 2 ∂unitMeasure =
      ∫ s in (0 : ℝ)..s0, (1 - s) * stepSpeed p S t s ^ 2 := by
  rw [← setIntegral_unit h0 h1]
  refine setIntegral_congr_ae measurableSet_Icc ?_
  filter_upwards [speed_profile p k0 k S t] with s hs _
  rw [hs]

/-- The speed functional in native depth. -/
theorem speedWhole_eq :
    ∫ s, (1 - s) * speed (profileCoefficients p k0 k S t) s ^ 2 ∂unitMeasure =
      ∫ s in (0 : ℝ)..1, (1 - s) * stepSpeed p S t s ^ 2 := by
  rw [← unitIntegral_eq_interval]
  refine integral_congr_ae ?_
  filter_upwards [speed_profile p k0 k S t] with s hs
  rw [hs]

/-- The shear functional over `[0, s0]` in native depth. -/
theorem shearPart_eq {s0 : ℝ} (h0 : 0 ≤ s0) (h1 : s0 ≤ 1) :
    ∫ s in Icc 0 s0, (1 - s) ^ 3 * shear (profileCoefficients p k0 k S t) s ^ 2 ∂unitMeasure =
      ∫ s in (0 : ℝ)..s0, (1 - s) ^ 3 * stepShear p S t s ^ 2 := by
  rw [← setIntegral_unit h0 h1]
  refine setIntegral_congr_ae measurableSet_Icc ?_
  filter_upwards [shear_profile p k0 k S t] with s hs _
  rw [hs]

/-- The shear functional in native depth. -/
theorem shearWhole_eq :
    ∫ s, (1 - s) ^ 3 * shear (profileCoefficients p k0 k S t) s ^ 2 ∂unitMeasure =
      ∫ s in (0 : ℝ)..1, (1 - s) ^ 3 * stepShear p S t s ^ 2 := by
  rw [← unitIntegral_eq_interval]
  refine integral_congr_ae ?_
  filter_upwards [shear_profile p k0 k S t] with s hs
  rw [hs]

/-- The weight profile `W = U + h (1 - s) g` of the step. -/
theorem layerWeight_profile : (layerWeight p (profileCoefficients p k0 k S t) : ℝ → ℝ)
    =ᵐ[unitMeasure] fun s => stepSpeed p S t s + p.1.depth * (1 - s) * stepShear p S t s := by
  set c := profileCoefficients p k0 k S t
  unfold layerWeight
  filter_upwards [Lp.coeFn_add (mulL (speed c) one) (p.1.depth • shearMul (shear c) one),
    mulL_coe (speed c) one, Lp.coeFn_smul p.1.depth (shearMul (shear c) one),
    shearMul_coe (shear c) one, one_coe, speed_profile p k0 k S t, shear_profile p k0 k S t,
    ae_restrict_mem measurableSet_Icc] with s add mul smul sh o sp g inside
  rw [add, Pi.add_apply, mul, smul, Pi.smul_apply, sh, o, sp, g, smul_eq_mul, tail_one inside]
  ring

/-- The mass functional in native depth, for `S ≥ 0`, `t > 0`. -/
theorem mass_eq {S t : ℝ} (hS : 0 ≤ S) (ht : 0 < t) :
    ∫ s, |speed (profileCoefficients p k0 k S t) s| * Real.sqrt (1 - s) ∂unitMeasure =
      ∫ s in (0 : ℝ)..1, stepSpeed p S t s * Real.sqrt (1 - s) := by
  rw [← unitIntegral_eq_interval]
  refine integral_congr_ae ?_
  filter_upwards [speed_profile p k0 k S t, ae_restrict_mem measurableSet_Icc] with s hs inside
  rw [hs, abs_of_nonneg (stepSpeed_bounds hS ht inside).1]

end Classes

/-! ### The cell and the rows -/

/-- One time of a sharp cell for the step profile at the physical point `p`: the depth and
viscosity are those of the basis, `0 < t ≤ t1`, the window row `256 ν t1 ≤ h²` and the root row
`ν t1 ≤ σ⁴` of the cell. -/
structure StepTime (b : SharpBasis) (c : SharpCell) (p : Point) (t : ℝ) : Prop where
  depth : p.1.depth = b.depth
  kinematic : kinematic p = b.kinematic
  positive : 0 < t
  before : t ≤ c.stop
  window : 256 * (b.kinematic * c.stop) ≤ b.depth ^ 2
  root : b.kinematic * c.stop ≤ (c.root ^ 2) ^ 2
  rootWord : 0 < c.root

namespace StepTime

variable {b : SharpBasis} {c : SharpCell} {p : Point} {t : ℝ} (time : StepTime b c p t)
include time

/-- `ν > 0`. -/
theorem kinematic_pos : 0 < b.kinematic := by
  rw [← time.kinematic]
  exact div_pos p.2.viscosity p.2.density

/-- `δ² = ν t`. -/
theorem scale_sq : stepScale p t ^ 2 = b.kinematic * t := by
  have hk : 0 ≤ Navier.Semantics.DriftPort.kinematic p := (div_pos p.2.viscosity p.2.density).le
  unfold stepScale
  rw [Real.sq_sqrt (mul_nonneg hk time.positive.le), time.kinematic]

/-- `δ² ≤ ν t1`. -/
theorem scale_sq_le : stepScale p t ^ 2 ≤ b.kinematic * c.stop := by
  rw [time.scale_sq]
  exact mul_le_mul_of_nonneg_left time.before time.kinematic_pos.le

/-- `δ > 0`. -/
theorem scale_pos : 0 < stepScale p t := stepScale_pos p time.positive

/-- `δ ≤ σ²`. -/
theorem scale_le : stepScale p t ≤ c.root ^ 2 := by
  have := time.scale_sq_le.trans time.root
  exact (pow_le_pow_iff_left₀ time.scale_pos.le (sq_nonneg _) two_ne_zero).1 this

/-- `√δ ≤ σ`. -/
theorem root_le : Real.sqrt (stepScale p t) ≤ c.root := by
  calc Real.sqrt (stepScale p t) ≤ Real.sqrt (c.root ^ 2) := Real.sqrt_le_sqrt time.scale_le
    _ = c.root := Real.sqrt_sq time.rootWord.le

/-- `A = h / (2 δ)`. -/
theorem half_eq : stepHalf p t = b.depth / (2 * stepScale p t) := by
  unfold stepHalf stepRatio
  rw [time.depth]
  field_simp

/-- **The window.** `A ≥ 8`. -/
theorem half_ge : 8 ≤ stepHalf p t := by
  rw [time.half_eq, le_div_iff₀ (by have := time.scale_pos; positivity)]
  have sq : (16 * stepScale p t) ^ 2 ≤ b.depth ^ 2 := by
    rw [mul_pow, time.scale_sq]
    have := mul_le_mul_of_nonneg_left time.before time.kinematic_pos.le
    have := time.window
    norm_num
    linarith
  have := (pow_le_pow_iff_left₀ (by have := time.scale_pos; positivity)
    (by rw [← time.depth]; exact p.2.depth.le) two_ne_zero).1 sq
  linarith

end StepTime

/-- The root words of the layer rows: `r ≥ 2^(-1/2)` (`half`), `s2 ≥ √2` (`two`),
`ih ≥ h^(-1/2)` (`inverse`) and `rw ≥ √weight` (`weight`). -/
structure LayerRoots where
  half : ℝ
  two : ℝ
  inverse : ℝ
  weight : ℝ

/-- `x2 = (h (1 - s0))² / (4 ν t1)`, the squared far depth over the cell's layer. -/
def farDepth (b : SharpBasis) (c : SharpCell) (level : ℝ) : ℝ :=
  (b.depth * (1 - level)) ^ 2 / (4 * (b.kinematic * c.stop))

/-- **The closed-form rows of the physical layer words** of one along-wind mode `k` on a sharp
cell `c` (`sharp_allowance.rs`, `layer_words`), with `d2 = ν t1`, `σ` the cell root, `Jp`, `Cp`
the cell's majorants and the roots `r`: each word at or above its closed form. The far words are
`0` at level `0`, the whole word, or the cubic far form `min`-ed in by the proposer. -/
structure LayerClosedRows (b : SharpBasis) (c : SharpCell) (k : Frequency) (r : LayerRoots)
    (w : LayerWords) : Prop where
  halfRow : 0 < r.half ∧ 1 ≤ 2 * r.half ^ 2
  twoRow : 0 ≤ r.two ∧ 2 ≤ r.two ^ 2
  inverseRow : 0 ≤ r.inverse ∧ 1 ≤ r.inverse ^ 2 * b.depth
  weightRootRow : 0 ≤ r.weight ∧ w.weight ≤ r.weight ^ 2
  levelRow : 0 ≤ w.level ∧ w.level ≤ 1
  weightRow : 4 * b.shear ^ 2 * (b.kinematic * c.stop) * c.root ^ 2 * b.psi * r.half / b.depth ≤
    w.weight
  speedRow : (4 / b.piLower - 1) * b.shear ^ 2 * (b.kinematic * c.stop) ^ 2 / b.depth ^ 2 ≤ w.speed
  shearRow : (3 - 8 / b.piUpper) * b.shear ^ 2 * (b.kinematic * c.stop) ^ 2 / b.depth ^ 4 ≤ w.shear
  speedFarRow : (w.level = 0 ∧ 0 ≤ w.speedFar) ∨
    (4 / b.piLower - 1) * b.shear ^ 2 * (b.kinematic * c.stop) ^ 2 / b.depth ^ 2 ≤ w.speedFar ∨
    (w.level < 1 ∧ b.shear ^ 2 * (b.kinematic * c.stop) ^ 2 * cubicDecay (2 * farDepth b c w.level) ≤
      w.speedFar * (b.piLower * farDepth b c w.level ^ 2 * b.depth ^ 2))
  shearFarRow : (w.level = 0 ∧ 0 ≤ w.shearFar) ∨
    (3 - 8 / b.piUpper) * b.shear ^ 2 * (b.kinematic * c.stop) ^ 2 / b.depth ^ 4 ≤ w.shearFar ∨
    (w.level < 1 ∧ 4 * b.shear ^ 2 * (b.kinematic * c.stop) ^ 2 *
      cubicDecay (2 * farDepth b c w.level) ≤ w.shearFar * (b.piLower * b.depth ^ 4))
  massRow : 16 * r.two / 15 * b.psi * b.shear * (b.kinematic * c.stop) * c.root * r.inverse /
    b.depth ≤ w.mass
  surfaceRow : 2 * b.shear * c.root ^ 2 * b.psi ≤ w.surface
  carryRow : (2 * b.shear * (b.kinematic * c.stop) / b.depth +
    jetMajorant b c k * r.inverse / (b.waveSq k * b.depth)) ^ 2 ≤ w.carry
  crossRow : (2 + 4 / b.piLower) * b.shear ^ 2 * (b.kinematic * c.stop) ^ 2 / b.depth ^ 2 +
    r.weight * (jetMajorant b c k * r.inverse / (b.waveSq k * b.depth)) ≤ w.cross
  liftRow : liftMajorant b c k * r.inverse ≤ w.lift

/-! ### The first words -/

section Words

variable {b : SharpBasis} {c : SharpCell} {p : Point} {t k0 : ℝ} {k : Frequency}
  {r : LayerRoots} {w : LayerWords}

/-- The speed functional below its closed form. -/
theorem speed_closed (basis : SharpBasisRows b) (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    (time : StepTime b c p t) :
    ∫ s in (0 : ℝ)..1, (1 - s) * stepSpeed p b.shear t s ^ 2 ≤
      (4 / b.piLower - 1) * b.shear ^ 2 * (b.kinematic * c.stop) ^ 2 / b.depth ^ 2 := by
  have hS := basis.shearWord.le
  have ht := time.positive
  have hA := stepHalf_pos p ht
  have native := speed_native (p := p) hS ht zero_le_one le_rfl
  rw [sub_self, mul_zero] at native
  have moment := integral_mul_ierfc_sq_le hA.le
  have δ := time.scale_pos
  have K0 : 0 ≤ 4 * b.shear ^ 2 * stepScale p t ^ 2 / stepHalf p t ^ 2 := by positivity
  have value : 4 * b.shear ^ 2 * stepScale p t ^ 2 / stepHalf p t ^ 2 * ((4 - π) / (16 * π)) =
      (4 / π - 1) * b.shear ^ 2 * (stepScale p t ^ 2) ^ 2 / b.depth ^ 2 := by
    rw [time.half_eq]
    field_simp
    ring
  have pi4 : 0 ≤ 4 / π - 1 := by
    rw [sub_nonneg, le_div_iff₀ pi_pos]
    linarith [pi_le_four]
  have word : (4 / π - 1) * b.shear ^ 2 * (stepScale p t ^ 2) ^ 2 / b.depth ^ 2 ≤
      (4 / b.piLower - 1) * b.shear ^ 2 * (b.kinematic * c.stop) ^ 2 / b.depth ^ 2 := by
    have lo : 4 / π ≤ 4 / b.piLower := div_le_div_of_nonneg_left (by norm_num)
      basis.piLowerWord pi.1
    have sq : (stepScale p t ^ 2) ^ 2 ≤ (b.kinematic * c.stop) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) time.scale_sq_le 2
    have h2 : 0 < b.depth ^ 2 := by have := basis.parameters 0; positivity
    rw [div_le_div_iff_of_pos_right h2]
    have := sq_nonneg b.shear
    have : 0 ≤ (4 / π - 1) * b.shear ^ 2 := mul_nonneg pi4 this
    calc (4 / π - 1) * b.shear ^ 2 * (stepScale p t ^ 2) ^ 2 ≤
          (4 / π - 1) * b.shear ^ 2 * (b.kinematic * c.stop) ^ 2 :=
          mul_le_mul_of_nonneg_left sq this
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (sq_nonneg _)
  calc _ ≤ _ := native
    _ ≤ 4 * b.shear ^ 2 * stepScale p t ^ 2 / stepHalf p t ^ 2 * ((4 - π) / (16 * π)) :=
        mul_le_mul_of_nonneg_left moment K0
    _ = _ := value
    _ ≤ _ := word

/-- **speedBound.** `∫ (1 - s) U² ≤ (4 / π_lo - 1) S² d2² / h² ≤ γ_1`. -/
theorem speedBound_step (basis : SharpBasisRows b) (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    (time : StepTime b c p t) (rows : LayerClosedRows b c k r w) :
    ∫ s, (1 - s) * speed (profileCoefficients p k0 k b.shear t) s ^ 2 ∂unitMeasure ≤ w.speed := by
  rw [speedWhole_eq]
  exact (speed_closed basis pi time).trans rows.speedRow

/-- The shear integrand split: `∫_a0^A (a³ R² + 3 a³ E_A) = ∫_a0^A a³ R² + 3 E_A (A⁴ - a0⁴) / 4`. -/
theorem shear_split (a0 A E : ℝ) :
    ∫ a in a0..A, (a ^ 3 * erfc a ^ 2 + 3 * a ^ 3 * E) =
      (∫ a in a0..A, a ^ 3 * erfc a ^ 2) + 3 * E * (A ^ 4 - a0 ^ 4) / 4 := by
  have c1 : Continuous fun a : ℝ => a ^ 3 * erfc a ^ 2 := (continuous_pow 3).mul (continuous_erfc.pow 2)
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun a : ℝ => 3 * a ^ 3 * E).intervalIntegrable _ _)]
  congr 1
  have : ∫ a in a0..A, 3 * a ^ 3 * E = 3 * E * ∫ a in a0..A, a ^ 3 := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext a
    ring
  rw [this, integral_pow]
  ring

/-- `S² / A⁴ = 16 S² δ⁴ / h⁴`. -/
theorem StepTime.fourth_eq (time : StepTime b c p t) (S : ℝ) :
    S ^ 2 / stepHalf p t ^ 4 = 16 * S ^ 2 * (stepScale p t ^ 2) ^ 2 / b.depth ^ 4 := by
  have := time.scale_pos.ne'
  rw [time.half_eq]
  field_simp
  ring

/-- `4 S² δ² / A² = 16 S² δ⁴ / h²`. -/
theorem StepTime.second_eq (time : StepTime b c p t) (S : ℝ) :
    4 * S ^ 2 * stepScale p t ^ 2 / stepHalf p t ^ 2 =
      16 * S ^ 2 * (stepScale p t ^ 2) ^ 2 / b.depth ^ 2 := by
  have := time.scale_pos.ne'
  rw [time.half_eq]
  field_simp
  ring

/-- The cubic decay word at a far depth `z ≤ 2 A²`, `A ≥ 8`, is at least `1 / (2 A⁶)`. -/
theorem cubicDecay_ge {A z : ℝ} (hA : 8 ≤ A) (hz : 0 ≤ z) (hzA : z ≤ 2 * A ^ 2) :
    1 / (2 * A ^ 6) ≤ cubicDecay z := by
  refine le_trans ?_ (cubicDecay_anti hz hzA)
  unfold cubicDecay
  apply one_div_le_one_div_of_le (by positivity)
  have a2 : 64 ≤ A ^ 2 := by nlinarith
  have a4 : 64 * A ^ 2 ≤ A ^ 4 := by nlinarith
  have a6 : 64 * A ^ 4 ≤ A ^ 6 := by nlinarith
  nlinarith

/-- The shear functional over `[0, s0]` below `(S² δ⁴ / h⁴) (16 ∫_{a0}^A a³ erfc² + 12 A⁴ E_A)`. -/
theorem shear_layer (basis : SharpBasisRows b) (time : StepTime b c p t) {s0 : ℝ} (h0 : 0 ≤ s0)
    (h1 : s0 ≤ 1) :
    ∫ s in (0 : ℝ)..s0, (1 - s) ^ 3 * stepShear p b.shear t s ^ 2 ≤
      b.shear ^ 2 * (stepScale p t ^ 2) ^ 2 / b.depth ^ 4 *
        (16 * ∫ a in stepHalf p t * (1 - s0)..stepHalf p t, a ^ 3 * erfc a ^ 2) +
      b.shear ^ 2 * (stepScale p t ^ 2) ^ 2 / b.depth ^ 4 *
        (12 * (stepHalf p t ^ 4 * exp (-stepHalf p t ^ 2))) := by
  have hS := basis.shearWord.le
  have ht := time.positive
  have native := shear_native (p := p) hS ht h0 h1
  rw [shear_split, time.fourth_eq] at native
  have a0 : 0 ≤ stepHalf p t * (1 - s0) := mul_nonneg (stepHalf_pos p ht).le (by linarith)
  have drop : 3 * exp (-stepHalf p t ^ 2) * (stepHalf p t ^ 4 - (stepHalf p t * (1 - s0)) ^ 4) / 4
      ≤ 3 / 4 * (stepHalf p t ^ 4 * exp (-stepHalf p t ^ 2)) := by
    have := pow_nonneg a0 4
    have := exp_pos (-stepHalf p t ^ 2)
    nlinarith
  have K0 : 0 ≤ 16 * b.shear ^ 2 * (stepScale p t ^ 2) ^ 2 / b.depth ^ 4 := by
    have := basis.parameters 0
    positivity
  calc _ ≤ _ := native
    _ ≤ 16 * b.shear ^ 2 * (stepScale p t ^ 2) ^ 2 / b.depth ^ 4 *
          ((∫ a in stepHalf p t * (1 - s0)..stepHalf p t, a ^ 3 * erfc a ^ 2) +
            3 / 4 * (stepHalf p t ^ 4 * exp (-stepHalf p t ^ 2))) := by gcongr
    _ = _ := by ring

/-- `(3 - 8 / π + 12 ε) ≤ 3 - 8 / π_hi` for `ε = A⁴ exp (-A²)`, `A ≥ 8`. -/
theorem shear_gap (sep : PiSeparated b) {A : ℝ} (hA : 8 ≤ A) :
    3 - 8 / π + 12 * (A ^ 4 * exp (-A ^ 2)) ≤ 3 - 8 / b.piUpper := by
  have decay := fourth_gauss_le hA
  have gap := sep.upperGap
  have num : (12 : ℝ) * (4096 * (2 ^ 92)⁻¹) ≤ 8 * (6 / 10 ^ 18) := by norm_num
  have e1 : 8 / π = 8 * (1 / π) := by ring
  have e2 : 8 / b.piUpper = 8 * (1 / b.piUpper) := by ring
  rw [e1, e2]
  nlinarith

/-- The shear functional below its closed form, through the upper pi gap. -/
theorem shear_closed (basis : SharpBasisRows b) (sep : PiSeparated b) (time : StepTime b c p t) :
    ∫ s in (0 : ℝ)..1, (1 - s) ^ 3 * stepShear p b.shear t s ^ 2 ≤
      (3 - 8 / b.piUpper) * b.shear ^ 2 * (b.kinematic * c.stop) ^ 2 / b.depth ^ 4 := by
  have hA := stepHalf_pos p time.positive
  have bound := shear_layer basis time zero_le_one le_rfl
  rw [sub_self, mul_zero] at bound
  have moment := integral_cube_mul_erfc_sq_le hA.le
  have gap := shear_gap sep time.half_ge
  have h4 : 0 < b.depth ^ 4 := by have := basis.parameters 0; positivity
  have K0 : 0 ≤ b.shear ^ 2 * (stepScale p t ^ 2) ^ 2 / b.depth ^ 4 := by positivity
  have sixteen : 16 * ((3 * π - 8) / (16 * π)) = 3 - 8 / π := by field_simp
  have pi3 : 0 ≤ 3 - 8 / b.piUpper := by
    have := sep.pi.2
    rw [sub_nonneg, div_le_iff₀ (by linarith [pi_gt_three])]
    linarith [pi_gt_three]
  have sq : (stepScale p t ^ 2) ^ 2 ≤ (b.kinematic * c.stop) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) time.scale_sq_le 2
  calc _ ≤ _ := bound
    _ ≤ b.shear ^ 2 * (stepScale p t ^ 2) ^ 2 / b.depth ^ 4 *
          (3 - 8 / π + 12 * (stepHalf p t ^ 4 * exp (-stepHalf p t ^ 2))) := by
        rw [← sixteen, ← mul_add]
        gcongr
    _ ≤ b.shear ^ 2 * (stepScale p t ^ 2) ^ 2 / b.depth ^ 4 * (3 - 8 / b.piUpper) :=
        mul_le_mul_of_nonneg_left gap K0
    _ ≤ b.shear ^ 2 * (b.kinematic * c.stop) ^ 2 / b.depth ^ 4 * (3 - 8 / b.piUpper) := by
        gcongr
    _ = _ := by ring

/-- **shearBound.** `∫ (1 - s)³ g² ≤ (3 - 8 / π_hi) S² d2² / h⁴ ≤ γ_3`. -/
theorem shearBound_step (basis : SharpBasisRows b) (sep : PiSeparated b)
    (time : StepTime b c p t) (rows : LayerClosedRows b c k r w) :
    ∫ s, (1 - s) ^ 3 * shear (profileCoefficients p k0 k b.shear t) s ^ 2 ∂unitMeasure ≤
      w.shear := by
  rw [shearWhole_eq]
  exact (shear_closed basis sep time).trans rows.shearRow

/-- `c = ψ*` is below the basis word `ψ`. -/
theorem rootPi_le (basis : SharpBasisRows b) (pi : b.piLower ≤ π ∧ π ≤ b.piUpper) :
    rootPi ≤ b.psi := by
  have := psiStar_le basis pi
  unfold psiStar at this
  exact this

/-- The weight gap: `c / √2 + 2 ε ≤ ψ r` for `0 ≤ ε ≤ 4096 / 2^92` under `ψ² π_lo ≥ 1`,
`2 r² ≥ 1` and the separated pi words. -/
theorem weight_gap (basis : SharpBasisRows b) (sep : PiSeparated b) {r ε : ℝ}
    (half : 0 < r ∧ 1 ≤ 2 * r ^ 2) (h0 : 0 ≤ ε) (hε : ε ≤ 4096 * (2 ^ 92 : ℝ)⁻¹) :
    rootPi / Real.sqrt 2 + 2 * ε ≤ b.psi * r := by
  have gap := sep.lowerGap basis.piLowerWord
  have c0 := rootPi_pos
  have r2 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have c1 : rootPi ≤ 1 := by
    rw [rootPi, inv_le_one₀ (Real.sqrt_pos.2 pi_pos)]
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [pi_gt_three])
  have q1 : rootPi / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have x0 : 0 ≤ rootPi / Real.sqrt 2 + 2 * ε := by positivity
  have y0 : 0 ≤ b.psi * r := mul_nonneg basis.psiWord.le half.1.le
  rw [← pow_le_pow_iff_left₀ x0 y0 two_ne_zero]
  have lhs : (rootPi / Real.sqrt 2 + 2 * ε) ^ 2 ≤ 1 / (2 * π) + 5 * ε := by
    have sq : (rootPi / Real.sqrt 2) ^ 2 = 1 / (2 * π) := by
      rw [div_pow, rootPi_sq, s2]
      field_simp
    have e1 : ε ≤ 1 / 4 := hε.trans (by norm_num)
    nlinarith
  have rhs : 1 / (2 * b.piLower) ≤ (b.psi * r) ^ 2 := by
    have psi : 1 / b.piLower ≤ b.psi ^ 2 := by
      rw [div_le_iff₀ basis.piLowerWord]
      linarith [basis.psiRow]
    have rr : 1 / 2 ≤ r ^ 2 := by linarith [half.2]
    have : 1 / (2 * b.piLower) = 1 / b.piLower * (1 / 2) := by field_simp
    rw [this, mul_pow]
    exact mul_le_mul psi rr (by norm_num) (sq_nonneg _)
  have middle : 1 / (2 * π) + 5 * ε ≤ 1 / (2 * b.piLower) := by
    have num : (5 : ℝ) * (4096 * (2 ^ 92)⁻¹) ≤ (3 / 10 ^ 18) / 2 := by norm_num
    have e1 : 1 / (2 * π) = (1 / π) / 2 := by field_simp
    have e2 : 1 / (2 * b.piLower) = (1 / b.piLower) / 2 := by field_simp
    rw [e1, e2]
    linarith
  linarith

/-- **weightBound.** `‖U + h (1 - s) g‖² ≤ 4 S² d2 σ² ψ r / h ≤ γ_W`, through the lower pi
gap. -/
theorem weightBound_step (basis : SharpBasisRows b) (sep : PiSeparated b)
    (time : StepTime b c p t) (rows : LayerClosedRows b c k r w) :
    ‖layerWeight p (profileCoefficients p k0 k b.shear t)‖ ^ 2 ≤ w.weight := by
  have hS := basis.shearWord.le
  have ht := time.positive
  have hA := stepHalf_pos p ht
  have A8 := time.half_ge
  have δ := time.scale_pos
  rw [norm_sq_of_ae (layerWeight_profile p k0 k b.shear t)]
  have native := weight_native (p := p) hS ht
  set A := stepHalf p t with hAdef
  set E := exp (-A ^ 2)
  have split : ∫ a in (0 : ℝ)..A, (rootPi ^ 2 * exp (-2 * a ^ 2) + (2 * rootPi * A + A ^ 2) * E) =
      rootPi ^ 2 * (∫ a in (0 : ℝ)..A, exp (-2 * a ^ 2)) + A * ((2 * rootPi * A + A ^ 2) * E) := by
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun a : ℝ => rootPi ^ 2 * exp (-2 * a ^ 2)).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [split] at native
  have gauss := integral_gauss_le (β := 2) (X := A) two_pos
  have c0 := rootPi_pos
  have c1 : rootPi ≤ 1 := by
    rw [rootPi, inv_le_one₀ (Real.sqrt_pos.2 pi_pos)]
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [pi_gt_three])
  have E0 : 0 ≤ E := (exp_pos _).le
  have decay : A ^ 4 * E ≤ 4096 * (2 ^ 92 : ℝ)⁻¹ := fourth_gauss_le A8
  have poly : A * ((2 * rootPi * A + A ^ 2) * E) ≤ A ^ 4 * E := by
    have hA2 : A + 2 * rootPi ≤ A ^ 2 := by nlinarith
    have : A * (2 * rootPi * A + A ^ 2) ≤ A ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_left hA2 (sq_nonneg A)]
    nlinarith
  have value : rootPi ^ 2 * (Real.sqrt π / (2 * Real.sqrt 2)) = rootPi / Real.sqrt 2 / 2 := by
    have e : rootPi ^ 2 * Real.sqrt π = rootPi := by
      rw [sq, mul_assoc, rootPi_mul_sqrt, mul_one]
    rw [mul_div_assoc', e]
    ring
  have inner : rootPi ^ 2 * (∫ a in (0 : ℝ)..A, exp (-2 * a ^ 2)) + A * ((2 * rootPi * A + A ^ 2) * E)
      ≤ (rootPi / Real.sqrt 2 + 2 * (A ^ 4 * E)) / 2 := by
    have := mul_le_mul_of_nonneg_left gauss (sq_nonneg rootPi)
    rw [value] at this
    linarith
  have gap := weight_gap basis sep rows.halfRow (by positivity) decay
  have K : 4 * b.shear ^ 2 * stepScale p t ^ 2 / A =
      2 * (4 * b.shear ^ 2 * stepScale p t ^ 2 * stepScale p t / b.depth) := by
    rw [hAdef, time.half_eq]
    field_simp
  have K0 : 0 ≤ 4 * b.shear ^ 2 * stepScale p t ^ 2 / A := by positivity
  have h0 := basis.parameters 0
  have D0 : 0 ≤ b.kinematic * c.stop :=
    mul_nonneg time.kinematic_pos.le (ht.le.trans time.before)
  have cube : stepScale p t ^ 2 * stepScale p t ≤ (b.kinematic * c.stop) * c.root ^ 2 :=
    mul_le_mul time.scale_sq_le time.scale_le δ.le D0
  calc _ ≤ _ := native
    _ ≤ 4 * b.shear ^ 2 * stepScale p t ^ 2 / A * ((rootPi / Real.sqrt 2 + 2 * (A ^ 4 * E)) / 2) :=
        mul_le_mul_of_nonneg_left inner K0
    _ = 4 * b.shear ^ 2 * (stepScale p t ^ 2 * stepScale p t) / b.depth *
          (rootPi / Real.sqrt 2 + 2 * (A ^ 4 * E)) := by rw [K]; ring
    _ ≤ 4 * b.shear ^ 2 * ((b.kinematic * c.stop) * c.root ^ 2) / b.depth * (b.psi * r.half) := by
        gcongr
    _ = _ := by ring
    _ ≤ w.weight := rows.weightRow

/-- **massBound.** `∫ |U| √(1 - s) ≤ 16 s2 ψ S d2 σ ih / (15 h) ≤ m`. -/
theorem massBound_step (basis : SharpBasisRows b) (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    (time : StepTime b c p t) (rows : LayerClosedRows b c k r w) :
    ∫ s, |speed (profileCoefficients p k0 k b.shear t) s| * Real.sqrt (1 - s) ∂unitMeasure ≤
      w.mass := by
  have hS := basis.shearWord.le
  have ht := time.positive
  have hA := stepHalf_pos p ht
  have δ := time.scale_pos
  have h0 : 0 < b.depth := basis.parameters 0
  rw [mass_eq p k0 k hS ht]
  have native := mass_native (p := p) hS ht
  have moment := integral_sqrt_mul_ierfc_le hA.le
  have rA := Real.sqrt_pos.2 hA
  have K0 : 0 ≤ 2 * b.shear * stepScale p t / Real.sqrt (stepHalf p t) * (stepHalf p t)⁻¹ := by
    positivity
  have rh := Real.sqrt_pos.2 h0
  have rd := Real.sqrt_pos.2 δ
  have rootA : Real.sqrt (stepHalf p t) = Real.sqrt b.depth / (Real.sqrt 2 * Real.sqrt (stepScale p t)) := by
    rw [time.half_eq, Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by norm_num)]
  have value : 2 * b.shear * stepScale p t / Real.sqrt (stepHalf p t) * (stepHalf p t)⁻¹ *
      (4 * rootPi / 15) = 16 * Real.sqrt 2 / 15 * rootPi * b.shear * stepScale p t ^ 2 *
        Real.sqrt (stepScale p t) * (Real.sqrt b.depth)⁻¹ / b.depth := by
    rw [rootA, time.half_eq]
    field_simp
    ring
  have two : Real.sqrt 2 ≤ r.two := by
    calc Real.sqrt 2 ≤ Real.sqrt (r.two ^ 2) := Real.sqrt_le_sqrt rows.twoRow.2
      _ = r.two := Real.sqrt_sq rows.twoRow.1
  have inv : (Real.sqrt b.depth)⁻¹ ≤ r.inverse := by
    rw [inv_le_iff_one_le_mul₀ rh]
    have sq : (1 : ℝ) ^ 2 ≤ (Real.sqrt b.depth * r.inverse) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h0.le, one_pow]
      linarith [rows.inverseRow.2]
    have := (pow_le_pow_iff_left₀ zero_le_one (mul_nonneg rh.le rows.inverseRow.1)
      two_ne_zero).1 sq
    linarith
  have psi := rootPi_le basis pi
  have dd := time.scale_sq_le
  have rr := time.root_le
  have t0 := rows.twoRow.1
  have i0 := rows.inverseRow.1
  have p0 := basis.psiWord.le
  have D0 : 0 ≤ b.kinematic * c.stop := mul_nonneg time.kinematic_pos.le (ht.le.trans time.before)
  have s0 := time.rootWord.le
  have c0 := rootPi_pos
  calc _ ≤ _ := native
    _ ≤ 2 * b.shear * stepScale p t / Real.sqrt (stepHalf p t) * (stepHalf p t)⁻¹ *
          (4 * rootPi / 15) := mul_le_mul_of_nonneg_left moment K0
    _ = _ := value
    _ ≤ 16 * r.two / 15 * b.psi * b.shear * (b.kinematic * c.stop) * c.root * r.inverse /
          b.depth := by gcongr
    _ ≤ w.mass := rows.massRow

/-- **surfaceBound.** `|U_s| ≤ 2 S δ c ≤ 2 S σ² ψ ≤ s`. -/
theorem surfaceBound_step (basis : SharpBasisRows b) (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    (time : StepTime b c p t) (rows : LayerClosedRows b c k r w) :
    |surface (profileCoefficients p k0 k b.shear t)| ≤ w.surface := by
  have hS := basis.shearWord.le
  obtain ⟨u0, u1⟩ := surface_le p b.shear hS time.positive
  rw [surface_profile, abs_of_nonneg u0]
  have psi := rootPi_le basis pi
  have := rootPi_pos
  calc _ ≤ _ := u1
    _ ≤ 2 * b.shear * c.root ^ 2 * b.psi := by
        gcongr
        exact time.scale_le
    _ ≤ w.surface := rows.surfaceRow

/-- `x2 = δ² a0² / (ν t1)` with `a0 = A (1 - s0)`. -/
theorem StepTime.farDepth_eq (time : StepTime b c p t) (s0 : ℝ) :
    farDepth b c s0 = stepScale p t ^ 2 * (stepHalf p t * (1 - s0)) ^ 2 /
      (b.kinematic * c.stop) := by
  unfold farDepth
  rw [← time.depth, depth_eq p time.positive s0]
  ring

/-- `0 ≤ x2 ≤ a0²`. -/
theorem StepTime.farDepth_le (time : StepTime b c p t) (s0 : ℝ) :
    0 ≤ farDepth b c s0 ∧ farDepth b c s0 ≤ (stepHalf p t * (1 - s0)) ^ 2 := by
  have D : 0 < b.kinematic * c.stop :=
    mul_pos time.kinematic_pos (time.positive.trans_le time.before)
  rw [time.farDepth_eq]
  constructor
  · positivity
  · rw [div_le_iff₀ D]
    have := mul_le_mul_of_nonneg_right time.scale_sq_le (sq_nonneg (stepHalf p t * (1 - s0)))
    linarith

/-- `exp (-a0²)² ≤ cubicDecay (2 x2)`. -/
theorem StepTime.far_decay (time : StepTime b c p t) (s0 : ℝ) :
    exp (-(stepHalf p t * (1 - s0)) ^ 2) ^ 2 ≤ cubicDecay (2 * farDepth b c s0) := by
  obtain ⟨x0, x1⟩ := time.farDepth_le s0
  refine le_trans ?_ (exp_neg_le_cubicDecay (by positivity))
  rw [← exp_nat_mul]
  apply exp_le_exp.mpr
  push_cast
  linarith

/-- The far speed algebra: `S² δ⁴ c² E² / (h² a0⁴) · (π_lo x2² h²) ≤ S² D² c3` for
`x2 = δ² a0² / D`, `δ² ≤ D`, `E² ≤ c3`, `π_lo ≤ π`. -/
theorem far_speed_algebra {S δ D a0 h πl E c3 : ℝ} (hδ : 0 < δ) (hD : δ ^ 2 ≤ D) (ha : 0 < a0)
    (hh : 0 < h) (hπl : 0 < πl) (hπ : πl ≤ π) (hE : E ^ 2 ≤ c3) :
    S ^ 2 * (δ ^ 2) ^ 2 * (rootPi ^ 2 * E ^ 2) / (h ^ 2 * a0 ^ 4) *
      (πl * (δ ^ 2 * a0 ^ 2 / D) ^ 2 * h ^ 2) ≤ S ^ 2 * D ^ 2 * c3 := by
  have D0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have e : S ^ 2 * (δ ^ 2) ^ 2 * (rootPi ^ 2 * E ^ 2) / (h ^ 2 * a0 ^ 4) *
      (πl * (δ ^ 2 * a0 ^ 2 / D) ^ 2 * h ^ 2) =
      S ^ 2 * ((δ ^ 2) ^ 4 / D ^ 2) * (E ^ 2 * (πl / π)) := by
    rw [rootPi_sq]
    field_simp
  rw [e]
  have q : (δ ^ 2) ^ 4 / D ^ 2 ≤ D ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (sq_nonneg δ) hD 4
    nlinarith
  have r : E ^ 2 * (πl / π) ≤ c3 := by
    have : πl / π ≤ 1 := (div_le_one pi_pos).2 hπ
    nlinarith [sq_nonneg E]
  have := sq_nonneg S
  calc S ^ 2 * ((δ ^ 2) ^ 4 / D ^ 2) * (E ^ 2 * (πl / π)) ≤ S ^ 2 * D ^ 2 * (E ^ 2 * (πl / π)) := by
        gcongr
    _ ≤ S ^ 2 * D ^ 2 * c3 := by gcongr

/-- **speedFarBound.** The far speed word: `0` at level `0`, the whole word, or the cubic far
form. -/
theorem speedFarBound_step (basis : SharpBasisRows b) (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    (time : StepTime b c p t) (rows : LayerClosedRows b c k r w) :
    ∫ s in Icc 0 w.level, (1 - s) * speed (profileCoefficients p k0 k b.shear t) s ^ 2
      ∂unitMeasure ≤ w.speedFar := by
  obtain ⟨l0, l1⟩ := rows.levelRow
  rw [speedPart_eq p k0 k b.shear t l0 l1]
  have hS := basis.shearWord.le
  have ht := time.positive
  rcases rows.speedFarRow with ⟨zero, pos⟩ | whole | ⟨lt, far⟩
  · rw [zero, intervalIntegral.integral_same]
    exact pos
  · have mono := intervalIntegral.integral_mono_interval (μ := volume) (a := 0) (b := w.level)
      (c := 0) (d := 1) (f := fun s => (1 - s) * stepSpeed p b.shear t s ^ 2) le_rfl l0 l1
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs =>
        mul_nonneg (by linarith [hs.2]) (sq_nonneg _)))
      (((continuous_const.sub continuous_id).mul
        ((continuous_stepSpeed p b.shear t).pow 2)).intervalIntegrable _ _)
    exact mono.trans ((speed_closed basis pi time).trans whole)
  · have hA := stepHalf_pos p ht
    set a0 := stepHalf p t * (1 - w.level) with ha0
    have a0pos : 0 < a0 := mul_pos hA (by linarith)
    have a0le : a0 ≤ stepHalf p t := by nlinarith
    have native := speed_native (p := p) hS ht l0 l1
    have moment := integral_mul_ierfc_sq_far a0pos a0le
    rw [time.second_eq] at native
    have h0 : 0 < b.depth := basis.parameters 0
    have δ := time.scale_pos
    have K0 : 0 ≤ 16 * b.shear ^ 2 * (stepScale p t ^ 2) ^ 2 / b.depth ^ 2 := by positivity
    have bound := native.trans (mul_le_mul_of_nonneg_left moment K0)
    have value : 16 * b.shear ^ 2 * (stepScale p t ^ 2) ^ 2 / b.depth ^ 2 *
        (rootPi ^ 2 * exp (-a0 ^ 2) ^ 2 / (16 * a0 ^ 4)) =
        b.shear ^ 2 * (stepScale p t ^ 2) ^ 2 * (rootPi ^ 2 * exp (-a0 ^ 2) ^ 2) /
          (b.depth ^ 2 * a0 ^ 4) := by
      field_simp
    rw [value] at bound
    have alg := far_speed_algebra (S := b.shear) (E := exp (-a0 ^ 2))
      (c3 := cubicDecay (2 * farDepth b c w.level)) δ time.scale_sq_le a0pos h0
      basis.piLowerWord pi.1 (time.far_decay w.level)
    have fd : farDepth b c w.level = stepScale p t ^ 2 * a0 ^ 2 / (b.kinematic * c.stop) :=
      time.farDepth_eq w.level
    rw [← fd] at alg
    have D0 : 0 < b.kinematic * c.stop :=
      mul_pos time.kinematic_pos (ht.trans_le time.before)
    have x2 : 0 < farDepth b c w.level := by
      rw [time.farDepth_eq]
      positivity
    have den : 0 < b.piLower * farDepth b c w.level ^ 2 * b.depth ^ 2 := by
      have := basis.piLowerWord
      positivity
    refine bound.trans ?_
    rw [← mul_le_mul_iff_of_pos_right den]
    exact alg.trans far

/-- **shearFarBound.** The far shear word: `0` at level `0`, the whole word, or the cubic far
form, the slab excess absorbed by the lower pi gap. -/
theorem shearFarBound_step (basis : SharpBasisRows b) (sep : PiSeparated b)
    (time : StepTime b c p t) (rows : LayerClosedRows b c k r w) :
    ∫ s in Icc 0 w.level, (1 - s) ^ 3 * shear (profileCoefficients p k0 k b.shear t) s ^ 2
      ∂unitMeasure ≤ w.shearFar := by
  obtain ⟨l0, l1⟩ := rows.levelRow
  rw [shearPart_eq p k0 k b.shear t l0 l1]
  have ht := time.positive
  rcases rows.shearFarRow with ⟨zero, pos⟩ | whole | ⟨lt, far⟩
  · rw [zero, intervalIntegral.integral_same]
    exact pos
  · have mono := intervalIntegral.integral_mono_interval (μ := volume) (a := 0) (b := w.level)
      (c := 0) (d := 1) (f := fun s => (1 - s) ^ 3 * stepShear p b.shear t s ^ 2) le_rfl l0 l1
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs =>
        mul_nonneg (pow_nonneg (by linarith [hs.2]) 3) (sq_nonneg _)))
      ((((continuous_const.sub continuous_id).pow 3).mul
        ((continuous_stepShear p b.shear t).pow 2)).intervalIntegrable _ _)
    exact mono.trans ((shear_closed basis sep time).trans whole)
  · have hA := stepHalf_pos p ht
    have A8 := time.half_ge
    set A := stepHalf p t with hAdef
    set a0 := A * (1 - w.level) with ha0
    have a0pos : 0 < a0 := mul_pos hA (by linarith)
    have a0le : a0 ≤ A := by nlinarith
    have layer := shear_layer basis time l0 l1 (p := p)
    have moment := integral_cube_mul_erfc_sq_far a0pos a0le
    have h0 : 0 < b.depth := basis.parameters 0
    have δ := time.scale_pos
    set K := b.shear ^ 2 * (stepScale p t ^ 2) ^ 2 / b.depth ^ 4 with hK
    have K0 : 0 ≤ K := by positivity
    set E := exp (-A ^ 2) with hE
    set c3 := cubicDecay (2 * farDepth b c w.level) with hc3
    have bound : ∫ s in (0 : ℝ)..w.level, (1 - s) ^ 3 * stepShear p b.shear t s ^ 2 ≤
        4 * K * (rootPi ^ 2 * exp (-a0 ^ 2) ^ 2 + 3 * (A ^ 4 * E)) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left moment (by norm_num :
        (0 : ℝ) ≤ 16)) K0
      linarith
    -- the bracket is below `c3 / π_lo`
    obtain ⟨x0, x1⟩ := time.farDepth_le w.level
    have decayE := time.far_decay w.level
    rw [← ha0] at decayE
    have c3ge : 1 / (2 * A ^ 6) ≤ c3 := cubicDecay_ge A8 (by positivity) (by
      rw [← ha0] at x1
      have : a0 ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ a0pos.le a0le 2
      linarith)
    have gap := sep.lowerGap basis.piLowerWord
    have tenth := tenth_gauss_le A8
    have excess : 3 * (A ^ 4 * E) ≤ c3 * (1 / b.piLower - 1 / π) := by
      have six : 6 * (A ^ 10 * E) ≤ 1 / b.piLower - 1 / π := by
        have num : (6 : ℝ) * (64 ^ 5 * (2 ^ 92)⁻¹) ≤ 3 / 10 ^ 18 := by norm_num
        linarith
      have A6 : 0 < A ^ 6 := by positivity
      have : 3 * (A ^ 4 * E) = 1 / (2 * A ^ 6) * (6 * (A ^ 10 * E)) := by
        field_simp
        ring
      rw [this]
      have g0 : 0 ≤ 1 / b.piLower - 1 / π := by linarith
      exact mul_le_mul c3ge six (by positivity) (le_trans (by positivity) c3ge)
    have main : rootPi ^ 2 * exp (-a0 ^ 2) ^ 2 ≤ c3 * (1 / π) := by
      rw [rootPi_sq, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right decayE (by positivity)
    have bracket : rootPi ^ 2 * exp (-a0 ^ 2) ^ 2 + 3 * (A ^ 4 * E) ≤ c3 / b.piLower := by
      have : c3 / b.piLower = c3 * (1 / π) + c3 * (1 / b.piLower - 1 / π) := by ring
      linarith
    have D0 : 0 < b.kinematic * c.stop :=
      mul_pos time.kinematic_pos (ht.trans_le time.before)
    have sq : (stepScale p t ^ 2) ^ 2 ≤ (b.kinematic * c.stop) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) time.scale_sq_le 2
    have word : 4 * K * (rootPi ^ 2 * exp (-a0 ^ 2) ^ 2 + 3 * (A ^ 4 * E)) ≤
        4 * b.shear ^ 2 * (b.kinematic * c.stop) ^ 2 * c3 / (b.piLower * b.depth ^ 4) := by
      have c0 : 0 ≤ c3 := le_trans (by positivity) c3ge
      have br0 : 0 ≤ rootPi ^ 2 * exp (-a0 ^ 2) ^ 2 + 3 * (A ^ 4 * E) := by positivity
      calc 4 * K * (rootPi ^ 2 * exp (-a0 ^ 2) ^ 2 + 3 * (A ^ 4 * E)) ≤
            4 * K * (c3 / b.piLower) := mul_le_mul_of_nonneg_left bracket (by positivity)
        _ = 4 * b.shear ^ 2 * (stepScale p t ^ 2) ^ 2 * c3 / (b.piLower * b.depth ^ 4) := by
            rw [hK]
            field_simp
        _ ≤ _ := by
            have := basis.piLowerWord
            gcongr
    refine bound.trans (word.trans ?_)
    have den : 0 < b.piLower * b.depth ^ 4 := by
      have := basis.piLowerWord
      positivity
    rw [div_le_iff₀ den]
    exact far

/-! ### The physical layer premise -/

/-- The fields of `PhysicalLayerAt` that this file does not discharge: the carry, the cross word
and the lift (they need the jet and lift majorants of `DriftStepMajorants`). -/
structure LayerRest (p : Point) (k0 : ℝ) (k : Frequency) (c : DriftCoefficients)
    (w : LayerWords) : Prop where
  carryBound : ‖physicalCarry p k0 k c‖ ^ 2 ≤ w.carry
  crossBound : |inner ℝ (layerWeight p c) (physicalCarry p k0 k c)| ≤ w.cross
  liftBound : Real.sqrt
    (‖(lift c).1.1 - ((k0 * waveNumber k) ^ 2 * p.1.depth) • Kstar (lift c).2.2‖ ^ 2 +
      ‖(lift c).1.2 + ((k0 * waveNumber k) ^ 2 * p.1.depth) • Kstar (lift c).2.1‖ ^ 2) ≤ w.lift

/-- **The physical layer premise of the step.** At a time `0 < t ≤ t1` of a sharp cell, with the
basis rows, separated pi words and the closed-form rows of the layer words, the step profile
obeys `PhysicalLayerAt` at those words, given the remaining carry, cross and lift fields. -/
theorem physicalLayerAt_step (basis : SharpBasisRows b) (sep : PiSeparated b)
    (time : StepTime b c p t) (rows : LayerClosedRows b c k r w)
    (rest : LayerRest p k0 k (profileCoefficients p k0 k b.shear t) w) :
    PhysicalLayerAt p k0 k (profileCoefficients p k0 k b.shear t) w where
  weightBound := weightBound_step basis sep time rows
  carryBound := rest.carryBound
  crossBound := rest.crossBound
  speedBound := speedBound_step basis sep.pi time rows
  speedFarBound := speedFarBound_step basis sep.pi time rows
  shearBound := shearBound_step basis sep time rows
  shearFarBound := shearFarBound_step basis sep time rows
  massBound := massBound_step basis sep.pi time rows
  liftBound := rest.liftBound
  surfaceBound := surfaceBound_step basis sep.pi time rows

end Words

end

end Navier.FreeSurface.PiecewiseCharge.DriftStepLayer

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.exp_neg_64_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.exp_neg_64_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.pow_mul_gauss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.pow_mul_gauss_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.fourth_gauss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.fourth_gauss_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.tenth_gauss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.tenth_gauss_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.PiSeparated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.PiSeparated

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.PiSeparated.pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.PiSeparated.pi

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.PiSeparated.lowerGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.PiSeparated.lowerGap

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.PiSeparated.upperGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.PiSeparated.upperGap

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.integral_le_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.integral_le_layer

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.one_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.one_sub_eq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.speed_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.speed_native

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.image_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.image_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.shear_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.shear_native

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.weight_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.weight_native

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.mass_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.mass_native

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.tail_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.tail_one

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.norm_sq_of_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.norm_sq_of_ae

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.speedPart_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.speedPart_eq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.speedWhole_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.speedWhole_eq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.shearPart_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.shearPart_eq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.shearWhole_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.shearWhole_eq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.layerWeight_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.layerWeight_profile

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.mass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.mass_eq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.kinematic_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.kinematic_pos

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.scale_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.scale_sq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.scale_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.scale_sq_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.scale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.scale_pos

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.scale_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.scale_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.root_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.root_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.half_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.half_eq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.half_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.half_ge

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.LayerRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.LayerRoots

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.farDepth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.farDepth

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.LayerClosedRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.LayerClosedRows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.speed_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.speed_closed

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.speedBound_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.speedBound_step

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.shear_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.shear_split

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.fourth_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.fourth_eq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.second_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.second_eq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.cubicDecay_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.cubicDecay_ge

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.shear_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.shear_layer

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.shear_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.shear_gap

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.shear_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.shear_closed

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.shearBound_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.shearBound_step

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.rootPi_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.rootPi_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.weight_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.weight_gap

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.weightBound_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.weightBound_step

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.massBound_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.massBound_step

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.surfaceBound_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.surfaceBound_step

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.farDepth_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.farDepth_eq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.farDepth_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.farDepth_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.far_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.StepTime.far_decay

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.far_speed_algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.far_speed_algebra

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.speedFarBound_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.speedFarBound_step

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.shearFarBound_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.shearFarBound_step

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.LayerRest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.LayerRest

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.physicalLayerAt_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepLayer.physicalLayerAt_step
