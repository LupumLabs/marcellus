import Navier.FreeSurface.PiecewiseCharge.DriftStepLayer

/-! `stepAt_step` gives jet, lift, and speed majorants for the laminar step on the no-slip slab.
`physicalLayerAt_step_full` uses the jet bound to check the carry and cross words.

Jet. At the model point the jet kernel is the physical `J_x - Q h K (U χ)` (`jetKernel_scaled`),
`Q = (k0 |n|)²`. With `g, U ≥ 0`, `J_x = -(1 - s)³ g + 3 (1 - s)² U / h` has
`J_x² ≤ ((1 - s)³ g)² + (3 (1 - s)² U / h)²`; in the layer variable `g ≤ S (exp (-a²) + E_A)`,
`E_A = exp (-A²)`, and `U ≤ 2 S δ c exp (-a²)`, so the Gaussian envelopes
`∫ a⁶ exp (-2 a²) ≤ (15 / 64) √π / (2 √2)`, `∫ a⁴ exp (-2 a²) ≤ (3 / 16) √π / (2 √2)` give
`h ∫ J_x² ≤ (S² δ⁷ / h⁶) ((15 + 108 c²) g0² + (384 / 7) A⁷ E_A)`, `g0² = √(π / 2)`, below
`(S aJ* δ^(7/2) / h³)²` because the cross term `12 √45 c g0²` of `(√15 + 6 √3 c)²` exceeds the
slab excess. With `F = K (U χ)`, `0 ≤ F ≤ F (1)` and `∫ F = ∫ (1 - s) U χ`, so
`∫ F² ≤ (∫ U) (∫ (1 - s) U) ≤ (S δ² / h) (4 c S δ³ / (3 h²))`, and `Q h √h ‖F‖ ≤ Q f0* S δ^(5/2)`.
Minkowski gives `√h ‖J_x - Q h K (U χ)‖ ≤ jetExact`.

Carry and cross. `physicalCarry = V₀ + (Q h)⁻¹ jK` with `V₀ = Kstar U + (∫ U χ) 1`, pointwise in
`[0, 2 ∫ U]`, and by parts (no slip, `U (0) = 0`) `∫ W = 2 ∫ U` and
`⟨W, Kstar U⟩ = (∫ U)² + ∫ (1 - s) U²`, so `‖V‖ ≤ 2 S d2 / h + Jp ih / (q² h)` and
`|⟨W, V⟩| ≤ (2 + 4 / π_lo) S² d2² / h² + rw Jp ih / (q² h)`.

Lift. With `A0 = -2 H χ_z - 3 g χ_zz - U χ_zzz`, `A2 = g χ + U χ_z`, `|H| ≤ S c exp (-a²) / δ`,
Minkowski and `‖Kstar f‖ ≤ ∫ |f|`: `√h ‖A0‖ ≤ S aA* δ^(3/2) / h³` (the slab excess of
`18 y g` is below the gap `12 c g0* - 6 √a2*` left by `∫ ierfc² = (√2 - 1) c / 3`),
`√h ‖A2‖ ≤ S (g0* δ^(1/2) + aJ* δ^(7/2) / h³)` (the excess of `g` below the `√15` part of `aJ*`),
`∫ |Im Ĉ_z| ≤ ν S (24 c δ³ / h⁴ + Q δ² / h)` with the reflection
`∫_0^A a² erfc (2 A - a) ≤ ∫_A^{2A} u² erfc u`, `√h ‖α U² χ_z‖ ≤ α aa* S² δ^(9/2) / h³` and
`∫ |α U² χ| ≤ α a2* S² δ³ / h`; with `√(x² + y²) ≤ x + y` this is `liftExact` (`stepAt_step`,
`physicalLayerAt_step_full`). -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants

open Real Set Filter MeasureTheory
open Navier.Semantics.FreeSurfaceVertical Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily Navier.Semantics.DriftKernel Navier.Semantics.DriftLoad
open Navier.Semantics.DriftPort Navier.Semantics.DriftAllowanceBound
open Navier.Semantics.DriftSharpMeaning
open Navier.Semantics.Erfc Navier.Semantics.ErfcShape Navier.Semantics.ErfcIntegrals
open Navier.Semantics.DriftStepProfile
open DriftAllowanceRows DriftCheckedHeight DriftStepLayer

set_option autoImplicit false

noncomputable section

attribute [local fun_prop] continuous_ierfc continuous_erfc

/-! ### Primitives of continuous classes -/

/-- `K` of a continuous class is the primitive of the profile. -/
theorem K_toL2 {f : ℝ → ℝ} (hf : Continuous f) :
    (K (toL2 hf) : ℝ → ℝ) =ᵐ[unitMeasure] fun s => ∫ σ in (0 : ℝ)..s, f σ := by
  filter_upwards [K_coe (toL2 hf), ae_restrict_mem measurableSet_Icc] with s hs inside
  rw [hs, primitive_eq_interval _ inside]
  apply intervalIntegral.integral_congr_ae
  have pointwise := (ae_restrict_iff' measurableSet_Icc).mp (toL2_coe hf)
  filter_upwards [pointwise] with σ same hσ
  rw [uIoc_of_le inside.1] at hσ
  exact same ⟨hσ.1.le, hσ.2.trans inside.2⟩

/-! ### The jet in native depth -/

section Jet

variable {p : Point} {S t : ℝ}

/-- `(a - b)² ≤ a² + b²` for `a, b ≥ 0`. -/
theorem sub_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a - b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  nlinarith [mul_nonneg ha hb]

/-- `J_x² ≤ ((1 - s)³ g)² + (3 (1 - s)² U / h)²` on `[0, 1]`. -/
theorem stepJet_sq_le (hS : 0 ≤ S) (ht : 0 < t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    stepJet p S t s ^ 2 ≤ ((1 - s) ^ 3 * stepShear p S t s) ^ 2 +
      (3 * (1 - s) ^ 2 / p.1.depth * stepSpeed p S t s) ^ 2 := by
  have g0 : 0 ≤ stepShear p S t s :=
    (mul_nonneg hS (erfc_nonneg _)).trans (stepShear_bounds hS ht hs).1
  have u0 := (stepSpeed_bounds hS ht hs (p := p)).1
  have w : 0 ≤ 1 - s := by linarith [hs.2]
  have e : stepJet p S t s = 3 * (1 - s) ^ 2 / p.1.depth * stepSpeed p S t s -
      (1 - s) ^ 3 * stepShear p S t s := by
    unfold stepJet cut cutSlope
    ring
  rw [e]
  have := sub_sq_le (a := 3 * (1 - s) ^ 2 / p.1.depth * stepSpeed p S t s)
    (b := (1 - s) ^ 3 * stepShear p S t s)
    (by have := p.2.depth; positivity) (by positivity)
  linarith

/-- The shear envelope: `∫_0^1 (1 - s)⁶ g² ≤ (S² / A⁷) ∫_0^A (a⁶ exp (-2 a²) + 3 a⁶ E_A)`. -/
theorem shear_envelope (hS : 0 ≤ S) (ht : 0 < t) :
    ∫ s in (0 : ℝ)..1, ((1 - s) ^ 3 * stepShear p S t s) ^ 2 ≤
      S ^ 2 / stepHalf p t ^ 7 * ∫ a in (0 : ℝ)..stepHalf p t,
        (a ^ (2 * 3) * exp (-2 * a ^ 2) + 3 * a ^ 6 * exp (-stepHalf p t ^ 2)) := by
  have hA := stepHalf_pos p ht
  set A := stepHalf p t
  have cont : Continuous fun s => ((1 - s) ^ 3 * stepShear p S t s) ^ 2 := by
    have := continuous_stepShear p S t
    fun_prop
  have bound := integral_le_layer (s0 := 1) (F := fun s => ((1 - s) ^ 3 * stepShear p S t s) ^ 2)
    (g := fun a => S ^ 2 / A ^ 6 * (a ^ (2 * 3) * exp (-2 * a ^ 2) + 3 * a ^ 6 * exp (-A ^ 2)))
    hA zero_le_one le_rfl cont (by fun_prop) (fun s hs => by
      obtain ⟨g0, g1⟩ := stepShear_bounds hS ht hs (p := p)
      have w : 0 ≤ 1 - s := by linarith [hs.2]
      set a := A * (1 - s) with ha
      have a0 : 0 ≤ a := mul_nonneg hA.le w
      have aA : a ≤ A := by nlinarith [hs.1]
      have r1 := erfc_le_exp a0
      have e0 := erfc_nonneg (2 * A - a)
      have e1 := image_le aA hA.le
      have E1 := gauss_le_one a
      have EA := gauss_le_one A
      have gpos : 0 ≤ stepShear p S t s := (mul_nonneg hS (erfc_nonneg _)).trans g0
      have env : stepShear p S t s ≤ S * (exp (-a ^ 2) + exp (-A ^ 2)) :=
        g1.trans (mul_le_mul_of_nonneg_left (by linarith) hS)
      have two : exp (-2 * a ^ 2) = exp (-a ^ 2) ^ 2 := by
        rw [← exp_nat_mul]
        congr 1
        push_cast
        ring
      have sq : stepShear p S t s ^ 2 ≤ S ^ 2 * (exp (-2 * a ^ 2) + 3 * exp (-A ^ 2)) := by
        have := pow_le_pow_left₀ gpos env 2
        have inner : (exp (-a ^ 2) + exp (-A ^ 2)) ^ 2 ≤ exp (-2 * a ^ 2) + 3 * exp (-A ^ 2) := by
          rw [two]
          have := exp_pos (-a ^ 2)
          have := exp_pos (-A ^ 2)
          nlinarith
        calc stepShear p S t s ^ 2 ≤ (S * (exp (-a ^ 2) + exp (-A ^ 2))) ^ 2 := this
          _ = S ^ 2 * (exp (-a ^ 2) + exp (-A ^ 2)) ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left inner (sq_nonneg S)
      calc ((1 - s) ^ 3 * stepShear p S t s) ^ 2 = (1 - s) ^ 6 * stepShear p S t s ^ 2 := by ring
        _ ≤ (1 - s) ^ 6 * (S ^ 2 * (exp (-2 * a ^ 2) + 3 * exp (-A ^ 2))) :=
            mul_le_mul_of_nonneg_left sq (pow_nonneg w 6)
        _ = _ := by
            rw [one_sub_eq hA s]
            field_simp
            ring)
  rw [intervalIntegral.integral_const_mul] at bound
  simp only [sub_self, mul_zero] at bound
  calc _ ≤ _ := bound
    _ = _ := by ring

/-- The speed envelope: `∫_0^1 (1 - s)⁴ U² ≤ (4 S² δ² c² / A⁵) ∫_0^A a⁴ exp (-2 a²)`. -/
theorem speed_envelope (hS : 0 ≤ S) (ht : 0 < t) :
    ∫ s in (0 : ℝ)..1, (1 - s) ^ 4 * stepSpeed p S t s ^ 2 ≤
      4 * S ^ 2 * stepScale p t ^ 2 * rootPi ^ 2 / stepHalf p t ^ 5 *
        ∫ a in (0 : ℝ)..stepHalf p t, a ^ (2 * 2) * exp (-2 * a ^ 2) := by
  have hA := stepHalf_pos p ht
  set A := stepHalf p t
  have cont : Continuous fun s => (1 - s) ^ 4 * stepSpeed p S t s ^ 2 := by
    have := continuous_stepSpeed p S t
    fun_prop
  have bound := integral_le_layer (s0 := 1) (F := fun s => (1 - s) ^ 4 * stepSpeed p S t s ^ 2)
    (g := fun a => 4 * S ^ 2 * stepScale p t ^ 2 * rootPi ^ 2 / A ^ 4 *
      (a ^ (2 * 2) * exp (-2 * a ^ 2))) hA zero_le_one le_rfl cont (by fun_prop) (fun s hs => by
      obtain ⟨u0, u1⟩ := stepSpeed_bounds hS ht hs (p := p)
      have w : 0 ≤ 1 - s := by linarith [hs.2]
      set a := A * (1 - s) with ha
      have a0 : 0 ≤ a := mul_nonneg hA.le w
      have i1 := ierfc_le a0
      have two : exp (-2 * a ^ 2) = exp (-a ^ 2) ^ 2 := by
        rw [← exp_nat_mul]
        congr 1
        push_cast
        ring
      have env : stepSpeed p S t s ≤ 2 * S * stepScale p t * (rootPi * exp (-a ^ 2)) :=
        u1.trans (mul_le_mul_of_nonneg_left i1 (by have := (stepScale_pos p ht); positivity))
      have sq := pow_le_pow_left₀ u0 env 2
      calc (1 - s) ^ 4 * stepSpeed p S t s ^ 2 ≤
            (1 - s) ^ 4 * (2 * S * stepScale p t * (rootPi * exp (-a ^ 2))) ^ 2 :=
            mul_le_mul_of_nonneg_left sq (pow_nonneg w 4)
        _ = _ := by
            rw [two, one_sub_eq hA s]
            field_simp
            ring)
  rw [intervalIntegral.integral_const_mul] at bound
  simp only [sub_self, mul_zero] at bound
  calc _ ≤ _ := bound
    _ = _ := by ring

/-- The speed mass: `∫_0^1 U ≤ S δ / (2 A)`. -/
theorem speed_integral_le (hS : 0 ≤ S) (ht : 0 < t) :
    ∫ s in (0 : ℝ)..1, stepSpeed p S t s ≤ S * stepScale p t / (2 * stepHalf p t) := by
  have hA := stepHalf_pos p ht
  have bound := integral_le_layer (s0 := 1) (F := fun s => stepSpeed p S t s)
    (g := fun a => 2 * S * stepScale p t * ierfc a) hA zero_le_one le_rfl
    (continuous_stepSpeed p S t) (by fun_prop) (fun s hs => (stepSpeed_bounds hS ht hs).2)
  simp only [sub_self, mul_zero] at bound
  rw [intervalIntegral.integral_const_mul] at bound
  have moment := integral_ierfc_le hA.le
  have δ := stepScale_pos p ht
  calc _ ≤ _ := bound
    _ ≤ (stepHalf p t)⁻¹ * (2 * S * stepScale p t * (1 / 4)) := by gcongr
    _ = _ := by field_simp; ring

/-- The first speed moment: `∫_0^1 (1 - s) U ≤ 2 S δ c / (6 A²)`. -/
theorem speed_moment_le (hS : 0 ≤ S) (ht : 0 < t) :
    ∫ s in (0 : ℝ)..1, (1 - s) * stepSpeed p S t s ≤
      2 * S * stepScale p t * (rootPi / 6) / stepHalf p t ^ 2 := by
  have hA := stepHalf_pos p ht
  have bound := integral_le_layer (s0 := 1) (F := fun s => (1 - s) * stepSpeed p S t s)
    (g := fun a => 2 * S * stepScale p t / stepHalf p t * (a * ierfc a)) hA zero_le_one le_rfl
    ((continuous_const.sub continuous_id).mul (continuous_stepSpeed p S t)) (by fun_prop)
    (fun s hs => by
      have u1 := (stepSpeed_bounds hS ht hs (p := p)).2
      have w : 0 ≤ 1 - s := by linarith [hs.2]
      calc (1 - s) * stepSpeed p S t s ≤
            (1 - s) * (2 * S * stepScale p t * ierfc (stepHalf p t * (1 - s))) :=
            mul_le_mul_of_nonneg_left u1 w
        _ = _ := by
            rw [one_sub_eq hA s]
            field_simp)
  simp only [sub_self, mul_zero] at bound
  rw [intervalIntegral.integral_const_mul] at bound
  have moment := integral_mul_ierfc_le hA.le
  have δ := stepScale_pos p ht
  calc _ ≤ _ := bound
    _ ≤ (stepHalf p t)⁻¹ * (2 * S * stepScale p t / stepHalf p t * (rootPi / 6)) := by gcongr
    _ = _ := by field_simp

/-- `U χ ≤ U`, `U χ ≥ 0` on `[0, 1]`. -/
theorem stepCarry_bounds (hS : 0 ≤ S) (ht : 0 < t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ stepCarry p S t s ∧ stepCarry p S t s ≤ stepSpeed p S t s := by
  have u0 := (stepSpeed_bounds hS ht hs (p := p)).1
  have w : 0 ≤ 1 - s := by linarith [hs.2]
  have c0 : 0 ≤ cut s := by
    unfold cut
    have : (1 - s) ^ 3 ≤ 1 := pow_le_one₀ w (by linarith [hs.1])
    linarith
  have c1 : cut s ≤ 1 := by
    unfold cut
    have := pow_nonneg w 3
    linarith
  unfold stepCarry
  exact ⟨mul_nonneg u0 c0, by nlinarith⟩

/-- **The primitive of the carry.** `F (s) = ∫_0^s U χ` has `∫_0^1 F² ≤ (∫ U) (∫ (1 - s) U)`:
`0 ≤ F ≤ F (1)` and `∫_0^1 F = ∫_0^1 (1 - s) U χ`. -/
theorem carry_primitive_sq_le (hS : 0 ≤ S) (ht : 0 < t) :
    ∫ s in (0 : ℝ)..1, (∫ σ in (0 : ℝ)..s, stepCarry p S t σ) ^ 2 ≤
      (∫ s in (0 : ℝ)..1, stepSpeed p S t s) * ∫ s in (0 : ℝ)..1, (1 - s) * stepSpeed p S t s := by
  have cc := continuous_stepCarry p S t
  set F : ℝ → ℝ := fun s => ∫ σ in (0 : ℝ)..s, stepCarry p S t σ with hF
  have hdF : ∀ s, HasDerivAt F (stepCarry p S t s) s := fun s =>
    (cc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have Fc : Continuous F := continuous_iff_continuousAt.2 fun s => (hdF s).continuousAt
  have F0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ F s := fun s hs =>
    intervalIntegral.integral_nonneg hs.1 fun σ hσ =>
      (stepCarry_bounds hS ht ⟨hσ.1, hσ.2.trans hs.2⟩).1
  have F1 : ∀ s ∈ Icc (0 : ℝ) 1, F s ≤ F 1 := fun s hs => by
    have := intervalIntegral.integral_interval_sub_left (a := 0) (b := 1) (c := s)
      (cc.intervalIntegrable (μ := volume) _ _) (cc.intervalIntegrable _ _)
    have rest : 0 ≤ ∫ σ in s..1, stepCarry p S t σ :=
      intervalIntegral.integral_nonneg hs.2 fun σ hσ =>
        (stepCarry_bounds hS ht ⟨hs.1.trans hσ.1, hσ.2⟩).1
    simp only [hF]
    linarith
  -- `∫ F² ≤ F (1) ∫ F`
  have square : ∫ s in (0 : ℝ)..1, F s ^ 2 ≤ F 1 * ∫ s in (0 : ℝ)..1, F s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one ((Fc.pow 2).intervalIntegrable (μ := volume) _ _)
      ((continuous_const.mul Fc).intervalIntegrable _ _) fun s hs => by
        have := F0 s hs
        have := F1 s hs
        nlinarith
  -- `∫ F = ∫ (1 - s) U χ`
  have parts : ∫ s in (0 : ℝ)..1, F s = ∫ s in (0 : ℝ)..1, (1 - s) * stepCarry p S t s := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => (s - 1) * F s)
        (F s + (s - 1) * stepCarry p S t s) s := by
      intro s _
      have := ((hasDerivAt_id' s).sub_const 1).mul (hdF s)
      refine this.congr_deriv ?_
      ring
    have c2 : Continuous fun s => (s - 1) * stepCarry p S t s :=
      (continuous_id.sub continuous_const).mul cc
    have c3 : Continuous fun s => F s + (s - 1) * stepCarry p S t s := Fc.add c2
    have total := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (c3.intervalIntegrable _ _)
    rw [intervalIntegral.integral_add (Fc.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
      at total
    have zero : F 0 = 0 := intervalIntegral.integral_same
    simp only [sub_self, zero_mul, zero_sub, neg_one_mul, zero] at total
    have flip : ∫ s in (0 : ℝ)..1, (s - 1) * stepCarry p S t s =
        -∫ s in (0 : ℝ)..1, (1 - s) * stepCarry p S t s := by
      rw [← intervalIntegral.integral_neg]
      congr 1
      funext s
      ring
    rw [flip] at total
    simp only [neg_zero] at total
    linarith
  have top : F 1 ≤ ∫ s in (0 : ℝ)..1, stepSpeed p S t s :=
    intervalIntegral.integral_mono_on zero_le_one (cc.intervalIntegrable _ _)
      ((continuous_stepSpeed p S t).intervalIntegrable _ _) fun s hs =>
        (stepCarry_bounds hS ht hs).2
  have moment : ∫ s in (0 : ℝ)..1, (1 - s) * stepCarry p S t s ≤
      ∫ s in (0 : ℝ)..1, (1 - s) * stepSpeed p S t s :=
    intervalIntegral.integral_mono_on zero_le_one
      (((continuous_const.sub continuous_id).mul cc).intervalIntegrable _ _)
      (((continuous_const.sub continuous_id).mul (continuous_stepSpeed p S t)).intervalIntegrable _ _)
      fun s hs => mul_le_mul_of_nonneg_left (stepCarry_bounds hS ht hs).2 (by linarith [hs.2])
  have Fint0 : 0 ≤ ∫ s in (0 : ℝ)..1, F s :=
    intervalIntegral.integral_nonneg zero_le_one F0
  have U0 : 0 ≤ ∫ s in (0 : ℝ)..1, stepSpeed p S t s :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs => (stepSpeed_bounds hS ht hs).1
  rw [parts] at square Fint0
  calc ∫ s in (0 : ℝ)..1, F s ^ 2 ≤ F 1 * ∫ s in (0 : ℝ)..1, (1 - s) * stepCarry p S t s := square
    _ ≤ (∫ s in (0 : ℝ)..1, stepSpeed p S t s) *
          ∫ s in (0 : ℝ)..1, (1 - s) * stepCarry p S t s :=
        mul_le_mul_of_nonneg_right top Fint0
    _ ≤ _ := mul_le_mul_of_nonneg_left moment U0

/-- `(2 m - 1)!!` at `m = 2`. -/
theorem oddFactorial_two : oddFactorial 2 = 3 := by
  simp [oddFactorial, Finset.prod_range_succ]
  norm_num

/-- `(2 m - 1)!!` at `m = 3`. -/
theorem oddFactorial_three : oddFactorial 3 = 15 := by
  simp [oddFactorial, Finset.prod_range_succ]
  norm_num

/-- `g0*² = √π / √2`. -/
theorem g0Star_sq : g0Star ^ 2 = Real.sqrt π / Real.sqrt 2 := by
  rw [g0Star, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sqrt_div pi_pos.le]

/-- `A = h / (2 δ)` for `t > 0`. -/
theorem stepHalf_eq (ht : 0 < t) : stepHalf p t = p.1.depth / (2 * stepScale p t) := by
  have := (stepScale_pos p ht).ne'
  unfold stepHalf stepRatio
  field_simp

/-- **The native `J_x` bound.** `h ∫ J_x² ≤ (S aJ* δ^(7/2) / h³)²` for `A ≥ 8`. -/
theorem jetX_le (hS : 0 ≤ S) (ht : 0 < t) (A8 : 8 ≤ stepHalf p t) :
    p.1.depth * ∫ s in (0 : ℝ)..1, stepJet p S t s ^ 2 ≤
      (S * jetStar * Real.sqrt (stepScale p t) ^ 7 / p.1.depth ^ 3) ^ 2 := by
  have hA := stepHalf_pos p ht
  have δ := stepScale_pos p ht
  have h0 := p.2.depth
  set A := stepHalf p t with hAdef
  set E := exp (-A ^ 2) with hE
  set G := Real.sqrt π / (2 * Real.sqrt 2) with hG
  have cs := continuous_stepShear p S t
  have cu := continuous_stepSpeed p S t
  -- pointwise and split
  have c1 : Continuous fun s => ((1 - s) ^ 3 * stepShear p S t s) ^ 2 := by fun_prop
  have c2 : Continuous fun s => (3 * (1 - s) ^ 2 / p.1.depth * stepSpeed p S t s) ^ 2 := by
    fun_prop
  have c12 : Continuous fun s => ((1 - s) ^ 3 * stepShear p S t s) ^ 2 +
      (3 * (1 - s) ^ 2 / p.1.depth * stepSpeed p S t s) ^ 2 := c1.add c2
  have point := intervalIntegral.integral_mono_on zero_le_one
    (((continuous_stepJet p S t).pow 2).intervalIntegrable (μ := volume) _ _)
    (c12.intervalIntegrable _ _) fun s hs => stepJet_sq_le hS ht hs
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    at point
  have second : ∫ s in (0 : ℝ)..1, (3 * (1 - s) ^ 2 / p.1.depth * stepSpeed p S t s) ^ 2 =
      9 / p.1.depth ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 4 * stepSpeed p S t s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    field_simp
    ring
  rw [second] at point
  -- the shear envelope
  have shear := shear_envelope (p := p) hS ht
  have env6 := integral_pow_gauss_le (β := 2) two_pos hA.le 3
  rw [oddFactorial_three] at env6
  have e6 : ∫ a in (0 : ℝ)..A, (a ^ (2 * 3) * exp (-2 * a ^ 2) + 3 * a ^ 6 * E) ≤
      15 / 64 * G + 3 / 7 * (A ^ 7 * E) := by
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun a : ℝ => a ^ (2 * 3) * exp (-2 * a ^ 2))
        |>.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun a : ℝ => 3 * a ^ 6 * E).intervalIntegrable _ _)]
    have : ∫ a in (0 : ℝ)..A, 3 * a ^ 6 * E = 3 / 7 * (A ^ 7 * E) := by
      have : ∫ a in (0 : ℝ)..A, 3 * a ^ 6 * E = 3 * E * ∫ a in (0 : ℝ)..A, a ^ 6 := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext a
        ring
      rw [this, integral_pow]
      ring
    rw [this]
    have : (15 : ℝ) / (2 * 2) ^ 3 * (Real.sqrt π / (2 * Real.sqrt 2)) = 15 / 64 * G := by
      rw [hG]
      norm_num
    linarith
  -- the speed envelope
  have speed := speed_envelope (p := p) hS ht
  have env4 := integral_pow_gauss_le (β := 2) two_pos hA.le 2
  rw [oddFactorial_two] at env4
  have e4 : ∫ a in (0 : ℝ)..A, a ^ (2 * 2) * exp (-2 * a ^ 2) ≤ 3 / 16 * G := by
    have : (3 : ℝ) / (2 * 2) ^ 2 * (Real.sqrt π / (2 * Real.sqrt 2)) = 3 / 16 * G := by
      rw [hG]
      norm_num
    linarith
  -- assemble
  have k1 : 0 ≤ S ^ 2 / A ^ 7 := by positivity
  have k2 : 0 ≤ 4 * S ^ 2 * stepScale p t ^ 2 * rootPi ^ 2 / A ^ 5 := by positivity
  have total : p.1.depth * ∫ s in (0 : ℝ)..1, stepJet p S t s ^ 2 ≤
      p.1.depth * (S ^ 2 / A ^ 7) * (15 / 64 * G + 3 / 7 * (A ^ 7 * E)) +
        p.1.depth * (9 / p.1.depth ^ 2) * (4 * S ^ 2 * stepScale p t ^ 2 * rootPi ^ 2 / A ^ 5) *
          (3 / 16 * G) := by
    have a1 := mul_le_mul_of_nonneg_left e6 k1
    have a2 := mul_le_mul_of_nonneg_left e4 k2
    have a3 := mul_le_mul_of_nonneg_left (shear.trans a1) h0.le
    have a4 := mul_le_mul_of_nonneg_left (speed.trans a2)
      (by positivity : (0 : ℝ) ≤ p.1.depth * (9 / p.1.depth ^ 2))
    nlinarith
  have q1 : p.1.depth * (S ^ 2 / A ^ 7) = 128 * (S ^ 2 * stepScale p t ^ 7 / p.1.depth ^ 6) := by
    rw [hAdef, stepHalf_eq ht]
    field_simp
    ring
  have q2 : p.1.depth * (9 / p.1.depth ^ 2) * (4 * S ^ 2 * stepScale p t ^ 2 * rootPi ^ 2 /
      A ^ 5) = 1152 * rootPi ^ 2 * (S ^ 2 * stepScale p t ^ 7 / p.1.depth ^ 6) := by
    rw [hAdef, stepHalf_eq ht]
    field_simp
    ring
  rw [q1, q2] at total
  -- the target
  have root7 : (Real.sqrt (stepScale p t) ^ 7) ^ 2 = stepScale p t ^ 7 := by
    rw [← pow_mul, show 7 * 2 = 2 * 7 by norm_num, pow_mul, Real.sq_sqrt δ.le]
  have target : (S * jetStar * Real.sqrt (stepScale p t) ^ 7 / p.1.depth ^ 3) ^ 2 =
      jetStar ^ 2 * (S ^ 2 * stepScale p t ^ 7 / p.1.depth ^ 6) := by
    rw [div_pow, mul_pow, mul_pow, root7]
    ring
  rw [target]
  -- the constants
  have g0 : g0Star ^ 2 = 2 * G := by
    rw [g0Star_sq, hG]
    have := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
    field_simp
  have jet2 : jetStar ^ 2 = 2 * G * (15 + 12 * (Real.sqrt 15 * Real.sqrt 3) * rootPi +
      108 * rootPi ^ 2) := by
    unfold jetStar psiStar
    rw [mul_pow, g0, ← rootPi]
    have s15 := Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
    have s3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    linear_combination (2 * G) * s15 + (2 * G * 36 * rootPi ^ 2) * s3
  rw [jet2]
  have K0 : 0 ≤ S ^ 2 * stepScale p t ^ 7 / p.1.depth ^ 6 := by positivity
  -- the excess is below the cross term
  have G0 : 1 / 2 ≤ G := by
    rw [hG, le_div_iff₀ (by positivity)]
    have : Real.sqrt 2 ≤ Real.sqrt π := Real.sqrt_le_sqrt (by linarith [pi_gt_three])
    linarith
  have c0 : 1 / 2 ≤ rootPi := by
    rw [rootPi, le_inv_comm₀ (by norm_num) (Real.sqrt_pos.2 pi_pos)]
    rw [show (1 / 2 : ℝ)⁻¹ = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num]
    exact Real.sqrt_le_sqrt pi_le_four
  have s45 : 6 ≤ Real.sqrt 15 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    rw [show (6 : ℝ) = Real.sqrt 36 by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have decay : A ^ 7 * E ≤ 64 ^ 4 * (2 ^ 92 : ℝ)⁻¹ := by
    have g8 := pow_mul_gauss_le A8 (n := 4) (by norm_num)
    have e := exp_neg_64_le
    have A1 : A ^ 7 ≤ A ^ (2 * 4) := pow_le_pow_right₀ (by linarith) (by norm_num)
    have E0 : 0 ≤ E := (exp_pos _).le
    calc A ^ 7 * E ≤ A ^ (2 * 4) * E := mul_le_mul_of_nonneg_right A1 E0
      _ ≤ 64 ^ 4 * exp (-64) := g8
      _ ≤ 64 ^ 4 * (2 ^ 92 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left e (by norm_num)
  have cross : 128 * (3 / 7 * (A ^ 7 * E)) ≤
      2 * G * (12 * (Real.sqrt 15 * Real.sqrt 3) * rootPi) := by
    have num : (128 : ℝ) * (3 / 7 * (64 ^ 4 * (2 ^ 92)⁻¹)) ≤ 36 := by norm_num
    have h1 : 0 ≤ Real.sqrt 15 * Real.sqrt 3 := by positivity
    have gr : 1 / 2 * (1 / 2) ≤ G * rootPi := mul_le_mul G0 c0 (by norm_num) (by linarith)
    have xg : 6 * (1 / 2 * (1 / 2)) ≤ (Real.sqrt 15 * Real.sqrt 3) * (G * rootPi) :=
      mul_le_mul s45 gr (by norm_num) h1
    have eq : 2 * G * (12 * (Real.sqrt 15 * Real.sqrt 3) * rootPi) =
        24 * ((Real.sqrt 15 * Real.sqrt 3) * (G * rootPi)) := by ring
    rw [eq]
    linarith
  have key := mul_le_mul_of_nonneg_right cross K0
  calc _ ≤ _ := total
    _ = 30 * G * (S ^ 2 * stepScale p t ^ 7 / p.1.depth ^ 6) +
          128 * (3 / 7 * (A ^ 7 * E)) * (S ^ 2 * stepScale p t ^ 7 / p.1.depth ^ 6) +
          216 * rootPi ^ 2 * G * (S ^ 2 * stepScale p t ^ 7 / p.1.depth ^ 6) := by ring
    _ ≤ 30 * G * (S ^ 2 * stepScale p t ^ 7 / p.1.depth ^ 6) +
          2 * G * (12 * (Real.sqrt 15 * Real.sqrt 3) * rootPi) *
            (S ^ 2 * stepScale p t ^ 7 / p.1.depth ^ 6) +
          216 * rootPi ^ 2 * G * (S ^ 2 * stepScale p t ^ 7 / p.1.depth ^ 6) := by linarith
    _ = _ := by ring

/-- **The native carry primitive bound.** `h³ ∫ F² ≤ (f0* S δ^(5/2))²`. -/
theorem carryK_le (hS : 0 ≤ S) (ht : 0 < t) :
    p.1.depth ^ 3 * ∫ s in (0 : ℝ)..1, (∫ σ in (0 : ℝ)..s, stepCarry p S t σ) ^ 2 ≤
      (f0Star * S * Real.sqrt (stepScale p t) ^ 5) ^ 2 := by
  have hA := stepHalf_pos p ht
  have δ := stepScale_pos p ht
  have h0 := p.2.depth
  have prim := carry_primitive_sq_le (p := p) hS ht
  have m0 := speed_integral_le (p := p) hS ht
  have m1 := speed_moment_le (p := p) hS ht
  have U0 : 0 ≤ ∫ s in (0 : ℝ)..1, stepSpeed p S t s :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs => (stepSpeed_bounds hS ht hs).1
  have product := mul_le_mul m0 m1 (intervalIntegral.integral_nonneg zero_le_one fun s hs =>
    mul_nonneg (by linarith [hs.2]) (stepSpeed_bounds hS ht hs).1) (by positivity)
  have value : S * stepScale p t / (2 * stepHalf p t) *
      (2 * S * stepScale p t * (rootPi / 6) / stepHalf p t ^ 2) * p.1.depth ^ 3 =
      4 * rootPi / 3 * (S ^ 2 * stepScale p t ^ 5) := by
    rw [stepHalf_eq ht]
    field_simp
    ring
  have f0 : f0Star ^ 2 = 4 * rootPi / 3 := by
    rw [f0Star, Real.sq_sqrt (by have := psiStar_nonneg; positivity)]
    unfold psiStar rootPi
    ring
  have root5 : (Real.sqrt (stepScale p t) ^ 5) ^ 2 = stepScale p t ^ 5 := by
    rw [← pow_mul, show 5 * 2 = 2 * 5 by norm_num, pow_mul, Real.sq_sqrt δ.le]
  rw [mul_pow, mul_pow, f0, root5]
  have := mul_le_mul_of_nonneg_left (prim.trans product) (by positivity : (0 : ℝ) ≤ p.1.depth ^ 3)
  nlinarith

end Jet

/-! ### The jet majorant at the model point -/

section Model

variable {p : Point} {k0 : ℝ} {k : Frequency} {S t : ℝ}

open DriftEnvelope in
/-- The model jet kernel of the step is the physical `J_x - Q h K (U χ)`. -/
theorem jetKernel_model (hk0 : 0 < k0) :
    jetKernel (PhysicalModeAdapter.scaledPoint p k0 hk0) k
      (jet (modelCoefficients k0 (profileCoefficients p k0 k S t))) =
      (jet (profileCoefficients p k0 k S t)).1 -
        ((k0 * waveNumber k) ^ 2 * p.1.depth) • K (jet (profileCoefficients p k0 k S t)).2 :=
  jetKernel_scaled p k0 hk0 k (jet (profileCoefficients p k0 k S t))

/-- **The physical jet kernel of the step.** `√h ‖J_x - Q h K (U χ)‖ ≤
S (aJ* δ^(7/2) / h³ + Q f0* δ^(5/2))` for `A ≥ 8`. -/
theorem jet_physical (hS : 0 ≤ S) (ht : 0 < t) (A8 : 8 ≤ stepHalf p t) :
    Real.sqrt p.1.depth * ‖(jet (profileCoefficients p k0 k S t)).1 -
        ((k0 * waveNumber k) ^ 2 * p.1.depth) • K (jet (profileCoefficients p k0 k S t)).2‖ ≤
      S * (jetStar * Real.sqrt (stepScale p t) ^ 7 * (p.1.depth ^ 3)⁻¹ +
        (k0 * waveNumber k) ^ 2 * f0Star * Real.sqrt (stepScale p t) ^ 5) := by
  set c := profileCoefficients p k0 k S t
  have h0 := p.2.depth
  have rh := Real.sqrt_pos.2 h0
  have δ := stepScale_pos p ht
  set Q := (k0 * waveNumber k) ^ 2 with hQ
  have Q0 : 0 ≤ Q := sq_nonneg _
  -- the two norms
  have nJ : ‖(jet c).1‖ ^ 2 = ∫ s in (0 : ℝ)..1, stepJet p S t s ^ 2 :=
    norm_sq_of_ae (jet_profile p k0 k S t).1
  have nF : ‖K (jet c).2‖ ^ 2 = ∫ s in (0 : ℝ)..1, (∫ σ in (0 : ℝ)..s, stepCarry p S t σ) ^ 2 :=
    norm_sq_of_ae (K_toL2 (continuous_stepCarry p S t))
  have bJ := jetX_le (p := p) hS ht A8
  have bF := carryK_le (p := p) hS ht
  have t1 : Real.sqrt p.1.depth * ‖(jet c).1‖ ≤
      S * jetStar * Real.sqrt (stepScale p t) ^ 7 / p.1.depth ^ 3 := by
    have js : 0 ≤ jetStar := mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num)
        (mul_nonneg (Real.sqrt_nonneg _) psiStar_nonneg)))
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow,
      Real.sq_sqrt h0.le, nJ]
    exact bJ
  have t2 : Real.sqrt p.1.depth * (Q * p.1.depth * ‖K (jet c).2‖) ≤
      Q * (f0Star * S * Real.sqrt (stepScale p t) ^ 5) := by
    have f0 : 0 ≤ f0Star := Real.sqrt_nonneg _
    have inner : p.1.depth * Real.sqrt p.1.depth * ‖K (jet c).2‖ ≤
        f0Star * S * Real.sqrt (stepScale p t) ^ 5 := by
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, mul_pow,
        Real.sq_sqrt h0.le, nF]
      calc p.1.depth ^ 2 * p.1.depth * _ = p.1.depth ^ 3 * _ := by ring
        _ ≤ _ := bF
    calc Real.sqrt p.1.depth * (Q * p.1.depth * ‖K (jet c).2‖) =
          Q * (p.1.depth * Real.sqrt p.1.depth * ‖K (jet c).2‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left inner Q0
  have tri : ‖(jet c).1 - (Q * p.1.depth) • K (jet c).2‖ ≤
      ‖(jet c).1‖ + Q * p.1.depth * ‖K (jet c).2‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc Real.sqrt p.1.depth * ‖(jet c).1 - (Q * p.1.depth) • K (jet c).2‖ ≤
        Real.sqrt p.1.depth * (‖(jet c).1‖ + Q * p.1.depth * ‖K (jet c).2‖) :=
        mul_le_mul_of_nonneg_left tri rh.le
    _ ≤ S * jetStar * Real.sqrt (stepScale p t) ^ 7 / p.1.depth ^ 3 +
          Q * (f0Star * S * Real.sqrt (stepScale p t) ^ 5) := by
        rw [mul_add]
        exact add_le_add t1 t2
    _ = _ := by ring

end Model


/-! ### The carry and cross identities -/

section Carry

variable {p : Point} {S t : ℝ}

/-- `U (0) = 0`: no slip at the bed. -/
theorem stepSpeed_zero : stepSpeed p S t 0 = 0 := by
  simp [stepSpeed]

/-- The upper speed mass `P (s) = ∫_s^1 U` has derivative `-U`. -/
theorem hasDerivAt_upper (s : ℝ) :
    HasDerivAt (fun s => ∫ σ in s..1, stepSpeed p S t σ) (-stepSpeed p S t s) s := by
  have cu := continuous_stepSpeed p S t
  have := ((cu.integral_hasStrictDerivAt 0 s).hasDerivAt).const_sub (∫ σ in (0 : ℝ)..1, stepSpeed p S t σ)
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp only
  rw [eq_sub_iff_add_eq, add_comm, intervalIntegral.integral_add_adjacent_intervals
    (cu.intervalIntegrable _ _) (cu.intervalIntegrable _ _)]

/-- **The weight integral.** `∫_0^1 (U + h (1 - s) g) = 2 ∫_0^1 U` (no slip). -/
theorem weight_integral :
    ∫ s in (0 : ℝ)..1, (stepSpeed p S t s + p.1.depth * (1 - s) * stepShear p S t s) =
      2 * ∫ s in (0 : ℝ)..1, stepSpeed p S t s := by
  have cu := continuous_stepSpeed p S t
  have cs := continuous_stepShear p S t
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => (1 - s) * stepSpeed p S t s)
      (stepSpeed p S t s + p.1.depth * (1 - s) * stepShear p S t s - 2 * stepSpeed p S t s) s := by
    intro s _
    have := ((hasDerivAt_id' s).const_sub 1).mul (hasDerivAt_stepSpeed p S t s)
    refine this.congr_deriv ?_
    ring
  have cw : Continuous fun s => stepSpeed p S t s + p.1.depth * (1 - s) * stepShear p S t s := by
    fun_prop
  have c2 : Continuous fun s => 2 * stepSpeed p S t s := continuous_const.mul cu
  have c3 : Continuous fun s => stepSpeed p S t s + p.1.depth * (1 - s) * stepShear p S t s -
      2 * stepSpeed p S t s := cw.sub c2
  have total := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (c3.intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (cw.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, stepSpeed_zero] at total
  simp only [sub_self, zero_mul, sub_zero, mul_zero] at total
  linarith

/-- **The weight against the upper speed mass.** `∫_0^1 (U + h (1 - s) g) ∫_s^1 U =
(∫_0^1 U)² + ∫_0^1 (1 - s) U²` (no slip). -/
theorem weight_upper :
    ∫ s in (0 : ℝ)..1, (stepSpeed p S t s + p.1.depth * (1 - s) * stepShear p S t s) *
        ∫ σ in s..1, stepSpeed p S t σ =
      (∫ s in (0 : ℝ)..1, stepSpeed p S t s) ^ 2 +
        ∫ s in (0 : ℝ)..1, (1 - s) * stepSpeed p S t s ^ 2 := by
  have cu := continuous_stepSpeed p S t
  have cs := continuous_stepShear p S t
  set P : ℝ → ℝ := fun s => ∫ σ in s..1, stepSpeed p S t σ with hP
  have cP : Continuous P := continuous_iff_continuousAt.2 fun s =>
    (hasDerivAt_upper (p := p) (S := S) (t := t) s).continuousAt
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => (1 - s) * stepSpeed p S t s * P s - P s ^ 2)
      ((stepSpeed p S t s + p.1.depth * (1 - s) * stepShear p S t s) * P s -
        (1 - s) * stepSpeed p S t s ^ 2) s := by
    intro s _
    have up := hasDerivAt_upper (p := p) (S := S) (t := t) s
    have := ((((hasDerivAt_id' s).const_sub 1).mul
      (hasDerivAt_stepSpeed p S t s)).mul up).sub (up.pow 2)
    refine this.congr_deriv ?_
    simp only [hP, Pi.mul_apply]
    push_cast
    ring
  have c1 : Continuous fun s => (stepSpeed p S t s + p.1.depth * (1 - s) * stepShear p S t s) *
      P s := by fun_prop
  have c2 : Continuous fun s => (1 - s) * stepSpeed p S t s ^ 2 := by fun_prop
  have total := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((c1.sub c2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    stepSpeed_zero] at total
  have P1 : P 1 = 0 := intervalIntegral.integral_same
  rw [P1] at total
  simp only [sub_self, zero_mul, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_sub] at total
  have : P 0 = ∫ s in (0 : ℝ)..1, stepSpeed p S t s := rfl
  rw [this] at total
  linarith

end Carry



/-! ### The carry and cross words -/

section CarryWords

variable {b : SharpBasis} {w : SharpCell} {p : Point} {t : ℝ} {k : Frequency} {r : LayerRoots}
  {pw : LayerWords}

/-- The interval integral of a class over `[a, b] ⊂ [0, 1]` is that of a representative. -/
theorem integral_of_coe {F : L2} {f : ℝ → ℝ} (h : (F : ℝ → ℝ) =ᵐ[unitMeasure] f) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ σ in a..b, F σ = ∫ σ in a..b, f σ := by
  apply intervalIntegral.integral_congr_ae
  have pointwise := (ae_restrict_iff' measurableSet_Icc).mp h
  filter_upwards [pointwise] with σ same hσ
  rw [uIoc_of_le hab] at hσ
  exact same ⟨ha.trans hσ.1.le, hσ.2.trans hb⟩

/-- The lower carry `V₀ = Kstar U + (∫ U χ) 1` of the step, pointwise `∫_s^1 U + ∫_0^1 U χ`. -/
theorem lowerCarry_profile (k0 S : ℝ) :
    ((Kstar (mulL (speed (profileCoefficients p k0 k S t)) one) +
        trace (jet (profileCoefficients p k0 k S t)).2 • one : L2) : ℝ → ℝ) =ᵐ[unitMeasure]
      fun s => (∫ σ in s..1, stepSpeed p S t σ) + ∫ σ in (0 : ℝ)..1, stepCarry p S t σ := by
  set c := profileCoefficients p k0 k S t
  have mU : (mulL (speed c) one : ℝ → ℝ) =ᵐ[unitMeasure] stepSpeed p S t := by
    filter_upwards [mulL_coe (speed c) one, one_coe, speed_profile p k0 k S t] with s m o sp
    rw [m, o, sp, mul_one]
  have tr : trace (jet c).2 = ∫ σ in (0 : ℝ)..1, stepCarry p S t σ := by
    rw [trace_primitive, primitive_eq_interval _ (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)]
    exact integral_of_coe (jet_profile p k0 k S t).2 le_rfl zero_le_one le_rfl
  filter_upwards [Lp.coeFn_add (Kstar (mulL (speed c) one)) (trace (jet c).2 • one),
    Kstar_coe (mulL (speed c) one), Lp.coeFn_smul (trace (jet c).2) one, one_coe,
    ae_restrict_mem measurableSet_Icc] with s add ks sm o inside
  rw [add, Pi.add_apply, ks, sm, Pi.smul_apply, o, smul_eq_mul, mul_one, tr,
    tail_eq_integral _ inside, integral_of_coe mU inside.1 inside.2 le_rfl]

/-- **The carry split.** `physicalCarry = V₀ + (Q h)⁻¹ (J_x - Q h K (U χ))` for `k0 > 0`. -/
theorem physicalCarry_split {k0 : ℝ} (hk0 : 0 < k0) (c : DriftCoefficients) :
    physicalCarry p k0 k c = (Kstar (mulL (speed c) one) + trace (jet c).2 • one) +
      ((k0 * waveNumber k) ^ 2 * p.1.depth)⁻¹ •
        ((jet c).1 - ((k0 * waveNumber k) ^ 2 * p.1.depth) • K (jet c).2) := by
  have hQ : (k0 * waveNumber k) ^ 2 * p.1.depth ≠ 0 := by
    have := waveNumber_pos k
    have := p.2.depth
    positivity
  unfold physicalCarry
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hQ, one_smul]
  have := K_split (jet c).2
  rw [show Kstar (jet c).2 = trace (jet c).2 • one - K (jet c).2 by rw [this]; abel]
  abel

/-- `0 ≤ ∫_s^1 U + ∫_0^1 U χ ≤ 2 ∫_0^1 U` on `[0, 1]`. -/
theorem lowerCarry_bounds {S : ℝ} (hS : 0 ≤ S) (ht : 0 < t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ (∫ σ in s..1, stepSpeed p S t σ) + ∫ σ in (0 : ℝ)..1, stepCarry p S t σ ∧
      (∫ σ in s..1, stepSpeed p S t σ) + ∫ σ in (0 : ℝ)..1, stepCarry p S t σ ≤
        2 * ∫ σ in (0 : ℝ)..1, stepSpeed p S t σ := by
  have cu := continuous_stepSpeed p S t
  have cc := continuous_stepCarry p S t
  have upper0 : 0 ≤ ∫ σ in s..1, stepSpeed p S t σ :=
    intervalIntegral.integral_nonneg hs.2 fun σ hσ =>
      (stepSpeed_bounds hS ht ⟨hs.1.trans hσ.1, hσ.2⟩).1
  have upper1 : ∫ σ in s..1, stepSpeed p S t σ ≤ ∫ σ in (0 : ℝ)..1, stepSpeed p S t σ :=
    intervalIntegral.integral_mono_interval hs.1 hs.2 le_rfl
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun σ hσ =>
        (stepSpeed_bounds hS ht ⟨hσ.1.le, hσ.2⟩).1)) (cu.intervalIntegrable _ _)
  have carry0 : 0 ≤ ∫ σ in (0 : ℝ)..1, stepCarry p S t σ :=
    intervalIntegral.integral_nonneg zero_le_one fun σ hσ => (stepCarry_bounds hS ht hσ).1
  have carry1 : ∫ σ in (0 : ℝ)..1, stepCarry p S t σ ≤ ∫ σ in (0 : ℝ)..1, stepSpeed p S t σ :=
    intervalIntegral.integral_mono_on zero_le_one (cc.intervalIntegrable _ _)
      (cu.intervalIntegrable _ _) fun σ hσ => (stepCarry_bounds hS ht hσ).2
  constructor <;> linarith

/-- `‖V₀‖ ≤ 2 ∫_0^1 U` for the lower carry of the step. -/
theorem lowerCarry_norm_le {k0 S : ℝ} (hS : 0 ≤ S) (ht : 0 < t) :
    ‖(Kstar (mulL (speed (profileCoefficients p k0 k S t)) one) +
        trace (jet (profileCoefficients p k0 k S t)).2 • one : L2)‖ ≤
      2 * ∫ σ in (0 : ℝ)..1, stepSpeed p S t σ := by
  have M0 : 0 ≤ ∫ σ in (0 : ℝ)..1, stepSpeed p S t σ :=
    intervalIntegral.integral_nonneg zero_le_one fun σ hσ => (stepSpeed_bounds hS ht hσ).1
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero,
    norm_sq_of_ae (lowerCarry_profile k0 S)]
  have cu := continuous_stepSpeed p S t
  have cP : Continuous fun s => (∫ σ in s..1, stepSpeed p S t σ) +
      ∫ σ in (0 : ℝ)..1, stepCarry p S t σ :=
    (continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_upper (p := p) (S := S) (t := t) s).continuousAt).add continuous_const
  calc _ ≤ ∫ s in (0 : ℝ)..1, (2 * ∫ σ in (0 : ℝ)..1, stepSpeed p S t σ) ^ 2 :=
        intervalIntegral.integral_mono_on zero_le_one ((cP.pow 2).intervalIntegrable _ _)
          intervalIntegrable_const fun s hs => by
            obtain ⟨l0, l1⟩ := lowerCarry_bounds hS ht hs (p := p)
            exact pow_le_pow_left₀ l0 l1 2
    _ = _ := by simp

/-- `2 ∫_0^1 U ≤ 2 S d2 / h`. -/
theorem mass_le_cell (basis : SharpBasisRows b) (time : StepTime b w p t) :
    2 * ∫ σ in (0 : ℝ)..1, stepSpeed p b.shear t σ ≤ 2 * b.shear * (b.kinematic * w.stop) / b.depth := by
  have hS := basis.shearWord.le
  have m := speed_integral_le (p := p) hS time.positive
  have δ := time.scale_pos
  have h0 : 0 < b.depth := basis.parameters 0
  have e : b.shear * stepScale p t / (2 * stepHalf p t) = b.shear * stepScale p t ^ 2 / b.depth := by
    rw [time.half_eq]
    field_simp
  rw [e] at m
  have : b.shear * stepScale p t ^ 2 / b.depth ≤ b.shear * (b.kinematic * w.stop) / b.depth := by
    gcongr
    exact time.scale_sq_le
  have e2 : 2 * b.shear * (b.kinematic * w.stop) / b.depth =
      2 * (b.shear * (b.kinematic * w.stop) / b.depth) := by ring
  rw [e2]
  linarith

/-- `Q = (k0 |n|)² = q²` of the basis at `k0 = base`. -/
theorem waveSq_eq (b : SharpBasis) (k : Frequency) :
    (b.base * waveNumber k) ^ 2 = b.waveSq k := by
  rw [mul_pow, waveNumber_sq]
  rfl

/-- The jet word over `Q h`: `(Q h)⁻¹ ‖jK‖ ≤ Jp ih / (q² h)`. -/
theorem spread_le (basis : SharpBasisRows b) (time : StepTime b w p t)
    (rows : LayerClosedRows b w k r pw) {J : ℝ} (hJ : J ≤ jetNative b w k) (J0 : 0 ≤ J) :
    ((b.base * waveNumber k) ^ 2 * p.1.depth)⁻¹ * J ≤
      jetMajorant b w k * r.inverse / (b.waveSq k * b.depth) := by
  have h0 : 0 < b.depth := basis.parameters 0
  have rh := Real.sqrt_pos.2 h0
  have q0 : 0 < b.waveSq k := by
    have := basis.parameters 5
    have := waveSquare_pos k
    unfold SharpBasis.waveSq SharpBasis.base at *
    positivity
  rw [waveSq_eq, time.depth, inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have inv : (Real.sqrt b.depth)⁻¹ ≤ r.inverse := by
    rw [inv_le_iff_one_le_mul₀ rh]
    have sq : (1 : ℝ) ^ 2 ≤ (Real.sqrt b.depth * r.inverse) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h0.le, one_pow]
      linarith [rows.inverseRow.2]
    have := (pow_le_pow_iff_left₀ zero_le_one (mul_nonneg rh.le rows.inverseRow.1)
      two_ne_zero).1 sq
    linarith
  have Jp0 : 0 ≤ jetMajorant b w k := by
    have : 0 ≤ jetNative b w k := J0.trans hJ
    unfold jetNative at this
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h => by
      have := h.2
      have := Real.sqrt_nonneg b.depth
      linarith [rh]
  calc J ≤ jetNative b w k := hJ
    _ = jetMajorant b w k * (Real.sqrt b.depth)⁻¹ := by rw [jetNative, div_eq_mul_inv]
    _ ≤ jetMajorant b w k * r.inverse := mul_le_mul_of_nonneg_left inv Jp0

/-- **carryBound.** `‖physicalCarry‖² ≤ (2 S d2 / h + Jp ih / (q² h))² ≤ γ_V`, from the jet word
`‖jK‖ ≤ Jp / √h`. -/
theorem carryBound_step (basis : SharpBasisRows b) (time : StepTime b w p t)
    (rows : LayerClosedRows b w k r pw)
    (jetWord : ‖(jet (profileCoefficients p b.base k b.shear t)).1 -
      ((b.base * waveNumber k) ^ 2 * p.1.depth) •
        K (jet (profileCoefficients p b.base k b.shear t)).2‖ ≤ jetNative b w k) :
    ‖physicalCarry p b.base k (profileCoefficients p b.base k b.shear t)‖ ^ 2 ≤ pw.carry := by
  have hS := basis.shearWord.le
  have ht := time.positive
  have k0 : 0 < b.base := basis.parameters 5
  set c := profileCoefficients p b.base k b.shear t
  rw [physicalCarry_split k0 c]
  have V0 := (lowerCarry_norm_le (p := p) (k := k) (k0 := b.base) hS ht).trans (mass_le_cell basis time)
  have spread := spread_le basis time rows jetWord (norm_nonneg _)
  have Q0 : 0 < (b.base * waveNumber k) ^ 2 * p.1.depth := by
    have := waveNumber_pos k
    have := p.2.depth
    positivity
  have tri : ‖(Kstar (mulL (speed c) one) + trace (jet c).2 • one) +
      ((b.base * waveNumber k) ^ 2 * p.1.depth)⁻¹ •
        ((jet c).1 - ((b.base * waveNumber k) ^ 2 * p.1.depth) • K (jet c).2)‖ ≤
      2 * b.shear * (b.kinematic * w.stop) / b.depth +
        jetMajorant b w k * r.inverse / (b.waveSq k * b.depth) := by
    refine (norm_add_le _ _).trans (add_le_add V0 ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 Q0)]
    exact spread
  exact (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans rows.carryRow

/-- **The weight against the lower carry.** `⟨W, V₀⟩ = (∫ U)² + ∫ (1 - s) U² + (∫ U χ) 2 ∫ U`. -/
theorem weight_lowerCarry (k0 S : ℝ) :
    inner ℝ (layerWeight p (profileCoefficients p k0 k S t))
      (Kstar (mulL (speed (profileCoefficients p k0 k S t)) one) +
        trace (jet (profileCoefficients p k0 k S t)).2 • one) =
      (∫ s in (0 : ℝ)..1, stepSpeed p S t s) ^ 2 +
        (∫ s in (0 : ℝ)..1, (1 - s) * stepSpeed p S t s ^ 2) +
        (∫ s in (0 : ℝ)..1, stepCarry p S t s) * (2 * ∫ s in (0 : ℝ)..1, stepSpeed p S t s) := by
  have cu := continuous_stepSpeed p S t
  have cs := continuous_stepShear p S t
  have cP : Continuous fun s => ∫ σ in s..1, stepSpeed p S t σ :=
    continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_upper (p := p) (S := S) (t := t) s).continuousAt
  set T := ∫ σ in (0 : ℝ)..1, stepCarry p S t σ
  have rep : inner ℝ (layerWeight p (profileCoefficients p k0 k S t))
      (Kstar (mulL (speed (profileCoefficients p k0 k S t)) one) +
        trace (jet (profileCoefficients p k0 k S t)).2 • one) =
      ∫ s in (0 : ℝ)..1, (stepSpeed p S t s + p.1.depth * (1 - s) * stepShear p S t s) *
        ((∫ σ in s..1, stepSpeed p S t σ) + T) := by
    rw [L2.inner_def, ← unitIntegral_eq_interval]
    refine integral_congr_ae ?_
    filter_upwards [layerWeight_profile p k0 k S t,
      lowerCarry_profile (p := p) (k := k) (t := t) k0 S] with s hw hv
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hw, hv]
    ring
  rw [rep]
  have cw : Continuous fun s => stepSpeed p S t s + p.1.depth * (1 - s) * stepShear p S t s := by
    fun_prop
  have c1 : Continuous fun s => (stepSpeed p S t s + p.1.depth * (1 - s) * stepShear p S t s) *
      ∫ σ in s..1, stepSpeed p S t σ := cw.mul cP
  have c2 : Continuous fun s => T * (stepSpeed p S t s + p.1.depth * (1 - s) *
      stepShear p S t s) := continuous_const.mul cw
  have split : ∫ s in (0 : ℝ)..1, (stepSpeed p S t s + p.1.depth * (1 - s) * stepShear p S t s) *
        ((∫ σ in s..1, stepSpeed p S t σ) + T) =
      (∫ s in (0 : ℝ)..1, (stepSpeed p S t s + p.1.depth * (1 - s) * stepShear p S t s) *
        ∫ σ in s..1, stepSpeed p S t σ) +
      T * ∫ s in (0 : ℝ)..1, (stepSpeed p S t s + p.1.depth * (1 - s) * stepShear p S t s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    congr 1
    funext s
    ring
  rw [split, weight_upper, weight_integral]

/-- **crossBound.** `|⟨W, physicalCarry⟩| ≤ (2 + 4 / π_lo) S² d2² / h² + rw Jp ih / (q² h) ≤ γ_X`,
from `⟨W, V₀⟩ = (∫ U)² + ∫ (1 - s) U² + 2 (∫ U χ) ∫ U` and the jet word. -/
theorem crossBound_step (basis : SharpBasisRows b) (sep : PiSeparated b) (time : StepTime b w p t)
    (rows : LayerClosedRows b w k r pw)
    (jetWord : ‖(jet (profileCoefficients p b.base k b.shear t)).1 -
      ((b.base * waveNumber k) ^ 2 * p.1.depth) •
        K (jet (profileCoefficients p b.base k b.shear t)).2‖ ≤ jetNative b w k) :
    |inner ℝ (layerWeight p (profileCoefficients p b.base k b.shear t))
      (physicalCarry p b.base k (profileCoefficients p b.base k b.shear t))| ≤ pw.cross := by
  have hS := basis.shearWord.le
  have ht := time.positive
  have k0 : 0 < b.base := basis.parameters 5
  set c := profileCoefficients p b.base k b.shear t
  rw [physicalCarry_split k0 c, inner_add_right, real_inner_smul_right, weight_lowerCarry]
  set M := ∫ s in (0 : ℝ)..1, stepSpeed p b.shear t s
  set T := ∫ s in (0 : ℝ)..1, stepCarry p b.shear t s
  set Y := ∫ s in (0 : ℝ)..1, (1 - s) * stepSpeed p b.shear t s ^ 2
  set jK := (jet c).1 - ((b.base * waveNumber k) ^ 2 * p.1.depth) • K (jet c).2
  have cu := continuous_stepSpeed p b.shear t
  have cc := continuous_stepCarry p b.shear t
  have M0 : 0 ≤ M :=
    intervalIntegral.integral_nonneg zero_le_one fun σ hσ => (stepSpeed_bounds hS ht hσ).1
  have T0 : 0 ≤ T :=
    intervalIntegral.integral_nonneg zero_le_one fun σ hσ => (stepCarry_bounds hS ht hσ).1
  have T1 : T ≤ M :=
    intervalIntegral.integral_mono_on zero_le_one (cc.intervalIntegrable _ _)
      (cu.intervalIntegrable _ _) fun σ hσ => (stepCarry_bounds hS ht hσ).2
  have Y0 : 0 ≤ Y :=
    intervalIntegral.integral_nonneg zero_le_one fun σ hσ =>
      mul_nonneg (by linarith [hσ.2]) (sq_nonneg _)
  have Y1 := speed_closed basis sep.pi time
  have Mle : M ≤ b.shear * (b.kinematic * w.stop) / b.depth := by
    have := mass_le_cell basis time
    have e : 2 * b.shear * (b.kinematic * w.stop) / b.depth =
        2 * (b.shear * (b.kinematic * w.stop) / b.depth) := by ring
    rw [e] at this
    linarith
  have Q0 : 0 < (b.base * waveNumber k) ^ 2 * p.1.depth := by
    have := waveNumber_pos k
    have := p.2.depth
    positivity
  have spread := spread_le basis time rows jetWord (norm_nonneg _)
  have Wnorm : ‖layerWeight p c‖ ≤ r.weight := by
    have := (weightBound_step (k0 := b.base) basis sep time rows).trans rows.weightRootRow.2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) rows.weightRootRow.1 two_ne_zero).1 this
  have second : |((b.base * waveNumber k) ^ 2 * p.1.depth)⁻¹ * inner ℝ (layerWeight p c) jK| ≤
      r.weight * (jetMajorant b w k * r.inverse / (b.waveSq k * b.depth)) := by
    rw [abs_mul, abs_of_pos (inv_pos.2 Q0)]
    calc ((b.base * waveNumber k) ^ 2 * p.1.depth)⁻¹ * |inner ℝ (layerWeight p c) jK| ≤
          ((b.base * waveNumber k) ^ 2 * p.1.depth)⁻¹ * (‖layerWeight p c‖ * ‖jK‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_pos.2 Q0).le
      _ = ‖layerWeight p c‖ * (((b.base * waveNumber k) ^ 2 * p.1.depth)⁻¹ * ‖jK‖) := by ring
      _ ≤ r.weight * (jetMajorant b w k * r.inverse / (b.waveSq k * b.depth)) :=
          mul_le_mul Wnorm spread (by positivity) rows.weightRootRow.1
  have first : |M ^ 2 + Y + T * (2 * M)| ≤
      (2 + 4 / b.piLower) * b.shear ^ 2 * (b.kinematic * w.stop) ^ 2 / b.depth ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have h0 : 0 < b.depth := basis.parameters 0
    have sq : M ^ 2 ≤ (b.shear * (b.kinematic * w.stop) / b.depth) ^ 2 :=
      pow_le_pow_left₀ M0 Mle 2
    have e1 : (b.shear * (b.kinematic * w.stop) / b.depth) ^ 2 =
        b.shear ^ 2 * (b.kinematic * w.stop) ^ 2 / b.depth ^ 2 := by ring
    have e2 : (2 + 4 / b.piLower) * b.shear ^ 2 * (b.kinematic * w.stop) ^ 2 / b.depth ^ 2 =
        3 * (b.shear ^ 2 * (b.kinematic * w.stop) ^ 2 / b.depth ^ 2) +
          (4 / b.piLower - 1) * b.shear ^ 2 * (b.kinematic * w.stop) ^ 2 / b.depth ^ 2 := by ring
    rw [e2]
    nlinarith
  calc _ ≤ |M ^ 2 + Y + T * (2 * M)| +
        |((b.base * waveNumber k) ^ 2 * p.1.depth)⁻¹ * inner ℝ (layerWeight p c) jK| :=
        abs_add_le _ _
    _ ≤ _ := add_le_add first second
    _ ≤ pw.cross := rows.crossRow

end CarryWords


/-! ### The step fields at the model point -/

section StepFields

variable {b : SharpBasis} {w : SharpCell} {p : Point} {t : ℝ} {k : Frequency}

/-- The layer root of the basis is `√δ`. -/
theorem layerRoot_eq (time : StepTime b w p t) :
    layerRoot b.kinematic t = Real.sqrt (stepScale p t) := by
  unfold layerRoot stepScale
  rw [time.kinematic]

/-- **jetBound of `StepAt`.** At the model point the jet kernel of the step's model coefficients
obeys `√h ‖jK‖ ≤ jetExact`. -/
theorem jetBound_model (basis : SharpBasisRows b) (hk0 : 0 < b.base) (time : StepTime b w p t) :
    Real.sqrt b.depth * ‖jetKernel (PhysicalModeAdapter.scaledPoint p b.base hk0) k
      (jet (modelCoefficients b.base (profileCoefficients p b.base k b.shear t)))‖ ≤
      jetExact b k t := by
  rw [jetKernel_model hk0, ← time.depth]
  refine (jet_physical basis.shearWord.le time.positive time.half_ge).trans (le_of_eq ?_)
  unfold jetExact
  rw [layerRoot_eq time, waveSq_eq, time.depth]

/-- **speedBound of `StepAt`.** `|k0 U_s| ≤ k0 2 S √(ν t / π)`. -/
theorem speedBound_model (basis : SharpBasisRows b) (time : StepTime b w p t) :
    |surface (modelCoefficients b.base (profileCoefficients p b.base k b.shear t))| ≤
      b.base * (2 * b.shear * Real.sqrt (b.kinematic * t / π)) := by
  have k0 : 0 < b.base := basis.parameters 5
  obtain ⟨u0, u1⟩ := surface_le p b.shear basis.shearWord.le time.positive
  change |b.base * surface (profileCoefficients p b.base k b.shear t)| ≤ _
  rw [surface_profile, abs_mul, abs_of_pos k0, abs_of_nonneg u0]
  apply mul_le_mul_of_nonneg_left _ k0.le
  have e : Real.sqrt (b.kinematic * t / π) = stepScale p t * rootPi := by
    unfold stepScale rootPi
    rw [Real.sqrt_div' _ pi_pos.le, time.kinematic, div_eq_mul_inv]
  rw [e]
  linarith

end StepFields


/-! ### Norms of continuous classes -/

section Norms

/-- `‖toL2 f‖ = √(∫_0^1 f²)`. -/
theorem norm_toL2 {f : ℝ → ℝ} (hf : Continuous f) : ‖toL2 hf‖ = Real.sqrt (∫ s in (0 : ℝ)..1, f s ^ 2) := by
  rw [← norm_sq_of_ae (toL2_coe hf), Real.sqrt_sq (norm_nonneg _)]

/-- A bound on `∫ f²` bounds the class. -/
theorem norm_toL2_le {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫ s in (0 : ℝ)..1, f s ^ 2 ≤ B ^ 2) : ‖toL2 hf‖ ≤ B := by
  rw [norm_toL2]
  calc Real.sqrt _ ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt h
    _ = B := Real.sqrt_sq hB

/-- Minkowski for continuous profiles. -/
theorem norm_toL2_add_le {F f g : ℝ → ℝ} (hF : Continuous F) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ s, F s = f s + g s) : ‖toL2 hF‖ ≤ ‖toL2 hf‖ + ‖toL2 hg‖ := by
  have e : toL2 hF = toL2 hf + toL2 hg := by
    apply Lp.ext
    filter_upwards [toL2_coe hF, toL2_coe hf, toL2_coe hg, Lp.coeFn_add (toL2 hf) (toL2 hg)]
      with s a b c d
    rw [a, d, Pi.add_apply, b, c, h]
  rw [e]
  exact norm_add_le _ _

/-- Scaling of continuous profiles. -/
theorem norm_toL2_smul {F f : ℝ → ℝ} (hF : Continuous F) (hf : Continuous f) (c : ℝ)
    (h : ∀ s, F s = c * f s) : ‖toL2 hF‖ = |c| * ‖toL2 hf‖ := by
  have e : toL2 hF = c • toL2 hf := by
    apply Lp.ext
    filter_upwards [toL2_coe hF, toL2_coe hf, Lp.coeFn_smul c (toL2 hf)] with s a b d
    rw [a, d, Pi.smul_apply, b, smul_eq_mul, h]
  rw [e, norm_smul, Real.norm_eq_abs]

/-- A pointwise smaller profile has the smaller class. -/
theorem norm_toL2_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, |f s| ≤ |g s|) : ‖toL2 hf‖ ≤ ‖toL2 hg‖ := by
  rw [norm_toL2, norm_toL2]
  apply Real.sqrt_le_sqrt
  apply intervalIntegral.integral_mono_on zero_le_one ((hf.pow 2).intervalIntegrable _ _)
    ((hg.pow 2).intervalIntegrable _ _)
  intro s hs
  rw [← sq_abs (f s), ← sq_abs (g s)]
  exact pow_le_pow_left₀ (abs_nonneg _) (h s hs) 2

/-- The `Kstar` of a continuous class is below its mass on `[0, 1]`. -/
theorem norm_Kstar_toL2_le {f : ℝ → ℝ} (hf : Continuous f) :
    ‖Kstar (toL2 hf)‖ ≤ ∫ s in (0 : ℝ)..1, |f s| := by
  refine (Kstar_norm_le_mass _).trans (le_of_eq ?_)
  rw [unitIntegral_eq_interval]
  apply intervalIntegral.integral_congr_ae
  have pointwise := (ae_restrict_iff' measurableSet_Icc).mp (toL2_coe hf)
  filter_upwards [pointwise] with σ same hσ
  rw [uIoc_of_le zero_le_one] at hσ
  rw [same ⟨hσ.1.le, hσ.2⟩]

end Norms

/-! ### The lift in native depth -/

section LiftNative

variable {p : Point} {S t : ℝ}

/-- `(exp (-a²) + E_A)² ≤ exp (-2 a²) + 3 E_A`. -/
theorem gauss_add_sq_le (a A : ℝ) :
    (exp (-a ^ 2) + exp (-A ^ 2)) ^ 2 ≤ exp (-2 * a ^ 2) + 3 * exp (-A ^ 2) := by
  have two : exp (-2 * a ^ 2) = exp (-a ^ 2) ^ 2 := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [two]
  have := exp_pos (-a ^ 2)
  have := exp_pos (-A ^ 2)
  have := gauss_le_one a
  have := gauss_le_one A
  nlinarith

/-- The slab shear envelope: `g ≤ S (exp (-a²) + E_A)`. -/
theorem stepShear_env (hS : 0 ≤ S) (ht : 0 < t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ stepShear p S t s ∧ stepShear p S t s ≤
      S * (exp (-(stepHalf p t * (1 - s)) ^ 2) + exp (-stepHalf p t ^ 2)) := by
  obtain ⟨g0, g1⟩ := stepShear_bounds hS ht hs (p := p)
  have hA := stepHalf_pos p ht
  have w : 0 ≤ 1 - s := by linarith [hs.2]
  have a0 : 0 ≤ stepHalf p t * (1 - s) := mul_nonneg hA.le w
  have aA : stepHalf p t * (1 - s) ≤ stepHalf p t := by nlinarith [hs.1]
  refine ⟨(mul_nonneg hS (erfc_nonneg _)).trans g0, g1.trans (mul_le_mul_of_nonneg_left ?_ hS)⟩
  have := erfc_le_exp a0
  have := image_le aA hA.le
  linarith

/-- **(N2)** `h ∫ (1 - s)² g² ≤ (S² δ³ / h²) (2 G + 8 A³ E_A)`, `G = √π / (2 √2)`. -/
theorem shearFirst_le (hS : 0 ≤ S) (ht : 0 < t) :
    p.1.depth * ∫ s in (0 : ℝ)..1, ((1 - s) * stepShear p S t s) ^ 2 ≤
      S ^ 2 * stepScale p t ^ 3 / p.1.depth ^ 2 *
        (2 * (Real.sqrt π / (2 * Real.sqrt 2)) + 8 * (stepHalf p t ^ 3 * exp (-stepHalf p t ^ 2))) := by
  have hA := stepHalf_pos p ht
  set A := stepHalf p t with hAdef
  set E := exp (-A ^ 2)
  have cs := continuous_stepShear p S t
  have bound := integral_le_layer (s0 := 1) (F := fun s => ((1 - s) * stepShear p S t s) ^ 2)
    (g := fun a => S ^ 2 / A ^ 2 * (a ^ (2 * 1) * exp (-2 * a ^ 2) + 3 * a ^ 2 * E)) hA
    zero_le_one le_rfl (by fun_prop) (by fun_prop) (fun s hs => by
      obtain ⟨g0, g1⟩ := stepShear_env hS ht hs (p := p)
      have w : 0 ≤ 1 - s := by linarith [hs.2]
      have sq := pow_le_pow_left₀ g0 g1 2
      have inner := gauss_add_sq_le (A * (1 - s)) A
      calc ((1 - s) * stepShear p S t s) ^ 2 = (1 - s) ^ 2 * stepShear p S t s ^ 2 := by ring
        _ ≤ (1 - s) ^ 2 * (S ^ 2 * (exp (-2 * (A * (1 - s)) ^ 2) + 3 * E)) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            calc stepShear p S t s ^ 2 ≤ (S * (exp (-(A * (1 - s)) ^ 2) + E)) ^ 2 := sq
              _ = S ^ 2 * (exp (-(A * (1 - s)) ^ 2) + E) ^ 2 := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left inner (sq_nonneg S)
        _ = _ := by
            rw [one_sub_eq hA s]
            field_simp
            ring)
  simp only [sub_self, mul_zero] at bound
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun a : ℝ => a ^ (2 * 1) * exp (-2 * a ^ 2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun a : ℝ => 3 * a ^ 2 * E).intervalIntegrable _ _)] at bound
  have env := integral_pow_gauss_le (β := 2) two_pos hA.le 1
  have cube : ∫ a in (0 : ℝ)..A, 3 * a ^ 2 * E = A ^ 3 * E := by
    have : ∫ a in (0 : ℝ)..A, 3 * a ^ 2 * E = 3 * E * ∫ a in (0 : ℝ)..A, a ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext a
      ring
    rw [this, integral_pow]
    ring
  rw [cube] at bound
  have of1 : oddFactorial 1 = 1 := by simp [oddFactorial]
  rw [of1] at env
  have δ := stepScale_pos p ht
  have h0 := p.2.depth
  have K0 : 0 ≤ (A⁻¹ * (S ^ 2 / A ^ 2)) := by positivity
  have step := mul_le_mul_of_nonneg_left (add_le_add env (le_refl (A ^ 3 * E))) K0
  have e : p.1.depth * (A⁻¹ * (S ^ 2 / A ^ 2) *
      (1 / (2 * 2) ^ 1 * (Real.sqrt π / (2 * Real.sqrt 2)) + A ^ 3 * E)) =
      S ^ 2 * stepScale p t ^ 3 / p.1.depth ^ 2 *
        (2 * (Real.sqrt π / (2 * Real.sqrt 2)) + 8 * (A ^ 3 * E)) := by
    rw [hAdef, stepHalf_eq ht]
    field_simp
    ring
  rw [← mul_assoc] at bound
  calc _ ≤ p.1.depth * (A⁻¹ * (S ^ 2 / A ^ 2) * ((∫ a in (0 : ℝ)..A,
        a ^ (2 * 1) * exp (-2 * a ^ 2)) + A ^ 3 * E)) := mul_le_mul_of_nonneg_left bound h0.le
    _ ≤ p.1.depth * (A⁻¹ * (S ^ 2 / A ^ 2) *
        (1 / (2 * 2) ^ 1 * (Real.sqrt π / (2 * Real.sqrt 2)) + A ^ 3 * E)) :=
        mul_le_mul_of_nonneg_left step h0.le
    _ = _ := e

/-- `S² / A⁵`-type conversions: `h / A⁵ = 32 δ⁵ / h⁴`. -/
theorem half_pow_eq (ht : 0 < t) (n : ℕ) :
    (stepHalf p t ^ n)⁻¹ = (2 * stepScale p t) ^ n / p.1.depth ^ n := by
  rw [stepHalf_eq ht, div_pow, inv_div]

/-- **(N1)** `h ∫ ((1 - s)² H)² ≤ 6 S² c² G δ³ / h⁴`. -/
theorem curve_le (hS : 0 ≤ S) (ht : 0 < t) :
    p.1.depth * ∫ s in (0 : ℝ)..1, ((1 - s) ^ 2 * stepCurve p S t s) ^ 2 ≤
      6 * S ^ 2 * rootPi ^ 2 * (Real.sqrt π / (2 * Real.sqrt 2)) * stepScale p t ^ 3 /
        p.1.depth ^ 4 := by
  have hA := stepHalf_pos p ht
  have δ := stepScale_pos p ht
  set A := stepHalf p t with hAdef
  have cc := continuous_stepCurve p S t
  have bound := integral_le_layer (s0 := 1) (F := fun s => ((1 - s) ^ 2 * stepCurve p S t s) ^ 2)
    (g := fun a => S ^ 2 * rootPi ^ 2 / (stepScale p t ^ 2 * A ^ 4) *
      (a ^ (2 * 2) * exp (-2 * a ^ 2))) hA zero_le_one le_rfl (by fun_prop) (by fun_prop)
    (fun s hs => by
      have hb := abs_stepCurve_le hS ht hs (p := p)
      have w : 0 ≤ 1 - s := by linarith [hs.2]
      have e : S / (stepScale p t * Real.sqrt π) = S * rootPi / stepScale p t := by
        unfold rootPi
        field_simp
      rw [e] at hb
      have sq : stepCurve p S t s ^ 2 ≤ (S * rootPi / stepScale p t *
          exp (-(A * (1 - s)) ^ 2)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      have two : exp (-2 * (A * (1 - s)) ^ 2) = exp (-(A * (1 - s)) ^ 2) ^ 2 := by
        rw [← exp_nat_mul]
        congr 1
        push_cast
        ring
      calc ((1 - s) ^ 2 * stepCurve p S t s) ^ 2 = (1 - s) ^ 4 * stepCurve p S t s ^ 2 := by ring
        _ ≤ (1 - s) ^ 4 * (S * rootPi / stepScale p t * exp (-(A * (1 - s)) ^ 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left sq (pow_nonneg w 4)
        _ = _ := by
            rw [two, one_sub_eq hA s]
            field_simp
            ring)
  simp only [sub_self, mul_zero] at bound
  rw [intervalIntegral.integral_const_mul] at bound
  have env := integral_pow_gauss_le (β := 2) two_pos hA.le 2
  rw [oddFactorial_two] at env
  have K0 : 0 ≤ A⁻¹ * (S ^ 2 * rootPi ^ 2 / (stepScale p t ^ 2 * A ^ 4)) := by positivity
  have h0 := p.2.depth
  calc _ ≤ p.1.depth * (A⁻¹ * (S ^ 2 * rootPi ^ 2 / (stepScale p t ^ 2 * A ^ 4) *
        ∫ a in (0 : ℝ)..A, a ^ (2 * 2) * exp (-2 * a ^ 2))) := mul_le_mul_of_nonneg_left bound h0.le
    _ ≤ p.1.depth * (A⁻¹ * (S ^ 2 * rootPi ^ 2 / (stepScale p t ^ 2 * A ^ 4) *
        (3 / (2 * 2) ^ 2 * (Real.sqrt π / (2 * Real.sqrt 2))))) := by gcongr
    _ = _ := by
        rw [hAdef, stepHalf_eq ht]
        field_simp
        ring

/-- **(N3)** `h ∫ U² ≤ a2* S² δ³`, `a2* = 8 (√2 - 1) c / 3`. -/
theorem speedSq_le (hS : 0 ≤ S) (ht : 0 < t) :
    p.1.depth * ∫ s in (0 : ℝ)..1, stepSpeed p S t s ^ 2 ≤
      8 * (Real.sqrt 2 - 1) * rootPi / 3 * S ^ 2 * stepScale p t ^ 3 := by
  have hA := stepHalf_pos p ht
  have δ := stepScale_pos p ht
  set A := stepHalf p t with hAdef
  have bound := integral_le_layer (s0 := 1) (F := fun s => stepSpeed p S t s ^ 2)
    (g := fun a => 4 * S ^ 2 * stepScale p t ^ 2 * ierfc a ^ 2) hA zero_le_one le_rfl
    ((continuous_stepSpeed p S t).pow 2) (by fun_prop) (fun s hs => by
      obtain ⟨u0, u1⟩ := stepSpeed_bounds hS ht hs (p := p)
      calc stepSpeed p S t s ^ 2 ≤ (2 * S * stepScale p t * ierfc (A * (1 - s))) ^ 2 :=
            pow_le_pow_left₀ u0 u1 2
        _ = _ := by ring)
  simp only [sub_self, mul_zero] at bound
  rw [intervalIntegral.integral_const_mul] at bound
  have moment := integral_ierfc_sq_le hA.le
  have h0 := p.2.depth
  have K0 : 0 ≤ A⁻¹ * (4 * S ^ 2 * stepScale p t ^ 2) := by positivity
  calc _ ≤ p.1.depth * (A⁻¹ * (4 * S ^ 2 * stepScale p t ^ 2 *
        ∫ a in (0 : ℝ)..A, ierfc a ^ 2)) := mul_le_mul_of_nonneg_left bound h0.le
    _ ≤ p.1.depth * (A⁻¹ * (4 * S ^ 2 * stepScale p t ^ 2 * ((Real.sqrt 2 - 1) * rootPi / 3))) := by
        gcongr
    _ = _ := by
        rw [hAdef, stepHalf_eq ht]
        field_simp
        ring

/-- **(N4)** `h ∫ g² ≤ 2 S² δ (G + 3 A E_A)`. -/
theorem shearSq_le (hS : 0 ≤ S) (ht : 0 < t) :
    p.1.depth * ∫ s in (0 : ℝ)..1, stepShear p S t s ^ 2 ≤
      2 * S ^ 2 * stepScale p t * (Real.sqrt π / (2 * Real.sqrt 2) +
        3 * (stepHalf p t * exp (-stepHalf p t ^ 2))) := by
  have hA := stepHalf_pos p ht
  have δ := stepScale_pos p ht
  set A := stepHalf p t with hAdef
  set E := exp (-A ^ 2)
  have bound := integral_le_layer (s0 := 1) (F := fun s => stepShear p S t s ^ 2)
    (g := fun a => S ^ 2 * (exp (-2 * a ^ 2) + 3 * E)) hA zero_le_one le_rfl
    ((continuous_stepShear p S t).pow 2) (by fun_prop) (fun s hs => by
      obtain ⟨g0, g1⟩ := stepShear_env hS ht hs (p := p)
      calc stepShear p S t s ^ 2 ≤ (S * (exp (-(A * (1 - s)) ^ 2) + E)) ^ 2 :=
            pow_le_pow_left₀ g0 g1 2
        _ = S ^ 2 * (exp (-(A * (1 - s)) ^ 2) + E) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (gauss_add_sq_le _ _) (sq_nonneg S))
  simp only [sub_self, mul_zero] at bound
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun a : ℝ => exp (-2 * a ^ 2)).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at bound
  have env := integral_gauss_le (β := 2) (X := A) two_pos
  have h0 := p.2.depth
  have K0 : 0 ≤ A⁻¹ * S ^ 2 := by positivity
  calc _ ≤ p.1.depth * (A⁻¹ * (S ^ 2 * ((∫ a in (0 : ℝ)..A, exp (-2 * a ^ 2)) + A * (3 * E)))) :=
        mul_le_mul_of_nonneg_left bound h0.le
    _ ≤ p.1.depth * (A⁻¹ * (S ^ 2 * (Real.sqrt π / (2 * Real.sqrt 2) + A * (3 * E)))) := by
        gcongr
    _ = _ := by
        rw [hAdef, stepHalf_eq ht]
        field_simp

/-- **(N5)** `h ∫ (U χ_z)² ≤ 216 c² G S² δ⁷ / h⁶`. -/
theorem speedSlope_le (hS : 0 ≤ S) (ht : 0 < t) :
    p.1.depth * ∫ s in (0 : ℝ)..1, (stepSpeed p S t s * cutSlope p.1.depth s) ^ 2 ≤
      216 * rootPi ^ 2 * (Real.sqrt π / (2 * Real.sqrt 2)) * S ^ 2 * stepScale p t ^ 7 /
        p.1.depth ^ 6 := by
  have hA := stepHalf_pos p ht
  have δ := stepScale_pos p ht
  have h0 := p.2.depth
  have env := speed_envelope (p := p) hS ht
  have e4 := integral_pow_gauss_le (β := 2) two_pos hA.le 2
  rw [oddFactorial_two] at e4
  have eq : ∫ s in (0 : ℝ)..1, (stepSpeed p S t s * cutSlope p.1.depth s) ^ 2 =
      9 / p.1.depth ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 4 * stepSpeed p S t s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    unfold cutSlope
    field_simp
    ring
  rw [eq]
  have K0 : 0 ≤ 4 * S ^ 2 * stepScale p t ^ 2 * rootPi ^ 2 / stepHalf p t ^ 5 := by positivity
  have total := env.trans (mul_le_mul_of_nonneg_left e4 K0)
  calc _ ≤ p.1.depth * (9 / p.1.depth ^ 2 * (4 * S ^ 2 * stepScale p t ^ 2 * rootPi ^ 2 /
        stepHalf p t ^ 5 * (3 / (2 * 2) ^ 2 * (Real.sqrt π / (2 * Real.sqrt 2))))) := by
        gcongr
    _ = _ := by
        rw [stepHalf_eq ht]
        field_simp
        ring

/-- **(N6')** The reflection: `∫_0^1 (1 - s)² g ≤ (S / A³) c / 3`; the image term reflects to
`∫_A^{2A} (2 A - u)² erfc u ≤ ∫_A^{2A} u² erfc u`. -/
theorem shearSecond_le (hS : 0 ≤ S) (ht : 0 < t) :
    ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 * stepShear p S t s ≤ S / stepHalf p t ^ 3 * (rootPi / 3) := by
  have hA := stepHalf_pos p ht
  set A := stepHalf p t with hAdef
  have ce : Continuous fun a : ℝ => a ^ 2 * erfc a := (continuous_pow 2).mul continuous_erfc
  have cr : Continuous fun a : ℝ => a ^ 2 * erfc (2 * A - a) :=
    (continuous_pow 2).mul (continuous_erfc.comp (by fun_prop))
  have bound := integral_le_layer (s0 := 1) (F := fun s => (1 - s) ^ 2 * stepShear p S t s)
    (g := fun a => S / A ^ 2 * (a ^ 2 * erfc a + a ^ 2 * erfc (2 * A - a))) hA zero_le_one le_rfl
    ((by fun_prop : Continuous fun s : ℝ => (1 - s) ^ 2).mul (continuous_stepShear p S t))
    (continuous_const.mul (ce.add cr)) (fun s hs => by
      obtain ⟨g0, g1⟩ := stepShear_bounds hS ht hs (p := p)
      have w : 0 ≤ 1 - s := by linarith [hs.2]
      calc (1 - s) ^ 2 * stepShear p S t s ≤ (1 - s) ^ 2 * (S * (erfc (A * (1 - s)) +
            erfc (2 * A - A * (1 - s)))) := mul_le_mul_of_nonneg_left g1 (sq_nonneg _)
        _ = _ := by
            rw [one_sub_eq hA s]
            field_simp)
  simp only [sub_self, mul_zero] at bound
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (ce.intervalIntegrable _ _)
    (cr.intervalIntegrable _ _)] at bound
  -- reflect the image term
  have reflect : ∫ a in (0 : ℝ)..A, a ^ 2 * erfc (2 * A - a) ≤ ∫ u in A..2 * A, u ^ 2 * erfc u := by
    have e := intervalIntegral.integral_comp_sub_left (fun u => (2 * A - u) ^ 2 * erfc u) (2 * A)
      (a := 0) (b := A)
    simp only [sub_sub_cancel, sub_zero, show 2 * A - A = A by ring] at e
    rw [e]
    exact intervalIntegral.integral_mono_on (by linarith)
      (((by fun_prop : Continuous fun u : ℝ => (2 * A - u) ^ 2).mul continuous_erfc).intervalIntegrable _ _)
      (ce.intervalIntegrable _ _) fun u hu => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith [hu.2]) (by linarith [hu.1]) 2) (erfc_nonneg u)
  have whole : (∫ a in (0 : ℝ)..A, a ^ 2 * erfc a) + ∫ u in A..2 * A, u ^ 2 * erfc u ≤ rootPi / 3 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (ce.intervalIntegrable _ _)
      (ce.intervalIntegrable _ _)]
    exact integral_sq_mul_erfc_le (by linarith)
  have K0 : 0 ≤ A⁻¹ * (S / A ^ 2) := by positivity
  calc _ ≤ _ := bound
    _ ≤ A⁻¹ * (S / A ^ 2 * (rootPi / 3)) := by gcongr; linarith
    _ = _ := by field_simp

/-- **(N6)** The mass of `Im Ĉ_z`: `∫_0^1 |Im Ĉ_z| ≤ ν S (24 c δ³ / h⁴ + Q δ² / h)`. -/
theorem verticalImag_mass_le (hS : 0 ≤ S) (ht : 0 < t) {Q : ℝ} (hQ : 0 ≤ Q) :
    ∫ s in (0 : ℝ)..1, |stepVerticalImag p S t Q s| ≤
      kinematic p * S * (24 * rootPi * stepScale p t ^ 3 / p.1.depth ^ 4 +
        Q * stepScale p t ^ 2 / p.1.depth) := by
  have ν : 0 ≤ kinematic p := (div_pos p.2.viscosity p.2.density).le
  have h0 := p.2.depth
  have δ := stepScale_pos p ht
  have hA := stepHalf_pos p ht
  have cs := continuous_stepShear p S t
  have cu := continuous_stepSpeed p S t
  have cf : Continuous fun s => kinematic p * (6 / p.1.depth * ((1 - s) ^ 2 * stepShear p S t s) +
      6 / p.1.depth ^ 2 * ((1 - s) * stepSpeed p S t s) + Q * stepSpeed p S t s) := by fun_prop
  have point := intervalIntegral.integral_mono_on zero_le_one
    ((continuous_stepVerticalImag p S t Q).abs.intervalIntegrable (μ := volume) _ _)
    (cf.intervalIntegrable _ _) (fun s hs => by
      have g0 := (stepShear_env hS ht hs (p := p)).1
      obtain ⟨u0, -⟩ := stepSpeed_bounds hS ht hs (p := p)
      obtain ⟨c0, c1⟩ := stepCarry_bounds hS ht hs (p := p)
      have w : 0 ≤ 1 - s := by linarith [hs.2]
      have e : stepVerticalImag p S t Q s = kinematic p * (6 / p.1.depth * ((1 - s) ^ 2 *
          stepShear p S t s) - 6 / p.1.depth ^ 2 * ((1 - s) * stepSpeed p S t s) -
            Q * stepCarry p S t s) := by
        unfold stepVerticalImag cutSlope cutCurve stepCarry
        field_simp
        ring
      rw [e, abs_mul, abs_of_nonneg ν]
      apply mul_le_mul_of_nonneg_left _ ν
      have a1 : 0 ≤ 6 / p.1.depth * ((1 - s) ^ 2 * stepShear p S t s) := by positivity
      have a2 : 0 ≤ 6 / p.1.depth ^ 2 * ((1 - s) * stepSpeed p S t s) := by positivity
      have a3 : Q * stepCarry p S t s ≤ Q * stepSpeed p S t s := mul_le_mul_of_nonneg_left c1 hQ
      have a4 : 0 ≤ Q * stepCarry p S t s := mul_nonneg hQ c0
      rw [abs_le]
      constructor <;> linarith)
  have i1 := shearSecond_le (p := p) hS ht
  have i2 := speed_moment_le (p := p) hS ht
  have i3 := speed_integral_le (p := p) hS ht
  have d1 : Continuous fun s : ℝ => 6 / p.1.depth * ((1 - s) ^ 2 * stepShear p S t s) := by
    fun_prop
  have d2 : Continuous fun s : ℝ => 6 / p.1.depth ^ 2 * ((1 - s) * stepSpeed p S t s) := by
    fun_prop
  have d3 : Continuous fun s : ℝ => Q * stepSpeed p S t s := continuous_const.mul cu
  have d12 : Continuous fun s : ℝ => 6 / p.1.depth * ((1 - s) ^ 2 * stepShear p S t s) +
      6 / p.1.depth ^ 2 * ((1 - s) * stepSpeed p S t s) := d1.add d2
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (d12.intervalIntegrable _ _) (d3.intervalIntegrable _ _), intervalIntegral.integral_add
    (d1.intervalIntegrable _ _) (d2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at point
  calc _ ≤ _ := point
    _ ≤ kinematic p * (6 / p.1.depth * (S / stepHalf p t ^ 3 * (rootPi / 3)) +
          6 / p.1.depth ^ 2 * (2 * S * stepScale p t * (rootPi / 6) / stepHalf p t ^ 2) +
          Q * (S * stepScale p t / (2 * stepHalf p t))) := by gcongr
    _ = _ := by
        rw [stepHalf_eq ht]
        field_simp
        ring

/-- **(N7)** `h ∫ (U² χ_z)² ≤ 54 c³ S⁴ δ⁹ / h⁶`. -/
theorem speedSquareSlope_le (hS : 0 ≤ S) (ht : 0 < t) :
    p.1.depth * ∫ s in (0 : ℝ)..1, (stepSpeed p S t s ^ 2 * cutSlope p.1.depth s) ^ 2 ≤
      54 * rootPi ^ 3 * S ^ 4 * stepScale p t ^ 9 / p.1.depth ^ 6 := by
  have hA := stepHalf_pos p ht
  have δ := stepScale_pos p ht
  have h0 := p.2.depth
  set A := stepHalf p t with hAdef
  have bound := integral_le_layer (s0 := 1)
    (F := fun s => (stepSpeed p S t s ^ 2 * cutSlope p.1.depth s) ^ 2)
    (g := fun a => 9 / p.1.depth ^ 2 * (16 * S ^ 4 * stepScale p t ^ 4 * rootPi ^ 4 / A ^ 4) *
      (a ^ (2 * 2) * exp (-4 * a ^ 2))) hA zero_le_one le_rfl
    (by unfold cutSlope; have := continuous_stepSpeed p S t; fun_prop) (by fun_prop)
    (fun s hs => by
      obtain ⟨u0, u1⟩ := stepSpeed_bounds hS ht hs (p := p)
      have w : 0 ≤ 1 - s := by linarith [hs.2]
      have a0 : 0 ≤ A * (1 - s) := mul_nonneg hA.le w
      have env : stepSpeed p S t s ≤ 2 * S * stepScale p t * (rootPi * exp (-(A * (1 - s)) ^ 2)) :=
        u1.trans (mul_le_mul_of_nonneg_left (ierfc_le a0) (by positivity))
      have four := pow_le_pow_left₀ u0 env 4
      have e4 : exp (-4 * (A * (1 - s)) ^ 2) = exp (-(A * (1 - s)) ^ 2) ^ 4 := by
        rw [← exp_nat_mul]
        congr 1
        push_cast
        ring
      calc (stepSpeed p S t s ^ 2 * cutSlope p.1.depth s) ^ 2 =
            9 / p.1.depth ^ 2 * ((1 - s) ^ 4 * stepSpeed p S t s ^ 4) := by
            unfold cutSlope
            field_simp
            ring
        _ ≤ 9 / p.1.depth ^ 2 * ((1 - s) ^ 4 *
              (2 * S * stepScale p t * (rootPi * exp (-(A * (1 - s)) ^ 2))) ^ 4) := by gcongr
        _ = _ := by
            rw [e4, one_sub_eq hA s]
            field_simp
            ring)
  simp only [sub_self, mul_zero] at bound
  rw [intervalIntegral.integral_const_mul] at bound
  have env := integral_pow_gauss_le (β := 4) (by norm_num) hA.le 2
  rw [oddFactorial_two, show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at env
  have root := rootPi_mul_sqrt
  calc _ ≤ p.1.depth * (A⁻¹ * (9 / p.1.depth ^ 2 * (16 * S ^ 4 * stepScale p t ^ 4 * rootPi ^ 4 /
        A ^ 4) * ∫ a in (0 : ℝ)..A, a ^ (2 * 2) * exp (-4 * a ^ 2))) :=
        mul_le_mul_of_nonneg_left bound h0.le
    _ ≤ p.1.depth * (A⁻¹ * (9 / p.1.depth ^ 2 * (16 * S ^ 4 * stepScale p t ^ 4 * rootPi ^ 4 /
        A ^ 4) * (3 / (2 * 4) ^ 2 * (Real.sqrt π / (2 * 2))))) := by gcongr
    _ = 54 * rootPi ^ 3 * (rootPi * Real.sqrt π) * S ^ 4 * stepScale p t ^ 9 / p.1.depth ^ 6 := by
        rw [hAdef, stepHalf_eq ht]
        field_simp
        ring
    _ = _ := by rw [root, mul_one]

/-- **(N8)** The mass of `Re Ĉ_z`: `∫_0^1 |α U² χ| ≤ |α| a2* S² δ³ / h`. -/
theorem verticalReal_mass_le (hS : 0 ≤ S) (ht : 0 < t) (α : ℝ) :
    ∫ s in (0 : ℝ)..1, |stepVerticalReal p S t α s| ≤
      |α| * (8 * (Real.sqrt 2 - 1) * rootPi / 3 * S ^ 2 * stepScale p t ^ 3 / p.1.depth) := by
  have h0 := p.2.depth
  have cu := continuous_stepSpeed p S t
  have point := intervalIntegral.integral_mono_on zero_le_one
    ((continuous_stepVerticalReal p S t α).abs.intervalIntegrable (μ := volume) _ _)
    ((continuous_const.mul (cu.pow 2)).intervalIntegrable _ _) (g := fun s => |α| * stepSpeed p S t s ^ 2)
    (fun s hs => by
      have w : 0 ≤ 1 - s := by linarith [hs.2]
      have c0 : 0 ≤ cut s := by
        unfold cut
        have : (1 - s) ^ 3 ≤ 1 := pow_le_one₀ w (by linarith [hs.1])
        linarith
      have c1 : cut s ≤ 1 := by
        unfold cut
        have := pow_nonneg w 3
        linarith
      unfold stepVerticalReal
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (stepSpeed p S t s)), abs_of_nonneg c0]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (stepSpeed p S t s)]) (abs_nonneg _))
  rw [intervalIntegral.integral_const_mul] at point
  have sq := speedSq_le (p := p) hS ht
  calc _ ≤ _ := point
    _ ≤ |α| * (8 * (Real.sqrt 2 - 1) * rootPi / 3 * S ^ 2 * stepScale p t ^ 3 / p.1.depth) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [le_div_iff₀ h0]
        linarith

end LiftNative


/-! ### The lift majorant -/

section LiftWords

variable {p : Point} {S t : ℝ}

/-- `√h ‖f‖ ≤ B` from `h ∫ f² ≤ B²`. -/
theorem sqrt_norm_le {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (h : p.1.depth * ∫ s in (0 : ℝ)..1, f s ^ 2 ≤ B ^ 2) :
    Real.sqrt p.1.depth * ‖toL2 hf‖ ≤ B := by
  have h0 := p.2.depth
  rw [← pow_le_pow_iff_left₀ (by positivity) hB two_ne_zero, mul_pow, Real.sq_sqrt h0.le,
    norm_sq_of_ae (toL2_coe hf)]
  exact h

/-- `1 ≤ g0* ≤ 2`. -/
theorem g0Star_bounds : 1 ≤ g0Star ∧ g0Star ≤ 2 := by
  have lo : 1 ≤ π / 2 := by linarith [pi_gt_three]
  have hi : π / 2 ≤ 4 := by linarith [pi_le_four]
  have s1 : 1 ≤ Real.sqrt (π / 2) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt lo
  have four : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s2 : Real.sqrt (π / 2) ≤ 2 := (Real.sqrt_le_sqrt hi).trans_eq four
  unfold g0Star
  constructor
  · rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt s1
  · calc Real.sqrt (Real.sqrt (π / 2)) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt s2
      _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := four

/-- `1 / 2 ≤ c ≤ 1`. -/
theorem rootPi_bounds : 1 / 2 ≤ rootPi ∧ rootPi ≤ 1 := by
  have hπ := Real.sqrt_pos.2 pi_pos
  constructor
  · rw [rootPi, le_inv_comm₀ (by norm_num) hπ]
    rw [show (1 / 2 : ℝ)⁻¹ = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num]
    exact Real.sqrt_le_sqrt pi_le_four
  · rw [rootPi, inv_le_one₀ hπ]
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [pi_gt_three])

/-- `√(x² + y) ≤ x + y` for `x ≥ 1 / 2`, `y ≥ 0`. -/
theorem sqrt_add_le {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 0 ≤ y) : Real.sqrt (x ^ 2 + y) ≤ x + y := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

/-- `2 G = g0*²`, `G = √π / (2 √2)`. -/
theorem two_G : 2 * (Real.sqrt π / (2 * Real.sqrt 2)) = g0Star ^ 2 := by
  rw [g0Star_sq]
  have := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
  field_simp

/-- `√δ` powers: `(√δ)^(2n) = δ^n`. -/
theorem root_pow_two (ht : 0 < t) (n : ℕ) :
    (Real.sqrt (stepScale p t) ^ n) ^ 2 = stepScale p t ^ n := by
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (stepScale_pos p ht).le]

/-- The first lift kernel `A0 = -2 H χ_z - 3 g χ_zz - U χ_zzz`. -/
def liftZero (p : Point) (S t s : ℝ) : ℝ :=
  -2 * stepCurve p S t s * cutSlope p.1.depth s - 3 * stepShear p S t s * cutCurve p.1.depth s -
    stepSpeed p S t s * cutThird p.1.depth

/-- The second lift kernel `A2 = g χ + U χ_z`. -/
def liftTwo (p : Point) (S t s : ℝ) : ℝ :=
  stepShear p S t s * cut s + stepSpeed p S t s * cutSlope p.1.depth s

/-- `A0` is continuous. -/
theorem continuous_liftZero : Continuous (liftZero p S t) := by
  have := continuous_stepCurve p S t
  have := continuous_stepShear p S t
  have := continuous_stepSpeed p S t
  unfold liftZero cutSlope cutCurve cutThird
  fun_prop

/-- `A2` is continuous. -/
theorem continuous_liftTwo : Continuous (liftTwo p S t) := by
  have := continuous_stepShear p S t
  have := continuous_stepSpeed p S t
  unfold liftTwo cut cutSlope
  fun_prop

/-- The key constant comparison: `18 ε + 6 √a2* ≤ 12 c g0*` for `0 ≤ ε ≤ 1 / 30`. -/
theorem lift_constant {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 30) :
    18 * ε + 6 * Real.sqrt a2Star ≤ 12 * rootPi * g0Star := by
  obtain ⟨c0, c1⟩ := rootPi_bounds
  obtain ⟨g1, g2⟩ := g0Star_bounds
  have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have r2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have r1 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have a0 : 0 ≤ a2Star := by
    unfold a2Star psiStar
    have := rootPi_pos
    unfold rootPi at this
    have : 0 ≤ Real.sqrt 2 - 1 := by linarith
    positivity
  have X : 12 * rootPi * g0Star - 18 * ε ≥ 0 := by nlinarith
  have Y2 : (6 * Real.sqrt a2Star) ^ 2 = 96 * (Real.sqrt 2 - 1) * rootPi := by
    rw [mul_pow, Real.sq_sqrt a0]
    unfold a2Star psiStar rootPi
    ring
  have X2 : (12 * rootPi * g0Star) ^ 2 = 72 * Real.sqrt 2 * rootPi := by
    rw [mul_pow, mul_pow, g0Star_sq]
    have e : rootPi ^ 2 * Real.sqrt π = rootPi := by
      rw [sq, mul_assoc, rootPi_mul_sqrt, mul_one]
    have r := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
    field_simp
    rw [s2]
    linear_combination 144 * rootPi_mul_sqrt
  have key : (6 * Real.sqrt a2Star) ^ 2 ≤ (12 * rootPi * g0Star - 18 * ε) ^ 2 := by
    rw [Y2]
    nlinarith [X2, mul_nonneg h0 (mul_nonneg (by linarith : (0 : ℝ) ≤ rootPi) (by linarith : (0 : ℝ) ≤ g0Star))]
  have := (pow_le_pow_iff_left₀ (by positivity) X two_ne_zero).1 key
  linarith

/-- `A^n exp (-A²) ≤ 4096 / 2^92` for `A ≥ 8`, `n ≤ 4`. -/
theorem low_gauss_le {A : ℝ} (hA : 8 ≤ A) {n : ℕ} (hn : n ≤ 4) :
    A ^ n * exp (-A ^ 2) ≤ 4096 * (2 ^ 92 : ℝ)⁻¹ := by
  have := fourth_gauss_le hA
  have : A ^ n ≤ A ^ 4 := pow_le_pow_right₀ (by linarith) hn
  nlinarith [exp_pos (-A ^ 2)]

/-- **The first lift kernel.** `√h ‖A0‖ ≤ S aA* δ^(3/2) / h³` for `A ≥ 8`. -/
theorem liftZero_le (hS : 0 ≤ S) (ht : 0 < t) (A8 : 8 ≤ stepHalf p t) :
    Real.sqrt p.1.depth * ‖toL2 (continuous_liftZero (p := p) (S := S) (t := t))‖ ≤
      S * liftStar * Real.sqrt (stepScale p t) ^ 3 / p.1.depth ^ 3 := by
  have h0 := p.2.depth
  have rh := Real.sqrt_pos.2 h0
  have δ := stepScale_pos p ht
  set ρ := Real.sqrt (stepScale p t)
  have ρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  set A := stepHalf p t with hAdef
  set E := exp (-A ^ 2)
  obtain ⟨c0, c1⟩ := rootPi_bounds
  obtain ⟨g1, g2⟩ := g0Star_bounds
  have cH := continuous_stepCurve p S t
  have cg := continuous_stepShear p S t
  have cu := continuous_stepSpeed p S t
  have k1 : Continuous fun s => (1 - s) ^ 2 * stepCurve p S t s := by fun_prop
  have k2 : Continuous fun s => (1 - s) * stepShear p S t s := by fun_prop
  have f1 : Continuous fun s => -(6 / p.1.depth) * ((1 - s) ^ 2 * stepCurve p S t s) := by fun_prop
  have f2 : Continuous fun s => 18 / p.1.depth ^ 2 * ((1 - s) * stepShear p S t s) := by fun_prop
  have f3 : Continuous fun s => -(6 / p.1.depth ^ 3) * stepSpeed p S t s := by fun_prop
  have f12 : Continuous fun s => -(6 / p.1.depth) * ((1 - s) ^ 2 * stepCurve p S t s) +
      18 / p.1.depth ^ 2 * ((1 - s) * stepShear p S t s) := f1.add f2
  have split := norm_toL2_add_le (continuous_liftZero (p := p) (S := S) (t := t)) f12 f3
    (fun s => by unfold liftZero cutSlope cutCurve cutThird; field_simp; ring)
  have split' := norm_toL2_add_le f12 f1 f2 (fun _ => rfl)
  rw [norm_toL2_smul f1 k1 _ (fun _ => rfl), norm_toL2_smul f2 k2 _ (fun _ => rfl),
    norm_toL2_smul f3 cu _ (fun _ => rfl)] at *
  -- the three norms
  have n1 : Real.sqrt p.1.depth * ‖toL2 k1‖ ≤
      Real.sqrt 3 * S * rootPi * g0Star * ρ ^ 3 / p.1.depth ^ 2 := by
    apply sqrt_norm_le k1 (by positivity)
    refine (curve_le hS ht).trans (le_of_eq ?_)
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), root_pow_two ht,
      ← two_G]
    ring
  have ε0 : 0 ≤ 8 * (A ^ 3 * E) := by positivity
  have n2 : Real.sqrt p.1.depth * ‖toL2 k2‖ ≤ S * ρ ^ 3 * (g0Star + 8 * (A ^ 3 * E)) /
      p.1.depth := by
    apply sqrt_norm_le k2 (by positivity)
    refine (shearFirst_le hS ht).trans ?_
    rw [two_G, div_pow, mul_pow, mul_pow, root_pow_two ht]
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_add_le (x := g0Star) (by linarith) ε0) 2
    rw [Real.sq_sqrt (by positivity)] at this
    have K : 0 ≤ S ^ 2 * stepScale p t ^ 3 / p.1.depth ^ 2 := by positivity
    calc S ^ 2 * stepScale p t ^ 3 / p.1.depth ^ 2 * (g0Star ^ 2 + 8 * (A ^ 3 * E)) ≤
          S ^ 2 * stepScale p t ^ 3 / p.1.depth ^ 2 * (g0Star + 8 * (A ^ 3 * E)) ^ 2 :=
          mul_le_mul_of_nonneg_left this K
      _ = _ := by ring
  have n3 : Real.sqrt p.1.depth * ‖toL2 cu‖ ≤ Real.sqrt a2Star * S * ρ ^ 3 := by
    apply sqrt_norm_le cu (by positivity)
    refine (speedSq_le hS ht).trans (le_of_eq ?_)
    have a0 : 0 ≤ a2Star := by
      unfold a2Star psiStar
      have := rootPi_pos
      unfold rootPi at this
      have : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by norm_num)
      have : 0 ≤ Real.sqrt 2 - 1 := by linarith
      positivity
    rw [mul_pow, mul_pow, Real.sq_sqrt a0, root_pow_two ht]
    unfold a2Star psiStar rootPi
    ring
  have small : 8 * (A ^ 3 * E) ≤ 1 / 30 := by
    have := low_gauss_le A8 (n := 3) (by norm_num)
    have num : (8 : ℝ) * (4096 * (2 ^ 92)⁻¹) ≤ 1 / 30 := by norm_num
    linarith
  have key := lift_constant ε0 small
  have abs1 : |-(6 / p.1.depth)| = 6 / p.1.depth := by
    rw [abs_neg, abs_of_pos (by positivity)]
  have abs2 : |18 / p.1.depth ^ 2| = 18 / p.1.depth ^ 2 := abs_of_pos (by positivity)
  have abs3 : |-(6 / p.1.depth ^ 3)| = 6 / p.1.depth ^ 3 := by
    rw [abs_neg, abs_of_pos (by positivity)]
  rw [abs1, abs2] at split'
  rw [abs3] at split
  have total : Real.sqrt p.1.depth * ‖toL2 (continuous_liftZero (p := p) (S := S) (t := t))‖ ≤
      6 / p.1.depth * (Real.sqrt p.1.depth * ‖toL2 k1‖) +
        18 / p.1.depth ^ 2 * (Real.sqrt p.1.depth * ‖toL2 k2‖) +
        6 / p.1.depth ^ 3 * (Real.sqrt p.1.depth * ‖toL2 cu‖) := by
    have := mul_le_mul_of_nonneg_left (split.trans (add_le_add split' le_rfl)) rh.le
    nlinarith
  refine total.trans ?_
  have i1 := mul_le_mul_of_nonneg_left n1 (by positivity : (0 : ℝ) ≤ 6 / p.1.depth)
  have i2 := mul_le_mul_of_nonneg_left n2 (by positivity : (0 : ℝ) ≤ 18 / p.1.depth ^ 2)
  have i3 := mul_le_mul_of_nonneg_left n3 (by positivity : (0 : ℝ) ≤ 6 / p.1.depth ^ 3)
  have sum : 6 / p.1.depth * (Real.sqrt 3 * S * rootPi * g0Star * ρ ^ 3 / p.1.depth ^ 2) +
      18 / p.1.depth ^ 2 * (S * ρ ^ 3 * (g0Star + 8 * (A ^ 3 * E)) / p.1.depth) +
      6 / p.1.depth ^ 3 * (Real.sqrt a2Star * S * ρ ^ 3) =
      S * ρ ^ 3 / p.1.depth ^ 3 * (6 * Real.sqrt 3 * rootPi * g0Star + 18 * g0Star +
        (18 * (8 * (A ^ 3 * E)) + 6 * Real.sqrt a2Star)) := by
    field_simp
    ring
  have target : S * liftStar * ρ ^ 3 / p.1.depth ^ 3 = S * ρ ^ 3 / p.1.depth ^ 3 *
      (6 * Real.sqrt 3 * rootPi * g0Star + 18 * g0Star + 12 * rootPi * g0Star) := by
    unfold liftStar psiStar rootPi
    ring
  rw [target]
  have K0 : 0 ≤ S * ρ ^ 3 / p.1.depth ^ 3 := by positivity
  calc _ ≤ _ := add_le_add (add_le_add i1 i2) i3
    _ = _ := sum
    _ ≤ _ := by gcongr

/-- **The second lift kernel.** `√h ‖A2‖ ≤ S (g0* δ^(1/2) + aJ* δ^(7/2) / h³)` for `A ≥ 8`. -/
theorem liftTwo_le (hS : 0 ≤ S) (ht : 0 < t) (A8 : 8 ≤ stepHalf p t) :
    Real.sqrt p.1.depth * ‖toL2 (continuous_liftTwo (p := p) (S := S) (t := t))‖ ≤
      S * (g0Star * Real.sqrt (stepScale p t) + jetStar * Real.sqrt (stepScale p t) ^ 7 /
        p.1.depth ^ 3) := by
  have h0 := p.2.depth
  have rh := Real.sqrt_pos.2 h0
  have δ := stepScale_pos p ht
  set ρ := Real.sqrt (stepScale p t) with hρ
  have ρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  set A := stepHalf p t with hAdef
  set E := exp (-A ^ 2)
  obtain ⟨c0, c1⟩ := rootPi_bounds
  obtain ⟨g1, g2⟩ := g0Star_bounds
  have cg := continuous_stepShear p S t
  have cu := continuous_stepSpeed p S t
  have f1 : Continuous fun s => stepShear p S t s * cut s := by unfold cut; fun_prop
  have f2 : Continuous fun s => stepSpeed p S t s * cutSlope p.1.depth s := by
    unfold cutSlope; fun_prop
  have split := norm_toL2_add_le (continuous_liftTwo (p := p) (S := S) (t := t)) f1 f2
    (fun _ => rfl)
  have mono := norm_toL2_mono f1 cg (fun s hs => by
    have w : 0 ≤ 1 - s := by linarith [hs.2]
    have c0 : 0 ≤ cut s := by
      unfold cut
      have : (1 - s) ^ 3 ≤ 1 := pow_le_one₀ w (by linarith [hs.1])
      linarith
    have c1 : cut s ≤ 1 := by
      unfold cut
      have := pow_nonneg w 3
      linarith
    rw [abs_mul, abs_of_nonneg c0]
    nlinarith [abs_nonneg (stepShear p S t s)])
  have ε0 : 0 ≤ 6 * (A * E) := by positivity
  have n1 : Real.sqrt p.1.depth * ‖toL2 cg‖ ≤ S * ρ * (g0Star + 6 * (A * E)) := by
    apply sqrt_norm_le cg (by positivity)
    refine (shearSq_le hS ht).trans ?_
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_add_le (x := g0Star) (by linarith) ε0) 2
    rw [Real.sq_sqrt (by positivity)] at this
    have e : 2 * S ^ 2 * stepScale p t * (Real.sqrt π / (2 * Real.sqrt 2) + 3 * (A * E)) =
        S ^ 2 * stepScale p t * (g0Star ^ 2 + 6 * (A * E)) := by
      rw [← two_G]
      ring
    rw [e, mul_pow, mul_pow, Real.sq_sqrt δ.le]
    have K : 0 ≤ S ^ 2 * stepScale p t := by positivity
    calc S ^ 2 * stepScale p t * (g0Star ^ 2 + 6 * (A * E)) ≤
          S ^ 2 * stepScale p t * (g0Star + 6 * (A * E)) ^ 2 := mul_le_mul_of_nonneg_left this K
      _ = _ := by ring
  have n2 : Real.sqrt p.1.depth * ‖toL2 f2‖ ≤
      6 * Real.sqrt 3 * rootPi * g0Star * S * ρ ^ 7 / p.1.depth ^ 3 := by
    apply sqrt_norm_le f2 (by positivity)
    refine (speedSlope_le hS ht).trans (le_of_eq ?_)
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      root_pow_two ht, ← two_G]
    ring
  -- the slab excess below the `√15` part of `aJ*`
  have excess : S * ρ * (6 * (A * E)) ≤ S * (g0Star * Real.sqrt 15) * ρ ^ 7 / p.1.depth ^ 3 := by
    have small : 48 * (A ^ 4 * E) ≤ 3 := by
      have := fourth_gauss_le A8
      have num : (48 : ℝ) * (4096 * (2 ^ 92)⁻¹) ≤ 3 := by norm_num
      linarith
    have s15 : 3 ≤ Real.sqrt 15 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have six : ρ ^ 7 = ρ * stepScale p t ^ 3 := by
      rw [show 7 = 1 + 2 * 3 by norm_num, pow_add, pow_one, pow_mul, Real.sq_sqrt δ.le]
    have hδh : stepScale p t / p.1.depth = 1 / (2 * A) := by
      rw [hAdef, stepHalf_eq ht]
      field_simp
    have cube : stepScale p t ^ 3 / p.1.depth ^ 3 = 1 / (8 * A ^ 3) := by
      rw [← div_pow, hδh]
      field_simp
      ring
    rw [six, show S * (g0Star * Real.sqrt 15) * (ρ * stepScale p t ^ 3) / p.1.depth ^ 3 =
      S * ρ * (g0Star * Real.sqrt 15 * (stepScale p t ^ 3 / p.1.depth ^ 3)) by ring, cube]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hA := stepHalf_pos p ht
    rw [show g0Star * Real.sqrt 15 * (1 / (8 * A ^ 3)) = g0Star * Real.sqrt 15 / (8 * A ^ 3) by
      ring, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul g1 s15 (by norm_num) (by linarith)]
  have total : Real.sqrt p.1.depth * ‖toL2 (continuous_liftTwo (p := p) (S := S) (t := t))‖ ≤
      Real.sqrt p.1.depth * ‖toL2 cg‖ + Real.sqrt p.1.depth * ‖toL2 f2‖ := by
    have := mul_le_mul_of_nonneg_left (split.trans (add_le_add mono le_rfl)) rh.le
    linarith
  have target : S * (g0Star * ρ + jetStar * ρ ^ 7 / p.1.depth ^ 3) =
      S * ρ * g0Star + S * (g0Star * Real.sqrt 15) * ρ ^ 7 / p.1.depth ^ 3 +
        6 * Real.sqrt 3 * rootPi * g0Star * S * ρ ^ 7 / p.1.depth ^ 3 := by
    unfold jetStar psiStar rootPi
    ring
  rw [target]
  have := add_le_add n1 n2
  nlinarith


/-- `√h ‖U² χ_z‖ ≤ aa* S² δ^(9/2) / h³`. -/
theorem speedSquareSlope_norm (hS : 0 ≤ S) (ht : 0 < t) :
    Real.sqrt p.1.depth * ‖toL2 (show Continuous fun s => stepSpeed p S t s ^ 2 *
      cutSlope p.1.depth s by have := continuous_stepSpeed p S t; unfold cutSlope; fun_prop)‖ ≤
      aaStar * S ^ 2 * Real.sqrt (stepScale p t) ^ 9 / p.1.depth ^ 3 := by
  have h0 := p.2.depth
  apply sqrt_norm_le _ (by unfold aaStar; positivity)
  refine (speedSquareSlope_le hS ht).trans (le_of_eq ?_)
  rw [div_pow, mul_pow, mul_pow, aaStar, Real.sq_sqrt (by have := psiStar_nonneg; positivity),
    root_pow_two ht]
  unfold psiStar rootPi
  ring

/-- **The physical lift kernel of the step.** For `A ≥ 8`, `α = k0 n_x ≥ 0` and
`Q = (k0 |n|)²`: `√h √(‖C_x - Q h Kstar Ĉ_z'‖² + ‖C_x' + Q h Kstar Ĉ_z‖²)` is below the four
lift power sums with exact constants. -/
theorem lift_physical (hS : 0 ≤ S) (ht : 0 < t) (A8 : 8 ≤ stepHalf p t) {k0 : ℝ} {k : Frequency}
    (hα : 0 ≤ k0 * windWave k) :
    Real.sqrt p.1.depth * Real.sqrt
      (‖(lift (profileCoefficients p k0 k S t)).1.1 - ((k0 * waveNumber k) ^ 2 * p.1.depth) •
          Kstar (lift (profileCoefficients p k0 k S t)).2.2‖ ^ 2 +
        ‖(lift (profileCoefficients p k0 k S t)).1.2 + ((k0 * waveNumber k) ^ 2 * p.1.depth) •
          Kstar (lift (profileCoefficients p k0 k S t)).2.1‖ ^ 2) ≤
      kinematic p * S * ((k0 * waveNumber k) ^ 2 * g0Star * Real.sqrt (stepScale p t) +
          (liftStar * Real.sqrt (stepScale p t) ^ 3 + (k0 * waveNumber k) ^ 2 * jetStar *
            Real.sqrt (stepScale p t) ^ 7) * (p.1.depth ^ 3)⁻¹) +
        kinematic p * S * (k0 * waveNumber k) ^ 2 * Real.sqrt p.1.depth *
          ((k0 * waveNumber k) ^ 2 * Real.sqrt (stepScale p t) ^ 4 +
            24 * psiStar * Real.sqrt (stepScale p t) ^ 6 * (p.1.depth ^ 3)⁻¹) +
        k0 * windWave k * S ^ 2 * (aaStar * Real.sqrt (stepScale p t) ^ 9 * (p.1.depth ^ 3)⁻¹ +
          (k0 * waveNumber k) ^ 2 * Real.sqrt p.1.depth * a2Star *
            Real.sqrt (stepScale p t) ^ 6) := by
  set c := profileCoefficients p k0 k S t
  set Q := (k0 * waveNumber k) ^ 2 with hQdef
  set α := k0 * windWave k with hαdef
  set ν := kinematic p with hν
  set h := p.1.depth with hh
  have h0 : 0 < h := p.2.depth
  have rh := Real.sqrt_pos.2 h0
  have δ := stepScale_pos p ht
  set ρ := Real.sqrt (stepScale p t) with hρ
  have ρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have Q0 : 0 ≤ Q := sq_nonneg _
  have ν0 : 0 ≤ ν := (div_pos p.2.viscosity p.2.density).le
  have Qh0 : 0 ≤ Q * h := by positivity
  -- the classes
  have cLR := continuous_stepLiftReal p S t Q
  have cLI := continuous_stepLiftImag p S t α
  have cVR := continuous_stepVerticalReal p S t α
  have cVI := continuous_stepVerticalImag p S t Q
  have cA0 := continuous_liftZero (p := p) (S := S) (t := t)
  have cA2 := continuous_liftTwo (p := p) (S := S) (t := t)
  have cS2 : Continuous fun s => stepSpeed p S t s ^ 2 * cutSlope p.1.depth s := by
    have := continuous_stepSpeed p S t
    unfold cutSlope
    fun_prop
  have cnA0 : Continuous fun s => ν * liftZero p S t s := continuous_const.mul cA0
  have cnA2 : Continuous fun s => Q * ν * liftTwo p S t s := continuous_const.mul cA2
  -- the real part
  have real : Real.sqrt h * ‖(lift c).1.1‖ ≤
      ν * (S * liftStar * ρ ^ 3 / h ^ 3) + Q * ν * (S * (g0Star * ρ + jetStar * ρ ^ 7 / h ^ 3)) := by
    have split := norm_toL2_add_le cLR cnA0 cnA2 (fun s => by
      unfold stepLiftReal liftZero liftTwo
      ring)
    rw [norm_toL2_smul cnA0 cA0 ν (fun _ => rfl), norm_toL2_smul cnA2 cA2 (Q * ν) (fun s => by ring),
      abs_of_nonneg ν0, abs_of_nonneg (mul_nonneg Q0 ν0)] at split
    have z := liftZero_le hS ht A8 (p := p)
    have w := liftTwo_le hS ht A8 (p := p)
    change Real.sqrt h * ‖toL2 cLR‖ ≤ _
    have := mul_le_mul_of_nonneg_left split rh.le
    nlinarith [mul_le_mul_of_nonneg_left z ν0, mul_le_mul_of_nonneg_left w (mul_nonneg Q0 ν0)]
  have imagK : Real.sqrt h * (Q * h * ‖Kstar (lift c).2.2‖) ≤
      ν * S * Q * Real.sqrt h * (Q * ρ ^ 4 + 24 * rootPi * ρ ^ 6 / h ^ 3) := by
    have m := (norm_Kstar_toL2_le cVI).trans (verticalImag_mass_le hS ht Q0 (p := p))
    change ‖Kstar (toL2 cVI)‖ ≤ _ at m
    change Real.sqrt h * (Q * h * ‖Kstar (toL2 cVI)‖) ≤ _
    have r4 : ρ ^ 4 = stepScale p t ^ 2 := by
      rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt δ.le]
    have r6 : ρ ^ 6 = stepScale p t ^ 3 := by
      rw [show 6 = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt δ.le]
    rw [r4, r6]
    calc Real.sqrt h * (Q * h * ‖Kstar (toL2 cVI)‖) ≤
          Real.sqrt h * (Q * h * (kinematic p * S * (24 * rootPi * stepScale p t ^ 3 / h ^ 4 +
            Q * stepScale p t ^ 2 / h))) := by gcongr
      _ = _ := by
          field_simp
          ring
  have imag : Real.sqrt h * ‖(lift c).1.2‖ ≤ α * (aaStar * S ^ 2 * ρ ^ 9 / h ^ 3) := by
    have e := norm_toL2_smul cLI cS2 α (fun _ => rfl)
    change Real.sqrt h * ‖toL2 cLI‖ ≤ _
    rw [e, abs_of_nonneg hα]
    have := speedSquareSlope_norm hS ht (p := p)
    calc Real.sqrt h * (α * ‖toL2 cS2‖) = α * (Real.sqrt h * ‖toL2 cS2‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hα
  have realK : Real.sqrt h * (Q * h * ‖Kstar (lift c).2.1‖) ≤
      α * (Q * Real.sqrt h * a2Star * S ^ 2 * ρ ^ 6) := by
    have m := (norm_Kstar_toL2_le cVR).trans (verticalReal_mass_le hS ht α (p := p))
    change ‖Kstar (toL2 cVR)‖ ≤ _ at m
    change Real.sqrt h * (Q * h * ‖Kstar (toL2 cVR)‖) ≤ _
    rw [abs_of_nonneg hα] at m
    have r6 : ρ ^ 6 = stepScale p t ^ 3 := by
      rw [show 6 = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt δ.le]
    rw [r6]
    calc Real.sqrt h * (Q * h * ‖Kstar (toL2 cVR)‖) ≤
          Real.sqrt h * (Q * h * (α * (8 * (Real.sqrt 2 - 1) * rootPi / 3 * S ^ 2 *
            stepScale p t ^ 3 / h))) := by gcongr
      _ = _ := by
          unfold a2Star psiStar rootPi
          field_simp
  -- the triangle inequalities
  have tr : ‖(lift c).1.1 - (Q * h) • Kstar (lift c).2.2‖ ≤
      ‖(lift c).1.1‖ + Q * h * ‖Kstar (lift c).2.2‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg Qh0]
  have ti : ‖(lift c).1.2 + (Q * h) • Kstar (lift c).2.1‖ ≤
      ‖(lift c).1.2‖ + Q * h * ‖Kstar (lift c).2.1‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg Qh0]
  have pyth : Real.sqrt (‖(lift c).1.1 - (Q * h) • Kstar (lift c).2.2‖ ^ 2 +
      ‖(lift c).1.2 + (Q * h) • Kstar (lift c).2.1‖ ^ 2) ≤
      ‖(lift c).1.1 - (Q * h) • Kstar (lift c).2.2‖ +
        ‖(lift c).1.2 + (Q * h) • Kstar (lift c).2.1‖ := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [norm_nonneg ((lift c).1.1 - (Q * h) • Kstar (lift c).2.2),
      norm_nonneg ((lift c).1.2 + (Q * h) • Kstar (lift c).2.1)]
  have total : Real.sqrt h * Real.sqrt (‖(lift c).1.1 - (Q * h) • Kstar (lift c).2.2‖ ^ 2 +
      ‖(lift c).1.2 + (Q * h) • Kstar (lift c).2.1‖ ^ 2) ≤
      Real.sqrt h * ‖(lift c).1.1‖ + Real.sqrt h * (Q * h * ‖Kstar (lift c).2.2‖) +
        (Real.sqrt h * ‖(lift c).1.2‖ + Real.sqrt h * (Q * h * ‖Kstar (lift c).2.1‖)) := by
    have := mul_le_mul_of_nonneg_left (pyth.trans (add_le_add tr ti)) rh.le
    linarith
  refine total.trans ?_
  have target : ν * S * (Q * g0Star * ρ + (liftStar * ρ ^ 3 + Q * jetStar * ρ ^ 7) * (h ^ 3)⁻¹) +
      ν * S * Q * Real.sqrt h * (Q * ρ ^ 4 + 24 * psiStar * ρ ^ 6 * (h ^ 3)⁻¹) +
      α * S ^ 2 * (aaStar * ρ ^ 9 * (h ^ 3)⁻¹ + Q * Real.sqrt h * a2Star * ρ ^ 6) =
      (ν * (S * liftStar * ρ ^ 3 / h ^ 3) + Q * ν * (S * (g0Star * ρ + jetStar * ρ ^ 7 / h ^ 3))) +
        ν * S * Q * Real.sqrt h * (Q * ρ ^ 4 + 24 * rootPi * ρ ^ 6 / h ^ 3) +
        (α * (aaStar * S ^ 2 * ρ ^ 9 / h ^ 3) + α * (Q * Real.sqrt h * a2Star * S ^ 2 * ρ ^ 6)) := by
    unfold psiStar rootPi
    ring
  rw [target]
  linarith

end LiftWords


/-! ### `StepAt` and the physical layer premise of the step -/

section Step

variable {b : SharpBasis} {w : SharpCell} {p : Point} {t : ℝ} {k : Frequency}

open DriftEnvelope in
/-- **liftBound of `StepAt`.** At the model point, `√h liftNorm ≤ liftExact` for `n_x ≥ 0`. -/
theorem liftBound_model (hk0 : 0 < b.base) (time : StepTime b w p t) (basis : SharpBasisRows b)
    (wind : 0 ≤ windWave k) :
    Real.sqrt b.depth * liftNorm (PhysicalModeAdapter.scaledPoint p b.base hk0) k
      (lift (modelCoefficients b.base (profileCoefficients p b.base k b.shear t))) ≤
      liftExact b k t := by
  change Real.sqrt b.depth * liftNorm (PhysicalModeAdapter.scaledPoint p b.base hk0) k
    ((lift (profileCoefficients p b.base k b.shear t)).1,
      (b.base • (lift (profileCoefficients p b.base k b.shear t)).2.1,
        b.base • (lift (profileCoefficients p b.base k b.shear t)).2.2)) ≤ _
  rw [liftNorm_scaled, ← time.depth]
  refine (lift_physical basis.shearWord.le time.positive time.half_ge
    (mul_nonneg hk0.le wind)).trans (le_of_eq ?_)
  unfold liftExact
  rw [layerRoot_eq time, waveSq_eq, time.depth, time.kinematic]

/-- **`StepAt` of the step profile.** At every time `0 < t ≤ t1` of a sharp cell (window and
root rows), for a mode with `n_x ≥ 0`, the model coefficients of the step profile obey `StepAt`
at the model point. -/
theorem stepAt_step (basis : SharpBasisRows b) (hk0 : 0 < b.base) (time : StepTime b w p t)
    (wind : 0 ≤ windWave k) :
    StepAt (PhysicalModeAdapter.scaledPoint p b.base hk0) k b
      (modelCoefficients b.base (profileCoefficients p b.base k b.shear t)) t where
  jetBound := jetBound_model basis hk0 time
  liftBound := liftBound_model hk0 time basis wind
  speedBound := speedBound_model basis time

open DriftEnvelope in
/-- **The physical layer premise of the step, complete.** With the basis rows, separated pi
words, the cell rows, the closed-form rows of the layer words, at a time `0 < t ≤ t1` of the
cell, for an along-wind mode (`n_x = 1`): `PhysicalLayerAt` of the step profile at the words. -/
theorem physicalLayerAt_step_full {cert : Navier.Semantics.DefiniteCertificate.Certificate} {r : LayerRoots}
    {pw : LayerWords} (basis : SharpBasisRows b) (sep : PiSeparated b)
    (cell : SharpCellRows b w cert) (time : StepTime b w p t) (rows : LayerClosedRows b w k r pw)
    (wind : windWave k = 1) :
    PhysicalLayerAt p b.base k (profileCoefficients p b.base k b.shear t) pw := by
  have hk0 : 0 < b.base := basis.parameters 5
  have step := stepAt_step basis hk0 time (k := k) (by rw [wind]; norm_num)
  have jet := jet_word_of_step basis cell sep.pi step time.before
  rw [jetKernel_model hk0] at jet
  have liftw := lift_word_of_step basis cell sep.pi wind step time.before
  change liftNorm (PhysicalModeAdapter.scaledPoint p b.base hk0) k
    ((lift (profileCoefficients p b.base k b.shear t)).1,
      (b.base • (lift (profileCoefficients p b.base k b.shear t)).2.1,
        b.base • (lift (profileCoefficients p b.base k b.shear t)).2.2)) ≤ _ at liftw
  rw [liftNorm_scaled] at liftw
  refine physicalLayerAt_step basis sep time rows ⟨carryBound_step basis time rows jet,
    crossBound_step basis sep time rows jet, liftw.trans ?_⟩
  have h0 : 0 < b.depth := basis.parameters 0
  have rh := Real.sqrt_pos.2 h0
  have inv : (Real.sqrt b.depth)⁻¹ ≤ r.inverse := by
    rw [inv_le_iff_one_le_mul₀ rh]
    have sq : (1 : ℝ) ^ 2 ≤ (Real.sqrt b.depth * r.inverse) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h0.le, one_pow]
      linarith [rows.inverseRow.2]
    have := (pow_le_pow_iff_left₀ zero_le_one (mul_nonneg rh.le rows.inverseRow.1)
      two_ne_zero).1 sq
    linarith
  have Cp0 : 0 ≤ liftMajorant b w k := by
    have := (Real.sqrt_nonneg _).trans liftw
    unfold liftNative at this
    rcases div_nonneg_iff.1 this with h | h
    · exact h.1
    · linarith [h.2, rh]
  calc liftNative b w k = liftMajorant b w k * (Real.sqrt b.depth)⁻¹ := by
        rw [liftNative, div_eq_mul_inv]
    _ ≤ liftMajorant b w k * r.inverse := mul_le_mul_of_nonneg_left inv Cp0
    _ ≤ pw.lift := rows.liftRow

end Step

end

end Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.K_toL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.K_toL2

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.sub_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.sub_sq_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.stepJet_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.stepJet_sq_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.shear_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.shear_envelope

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.speed_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.speed_envelope

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.speed_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.speed_integral_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.speed_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.speed_moment_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.stepCarry_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.stepCarry_bounds

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.carry_primitive_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.carry_primitive_sq_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.oddFactorial_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.oddFactorial_two

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.oddFactorial_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.oddFactorial_three

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.g0Star_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.g0Star_sq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.stepHalf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.stepHalf_eq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.jetX_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.jetX_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.carryK_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.carryK_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.jetKernel_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.jetKernel_model

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.jet_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.jet_physical

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.stepSpeed_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.stepSpeed_zero

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.hasDerivAt_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.hasDerivAt_upper

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.weight_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.weight_integral

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.weight_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.weight_upper

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.integral_of_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.integral_of_coe

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.lowerCarry_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.lowerCarry_profile

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.physicalCarry_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.physicalCarry_split

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.lowerCarry_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.lowerCarry_bounds

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.lowerCarry_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.lowerCarry_norm_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.mass_le_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.mass_le_cell

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.waveSq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.waveSq_eq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.spread_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.spread_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.carryBound_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.carryBound_step

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.weight_lowerCarry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.weight_lowerCarry

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.crossBound_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.crossBound_step

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.layerRoot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.layerRoot_eq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.jetBound_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.jetBound_model

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.speedBound_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.speedBound_model

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.norm_toL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.norm_toL2

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.norm_toL2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.norm_toL2_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.norm_toL2_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.norm_toL2_add_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.norm_toL2_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.norm_toL2_smul

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.norm_toL2_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.norm_toL2_mono

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.norm_Kstar_toL2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.norm_Kstar_toL2_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.gauss_add_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.gauss_add_sq_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.stepShear_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.stepShear_env

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.shearFirst_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.shearFirst_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.half_pow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.half_pow_eq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.curve_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.curve_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.speedSq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.speedSq_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.shearSq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.shearSq_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.speedSlope_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.speedSlope_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.shearSecond_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.shearSecond_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.verticalImag_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.verticalImag_mass_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.speedSquareSlope_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.speedSquareSlope_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.verticalReal_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.verticalReal_mass_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.sqrt_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.sqrt_norm_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.g0Star_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.g0Star_bounds

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.rootPi_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.rootPi_bounds

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.sqrt_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.sqrt_add_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.two_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.two_G

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.root_pow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.root_pow_two

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.liftZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.liftZero

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.liftTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.liftTwo

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.continuous_liftZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.continuous_liftZero

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.continuous_liftTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.continuous_liftTwo

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.lift_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.lift_constant

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.low_gauss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.low_gauss_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.liftZero_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.liftZero_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.liftTwo_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.liftTwo_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.speedSquareSlope_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.speedSquareSlope_norm

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.lift_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.lift_physical

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.liftBound_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.liftBound_model

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.stepAt_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.stepAt_step

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.physicalLayerAt_step_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants.physicalLayerAt_step_full
