import Navier.Semantics.HybridModel
import Minerva.Order.FirstCrossing
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dissolving grain as a hybrid Petri model

This module gives the exact reference model of one dissolving grain on the periodic ring.
Source: the prescribed sink laws in `docs/dissolving-suspension-contract.adoc`.
`docs/dissolution-reference-model.adoc` states the exact-model and native boundaries.

* Three sink laws have closed forms. `firstOrder` is `s₀ e^{−κt}`. `surfaceSink` is
  `c (a₀ − κₐ t)³`. `diffusionSink` is `c a(t)³` with `a(t)² = a₀² − 2 K t`. Here
  `c = 4π C_s / 3` and `C_s = ρ / M`.
* Each closed form solves its rate law. Each has one first crossing of the threshold.
* `Law` holds one exact grain flow in one kinetic variable: stock, radius, or squared
  radius. The position moves by `v t` plus the closed-form Stokes slip `∫ β a²`.
* `model` is an instance of `MinervaOrder.PetriNet.Hybrid.Model` on the grain subsystem.
  Flow needs `s > s_min`. The extinction guard is `s ≤ s_min`. The reset removes the grain
  and records the residual stock.
* `split` is the Strang reference step with the field. It keeps the total salt exactly.
* `Coupled.model` is the instance with the field. A delay applies `exp(τA)` and adds the
  exact Duhamel deposit along the moving grain path. Every admissible delay and every reset
  keeps `Σ n + s` exactly.

All results use exact real arithmetic. They do not refer to floating evaluation or to the
Rust provider.
-/

namespace Navier.Semantics.Dissolution

open scoped NNReal
open MinervaOrder.PetriNet MinervaOrder.PetriNet.Hybrid

noncomputable section

/-! ## First crossing

The real-time convenience predicate below restricts earlier readings to nonnegative time.
`firstCrossing_iff_minerva` identifies it with Minerva's canonical predicate on `ℝ≥0`. -/

/-- `τ` is the first time in `[0, ∞)` where `g` reaches the threshold `θ`. -/
def FirstCrossing (g : ℝ → ℝ) (θ τ : ℝ) : Prop :=
  0 ≤ τ ∧ g τ ≤ θ ∧ ∀ t, 0 ≤ t → t < τ → θ < g t

/-- The local real-time predicate is the canonical crossing on nonnegative time. -/
theorem firstCrossing_iff_minerva (g : ℝ → ℝ) (θ : ℝ) (τ : ℝ≥0) :
    FirstCrossing g θ τ ↔ Minerva.Order.FirstCrossing (fun t : ℝ≥0 => g t) id θ τ := by
  constructor
  · intro crossing
    exact ⟨crossing.2.1, fun t before => crossing.2.2 t t.property before⟩
  · intro crossing
    exact ⟨τ.property, crossing.1, fun t nonnegative before => crossing.2 ⟨t, nonnegative⟩ before⟩

theorem FirstCrossing.unique {g : ℝ → ℝ} {θ τ σ : ℝ} (first : FirstCrossing g θ τ)
    (second : FirstCrossing g θ σ) : τ = σ := by
  have same := Minerva.Order.FirstCrossing.unique
    ((firstCrossing_iff_minerva g θ ⟨τ, first.1⟩).mp first)
    ((firstCrossing_iff_minerva g θ ⟨σ, second.1⟩).mp second)
  exact congrArg (fun t : ℝ≥0 => (t : ℝ)) same

/-- A first crossing lies in `(0, T]` when `g 0 > θ ≥ g T` and `T ≥ 0`. -/
theorem FirstCrossing.mem_Ioc {g : ℝ → ℝ} {θ τ T : ℝ} (crossing : FirstCrossing g θ τ)
    (horizon : 0 ≤ T) (start : θ < g 0) (finish : g T ≤ θ) : τ ∈ Set.Ioc 0 T := by
  refine ⟨lt_of_le_of_ne crossing.1 fun zero => ?_, le_of_not_gt fun after => ?_⟩
  · exact absurd crossing.2.1 (not_le.mpr (zero ▸ start))
  · exact absurd finish (not_le.mpr (crossing.2.2 T horizon after))

/-- A strictly antitone function on `[0, T]` crosses once. -/
theorem firstCrossing_of_strictAntiOn {g : ℝ → ℝ} {θ T : ℝ} (horizon : 0 ≤ T)
    (continuous : ContinuousOn g (Set.Icc 0 T)) (decreasing : StrictAntiOn g (Set.Icc 0 T))
    (start : θ < g 0) (finish : g T ≤ θ) :
    ∃! τ, FirstCrossing g θ τ := by
  obtain ⟨τ, ⟨lower, upper⟩, value⟩ :=
    intermediate_value_Icc' horizon continuous ⟨finish, start.le⟩
  refine ⟨τ, ⟨lower, value.le, ?_⟩, fun σ crossing => crossing.unique ⟨lower, value.le, ?_⟩⟩ <;>
  · intro t nonnegative before
    rw [← value]
    exact decreasing ⟨nonnegative, (before.trans_le upper).le⟩ ⟨lower, upper⟩ before

/-- A strictly antitone function that meets the threshold at `τ ≥ 0` crosses first at `τ`. -/
theorem firstCrossing_of_strictAnti {g : ℝ → ℝ} {θ τ : ℝ} (decreasing : StrictAnti g)
    (nonnegative : 0 ≤ τ) (value : g τ = θ) : FirstCrossing g θ τ :=
  ⟨nonnegative, value.le, fun _ _ before => value ▸ decreasing before⟩

theorem FirstCrossing.le_iff {g : ℝ → ℝ} {θ τ : ℝ} (decreasing : StrictAnti g)
    (crossing : FirstCrossing g θ τ) {t : ℝ} (nonnegative : 0 ≤ t) : g t ≤ θ ↔ τ ≤ t := by
  constructor
  · intro below
    by_contra before
    exact absurd below (not_le.mpr (crossing.2.2 t nonnegative (lt_of_not_ge before)))
  · intro after
    exact (decreasing.antitone after).trans crossing.2.1

/-! ## First-order sink: `ds/dt = −κ s` -/

/-- The first-order stock `s(t) = s₀ e^{−κt}`. -/
def firstOrder (s0 κ t : ℝ) : ℝ := s0 * Real.exp (-(κ * t))

/-- The first-order extinction time `t* = ln(s₀ / s_min) / κ`. -/
def firstOrderExtinction (s0 sMin κ : ℝ) : ℝ := Real.log (s0 / sMin) / κ

theorem firstOrder_hasDerivAt (s0 κ t : ℝ) :
    HasDerivAt (firstOrder s0 κ) (-κ * firstOrder s0 κ t) t := by
  have chain := (((hasDerivAt_id t).const_mul κ).neg.exp).const_mul s0
  exact chain.congr_deriv (by simp only [firstOrder, Pi.neg_apply, id]; ring)

theorem firstOrder_zero (s0 κ : ℝ) : firstOrder s0 κ 0 = s0 := by
  simp [firstOrder]

theorem firstOrder_add (s0 κ u v : ℝ) :
    firstOrder s0 κ (u + v) = firstOrder (firstOrder s0 κ u) κ v := by
  simp only [firstOrder, mul_add, neg_add, Real.exp_add]
  ring

theorem firstOrder_strictAnti {s0 κ : ℝ} (stock : 0 < s0) (rate : 0 < κ) :
    StrictAnti (firstOrder s0 κ) := by
  intro t u before
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) stock

theorem firstOrder_antitone {s0 κ : ℝ} (stock : 0 ≤ s0) (rate : 0 ≤ κ) :
    Antitone (firstOrder s0 κ) := by
  intro t u before
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) stock

theorem firstOrder_pos {s0 : ℝ} (κ t : ℝ) (stock : 0 < s0) : 0 < firstOrder s0 κ t :=
  mul_pos stock (Real.exp_pos _)

theorem firstOrderExtinction_pos {s0 sMin κ : ℝ} (residual : 0 < sMin) (above : sMin < s0)
    (rate : 0 < κ) : 0 < firstOrderExtinction s0 sMin κ :=
  div_pos (Real.log_pos ((one_lt_div residual).mpr above)) rate

theorem firstOrder_extinction {s0 sMin κ : ℝ} (stock : 0 < s0) (residual : 0 < sMin)
    (rate : κ ≠ 0) : firstOrder s0 κ (firstOrderExtinction s0 sMin κ) = sMin := by
  have cancel : κ * (Real.log (s0 / sMin) / κ) = Real.log (s0 / sMin) := by
    field_simp
  rw [firstOrder, firstOrderExtinction, cancel, Real.exp_neg, Real.exp_log (div_pos stock residual)]
  field_simp

theorem firstOrder_before_extinction {s0 sMin κ : ℝ} (stock : 0 < s0) (residual : 0 < sMin)
    (rate : 0 < κ) (t : ℝ) (before : t < firstOrderExtinction s0 sMin κ) :
    sMin < firstOrder s0 κ t := by
  have value := firstOrder_extinction stock residual rate.ne'
  exact value ▸ firstOrder_strictAnti stock rate before

/-- `t* = ln(s₀ / s_min) / κ` is the first crossing of `s_min`. -/
theorem firstOrder_firstCrossing {s0 sMin κ : ℝ} (residual : 0 < sMin) (above : sMin < s0)
    (rate : 0 < κ) : FirstCrossing (firstOrder s0 κ) sMin (firstOrderExtinction s0 sMin κ) :=
  firstCrossing_of_strictAnti (firstOrder_strictAnti (residual.trans above) rate)
    (firstOrderExtinction_pos residual above rate).le
    (firstOrder_extinction (residual.trans above) residual rate.ne')

/-! ## Surface sink: `ds/dt = −4π k a²` -/

/-- The shrinking-sphere radius `a(t) = a₀ − κₐ t`. -/
def surfaceRadius (a0 κa t : ℝ) : ℝ := a0 - κa * t

/-- The shrinking-sphere stock `s(t) = c (a₀ − κₐ t)³`. -/
def surfaceSink (c a0 κa t : ℝ) : ℝ := c * surfaceRadius a0 κa t ^ 3

/-- The surface extinction time `t* = (a₀ − a_min) / κₐ`. -/
def surfaceExtinction (a0 aMin κa : ℝ) : ℝ := (a0 - aMin) / κa

theorem surfaceRadius_hasDerivAt (a0 κa t : ℝ) :
    HasDerivAt (surfaceRadius a0 κa) (-κa) t := by
  exact (((hasDerivAt_id t).const_mul κa).const_sub a0).congr_deriv (by ring)

theorem surfaceSink_hasDerivAt (c a0 κa t : ℝ) :
    HasDerivAt (surfaceSink c a0 κa) (-(3 * c * κa) * surfaceRadius a0 κa t ^ 2) t := by
  exact (((surfaceRadius_hasDerivAt a0 κa t).pow 3).const_mul c).congr_deriv (by norm_num; ring)

/-- With `c = 4π C_s / 3` and `κₐ = k / C_s`, the stock loss is the surface flux `4π k a²`. -/
theorem surfaceSink_rate {molarDensity : ℝ} (positive : molarDensity ≠ 0) (flux a0 t : ℝ) :
    HasDerivAt (surfaceSink (4 * Real.pi * molarDensity / 3) a0 (flux / molarDensity))
      (-(4 * Real.pi * flux * surfaceRadius a0 (flux / molarDensity) t ^ 2)) t := by
  refine (surfaceSink_hasDerivAt (4 * Real.pi * molarDensity / 3) a0 (flux / molarDensity) t
    ).congr_deriv ?_
  field_simp

theorem surfaceRadius_add (a0 κa u v : ℝ) :
    surfaceRadius a0 κa (u + v) = surfaceRadius (surfaceRadius a0 κa u) κa v := by
  simp only [surfaceRadius]
  ring

theorem surfaceRadius_strictAnti {κa : ℝ} (a0 : ℝ) (rate : 0 < κa) :
    StrictAnti (surfaceRadius a0 κa) := by
  intro t u before
  simp only [surfaceRadius]
  nlinarith

theorem surfaceSink_strictAnti {c κa : ℝ} (a0 : ℝ) (shape : 0 < c) (rate : 0 < κa) :
    StrictAnti (surfaceSink c a0 κa) := by
  intro t u before
  exact mul_lt_mul_of_pos_left
    (Odd.strictMono_pow (by decide) (surfaceRadius_strictAnti a0 rate before)) shape

theorem surfaceSink_antitone {c κa : ℝ} (a0 : ℝ) (shape : 0 ≤ c) (rate : 0 ≤ κa) :
    Antitone (surfaceSink c a0 κa) := by
  intro t u before
  have radius : surfaceRadius a0 κa u ≤ surfaceRadius a0 κa t := by
    simp only [surfaceRadius]
    nlinarith
  exact mul_le_mul_of_nonneg_left ((Odd.strictMono_pow (by decide)).monotone radius) shape

/-- The stock stays positive before the full dissolution time `a₀ / κₐ`. -/
theorem surfaceSink_pos {c a0 κa t : ℝ} (shape : 0 < c) (rate : 0 < κa)
    (before : t < a0 / κa) : 0 < surfaceSink c a0 κa t := by
  have radius : 0 < surfaceRadius a0 κa t := by
    have scaled : κa * t < a0 := by
      have := mul_lt_mul_of_pos_left before rate
      rwa [mul_div_cancel₀ _ rate.ne'] at this
    simp only [surfaceRadius]
    linarith
  exact mul_pos shape (pow_pos radius 3)

theorem surfaceExtinction_pos {a0 aMin κa : ℝ} (above : aMin < a0) (rate : 0 < κa) :
    0 < surfaceExtinction a0 aMin κa :=
  div_pos (sub_pos.mpr above) rate

theorem surfaceRadius_extinction {κa : ℝ} (a0 aMin : ℝ) (rate : κa ≠ 0) :
    surfaceRadius a0 κa (surfaceExtinction a0 aMin κa) = aMin := by
  simp only [surfaceRadius, surfaceExtinction]
  field_simp
  ring

theorem surfaceSink_extinction {κa : ℝ} (c a0 aMin : ℝ) (rate : κa ≠ 0) :
    surfaceSink c a0 κa (surfaceExtinction a0 aMin κa) = c * aMin ^ 3 := by
  rw [surfaceSink, surfaceRadius_extinction a0 aMin rate]

theorem surfaceSink_before_extinction {c κa : ℝ} (a0 aMin : ℝ) (shape : 0 < c) (rate : 0 < κa)
    (t : ℝ) (before : t < surfaceExtinction a0 aMin κa) :
    c * aMin ^ 3 < surfaceSink c a0 κa t := by
  have value := surfaceSink_extinction c a0 aMin rate.ne'
  exact value ▸ surfaceSink_strictAnti a0 shape rate before

/-- `t* = (a₀ − a_min) / κₐ` is the first crossing of `s_min = c a_min³`. -/
theorem surfaceSink_firstCrossing {c a0 aMin κa : ℝ} (shape : 0 < c) (above : aMin < a0)
    (rate : 0 < κa) :
    FirstCrossing (surfaceSink c a0 κa) (c * aMin ^ 3) (surfaceExtinction a0 aMin κa) :=
  firstCrossing_of_strictAnti (surfaceSink_strictAnti a0 shape rate)
    (surfaceExtinction_pos above rate).le (surfaceSink_extinction c a0 aMin rate.ne')

/-! ## Diffusion sink: `ds/dt = −4π D c_sat a` -/

/-- The squared radius `a(t)² = a₀² − 2 K t`. The argument `q0` is `a₀²`. -/
def diffusionSquare (q0 K t : ℝ) : ℝ := q0 - 2 * K * t

/-- The diffusion-limited radius `a(t) = √(a₀² − 2 K t)`. -/
def diffusionRadius (q0 K t : ℝ) : ℝ := Real.sqrt (diffusionSquare q0 K t)

/-- The diffusion-limited stock `s(t) = c a(t)³`. -/
def diffusionSink (c q0 K t : ℝ) : ℝ := c * diffusionRadius q0 K t ^ 3

/-- The diffusion extinction time `t* = (a₀² − a_min²) / (2 K)`. -/
def diffusionExtinction (q0 aMin K : ℝ) : ℝ := (q0 - aMin ^ 2) / (2 * K)

theorem diffusionSquare_hasDerivAt (q0 K t : ℝ) :
    HasDerivAt (diffusionSquare q0 K) (-(2 * K)) t := by
  exact (((hasDerivAt_id t).const_mul (2 * K)).const_sub q0).congr_deriv (by ring)

theorem diffusionRadius_hasDerivAt {q0 K t : ℝ} (positive : 0 < diffusionSquare q0 K t) :
    HasDerivAt (diffusionRadius q0 K) (-K / diffusionRadius q0 K t) t := by
  refine ((diffusionSquare_hasDerivAt q0 K t).sqrt positive.ne').congr_deriv ?_
  have root : 0 < Real.sqrt (diffusionSquare q0 K t) := Real.sqrt_pos.mpr positive
  simp only [diffusionRadius]
  field_simp

theorem diffusionSink_hasDerivAt {q0 K t : ℝ} (c : ℝ) (positive : 0 < diffusionSquare q0 K t) :
    HasDerivAt (diffusionSink c q0 K) (-(3 * c * K) * diffusionRadius q0 K t) t := by
  refine (((diffusionRadius_hasDerivAt positive).pow 3).const_mul c).congr_deriv ?_
  have root : 0 < diffusionRadius q0 K t := Real.sqrt_pos.mpr positive
  norm_num
  field_simp

/-- With `c = 4π C_s / 3` and `K = D c_sat / C_s`, the stock loss is `4π D c_sat a`. -/
theorem diffusionSink_rate {molarDensity q0 t : ℝ} (positive : molarDensity ≠ 0)
    (diffusivity saturation : ℝ)
    (inside : 0 < diffusionSquare q0 (diffusivity * saturation / molarDensity) t) :
    HasDerivAt (diffusionSink (4 * Real.pi * molarDensity / 3) q0
        (diffusivity * saturation / molarDensity))
      (-(4 * Real.pi * diffusivity * saturation *
        diffusionRadius q0 (diffusivity * saturation / molarDensity) t)) t := by
  refine (diffusionSink_hasDerivAt (4 * Real.pi * molarDensity / 3) inside).congr_deriv ?_
  field_simp

theorem diffusionSquare_add (q0 K u v : ℝ) :
    diffusionSquare q0 K (u + v) = diffusionSquare (diffusionSquare q0 K u) K v := by
  simp only [diffusionSquare]
  ring

theorem diffusionSquare_strictAnti {K : ℝ} (q0 : ℝ) (rate : 0 < K) :
    StrictAnti (diffusionSquare q0 K) := by
  intro t u before
  simp only [diffusionSquare]
  nlinarith

theorem diffusionSink_antitone {c K : ℝ} (q0 : ℝ) (shape : 0 ≤ c) (rate : 0 ≤ K) :
    Antitone (diffusionSink c q0 K) := by
  intro t u before
  have square : diffusionSquare q0 K u ≤ diffusionSquare q0 K t := by
    simp only [diffusionSquare]
    nlinarith
  exact mul_le_mul_of_nonneg_left
    ((Odd.strictMono_pow (by decide)).monotone (Real.sqrt_le_sqrt square)) shape

theorem diffusionExtinction_pos {q0 aMin K : ℝ} (above : aMin ^ 2 < q0) (rate : 0 < K) :
    0 < diffusionExtinction q0 aMin K :=
  div_pos (sub_pos.mpr above) (by linarith)

theorem diffusionSquare_extinction {K : ℝ} (q0 aMin : ℝ) (rate : K ≠ 0) :
    diffusionSquare q0 K (diffusionExtinction q0 aMin K) = aMin ^ 2 := by
  simp only [diffusionSquare, diffusionExtinction]
  field_simp
  ring

theorem diffusionSink_extinction {K aMin : ℝ} (c q0 : ℝ) (radius : 0 ≤ aMin) (rate : K ≠ 0) :
    diffusionSink c q0 K (diffusionExtinction q0 aMin K) = c * aMin ^ 3 := by
  rw [diffusionSink, diffusionRadius, diffusionSquare_extinction q0 aMin rate,
    Real.sqrt_sq radius]

theorem diffusionSink_before_extinction {c K aMin : ℝ} (q0 : ℝ) (shape : 0 < c)
    (radius : 0 ≤ aMin) (rate : 0 < K) (t : ℝ) (before : t < diffusionExtinction q0 aMin K) :
    c * aMin ^ 3 < diffusionSink c q0 K t := by
  have square : aMin ^ 2 < diffusionSquare q0 K t :=
    diffusionSquare_extinction q0 aMin rate.ne' ▸ diffusionSquare_strictAnti q0 rate before
  have root : aMin < diffusionRadius q0 K t := by
    have := Real.sqrt_lt_sqrt (sq_nonneg aMin) square
    rwa [Real.sqrt_sq radius] at this
  exact mul_lt_mul_of_pos_left (Odd.strictMono_pow (by decide) root) shape

/-- `t* = (a₀² − a_min²) / (2 K)` is the first crossing of `s_min = c a_min³`. -/
theorem diffusionSink_firstCrossing {c q0 K aMin : ℝ} (shape : 0 < c) (radius : 0 ≤ aMin)
    (above : aMin ^ 2 < q0) (rate : 0 < K) :
    FirstCrossing (diffusionSink c q0 K) (c * aMin ^ 3) (diffusionExtinction q0 aMin K) :=
  ⟨(diffusionExtinction_pos above rate).le,
    (diffusionSink_extinction c q0 radius rate.ne').le,
    fun t _ before => diffusionSink_before_extinction q0 shape radius rate t before⟩

/-! ## Slip displacement: `dx/dt = v + β a²`

Each `…Slip` is `∫₀ᵗ β a(σ)² dσ` in closed form (design A.8). -/

/-- The first-order radius `a(t) = a₀ e^{−κt/3}`. Its stock `c a³` is `firstOrder (c a₀³) κ`. -/
def firstOrderRadius (a0 κ t : ℝ) : ℝ := a0 * Real.exp (-(κ * t / 3))

/-- The first-order slip `β a₀² (3 / (2κ)) (1 − e^{−2κt/3})`. -/
def firstOrderSlip (β a0 κ t : ℝ) : ℝ :=
  β * a0 ^ 2 * (3 / (2 * κ)) * (1 - Real.exp (-(2 * κ * t / 3)))

/-- The surface-sink slip `β (a₀² t − a₀ κₐ t² + κₐ² t³ / 3)`. -/
def surfaceSlip (β a0 κa t : ℝ) : ℝ := β * (a0 ^ 2 * t - a0 * κa * t ^ 2 + κa ^ 2 * t ^ 3 / 3)

/-- The diffusion-sink slip `β (a₀² t − K t²)`. The argument `q0` is `a₀²`. -/
def diffusionSlip (β q0 K t : ℝ) : ℝ := β * (q0 * t - K * t ^ 2)

theorem exp_third_cube (x : ℝ) : Real.exp (-(x / 3)) ^ 3 = Real.exp (-x) := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem exp_third_square (x : ℝ) : Real.exp (-(x / 3)) ^ 2 = Real.exp (-(2 * x / 3)) := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem firstOrderRadius_stock (c a0 κ t : ℝ) :
    c * firstOrderRadius a0 κ t ^ 3 = firstOrder (c * a0 ^ 3) κ t := by
  rw [firstOrderRadius, firstOrder, mul_pow, exp_third_cube]
  ring

theorem firstOrderRadius_add (a0 κ u v : ℝ) :
    firstOrderRadius a0 κ (u + v) = firstOrderRadius (firstOrderRadius a0 κ u) κ v := by
  simp only [firstOrderRadius, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem firstOrderRadius_strictAnti {a0 κ : ℝ} (radius : 0 < a0) (rate : 0 < κ) :
    StrictAnti (firstOrderRadius a0 κ) := by
  intro t u before
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) radius

theorem firstOrderSlip_hasDerivAt {κ : ℝ} (β a0 t : ℝ) (rate : κ ≠ 0) :
    HasDerivAt (firstOrderSlip β a0 κ) (β * firstOrderRadius a0 κ t ^ 2) t := by
  have inner := (((hasDerivAt_id t).const_mul (2 * κ)).div_const 3).neg.exp
  refine ((inner.const_sub 1).const_mul (β * a0 ^ 2 * (3 / (2 * κ)))).congr_deriv ?_
  simp only [firstOrderRadius, mul_pow, exp_third_square, Pi.neg_apply, id]
  field_simp

theorem firstOrderSlip_add (β a0 κ u v : ℝ) :
    firstOrderSlip β a0 κ (u + v) =
      firstOrderSlip β a0 κ u + firstOrderSlip β (firstOrderRadius a0 κ u) κ v := by
  have square : Real.exp (-(κ * u / 3)) ^ 2 = Real.exp (-(2 * κ * u / 3)) := by
    rw [exp_third_square]
    congr 1
    ring
  have split : Real.exp (-(2 * κ * (u + v) / 3)) =
      Real.exp (-(2 * κ * u / 3)) * Real.exp (-(2 * κ * v / 3)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [firstOrderSlip, firstOrderRadius, mul_pow]
  rw [square, split]
  ring

theorem surfaceSlip_hasDerivAt (β a0 κa t : ℝ) :
    HasDerivAt (surfaceSlip β a0 κa) (β * surfaceRadius a0 κa t ^ 2) t := by
  have first := (hasDerivAt_id t).const_mul (a0 ^ 2)
  have second := (hasDerivAt_pow 2 t).const_mul (a0 * κa)
  have third := ((hasDerivAt_pow 3 t).const_mul (κa ^ 2)).div_const 3
  refine (((first.sub second).add third).const_mul β).congr_deriv ?_
  simp only [surfaceRadius, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  ring

theorem surfaceSlip_add (β a0 κa u v : ℝ) :
    surfaceSlip β a0 κa (u + v) =
      surfaceSlip β a0 κa u + surfaceSlip β (surfaceRadius a0 κa u) κa v := by
  simp only [surfaceSlip, surfaceRadius]
  ring

/-- The surface-sink first integral: the slip is `β (a₀³ − a³) / (3 κₐ)`, so it is
`β (s₀ − s) / (4π k)` with `s = (4π C_s / 3) a³` and `κₐ = k / C_s`. -/
theorem surfaceSlip_eq {κa : ℝ} (β a0 t : ℝ) (rate : κa ≠ 0) :
    surfaceSlip β a0 κa t = β * (a0 ^ 3 - surfaceRadius a0 κa t ^ 3) / (3 * κa) := by
  simp only [surfaceSlip, surfaceRadius]
  field_simp
  ring

theorem diffusionSlip_hasDerivAt (β q0 K t : ℝ) :
    HasDerivAt (diffusionSlip β q0 K) (β * diffusionSquare q0 K t) t := by
  have first := (hasDerivAt_id t).const_mul q0
  have second := (hasDerivAt_pow 2 t).const_mul K
  refine ((first.sub second).const_mul β).congr_deriv ?_
  simp only [diffusionSquare, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  ring

/-- Before full dissolution, the slip rate is `β a²`. -/
theorem diffusionRadius_sq {q0 K t : ℝ} (inside : 0 ≤ diffusionSquare q0 K t) :
    diffusionRadius q0 K t ^ 2 = diffusionSquare q0 K t :=
  Real.sq_sqrt inside

theorem diffusionSlip_add (β q0 K u v : ℝ) :
    diffusionSlip β q0 K (u + v) =
      diffusionSlip β q0 K u + diffusionSlip β (diffusionSquare q0 K u) K v := by
  simp only [diffusionSlip, diffusionSquare]
  ring

/-! ## Oracle configuration O (design A.8)

`C_s = 3 / (4π)`, so `c = 1` and `s = a³`. `a₀ = 1`, `a_min = 1/5`, `x₀ = 1/10`, `v = 1/20`,
`β = 3/100`. Each law has `t* = 8`. -/

theorem oracle_firstOrder_extinction :
    firstOrderExtinction 1 (1 / 125) (3 * Real.log 5 / 8) = 8 := by
  have five : Real.log 5 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [firstOrderExtinction, show (1 : ℝ) / (1 / 125) = 5 ^ 3 by norm_num, Real.log_pow]
  field_simp
  norm_num

theorem exp_log_five (n : ℕ) : Real.exp (n * Real.log 5) = 5 ^ n := by
  rw [← Real.log_pow, Real.exp_log (by positivity)]

theorem oracle_firstOrder_stock : firstOrder 1 (3 * Real.log 5 / 8) 4 ^ 2 = 1 / 125 := by
  rw [firstOrder, one_mul, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(3 * Real.log 5 / 8 * 4) =
    -(((3 : ℕ) : ℝ) * Real.log 5) by push_cast; ring, Real.exp_neg, exp_log_five]
  norm_num

theorem oracle_firstOrder_position :
    1 / 10 + 1 / 20 * 8 + firstOrderSlip (3 / 100) 1 (3 * Real.log 5 / 8) 8 =
      1 / 2 + 72 / (625 * Real.log 5) := by
  have five : Real.log 5 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have decay : Real.exp (-(2 * (3 * Real.log 5 / 8) * 8 / 3)) = 1 / 25 := by
    rw [show -(2 * (3 * Real.log 5 / 8) * 8 / 3) = -(((2 : ℕ) : ℝ) * Real.log 5) by
      push_cast; ring, Real.exp_neg, exp_log_five]
    norm_num
  rw [firstOrderSlip, decay]
  field_simp
  ring

theorem oracle_surface_extinction : surfaceExtinction 1 (1 / 5) (1 / 10) = 8 := by
  norm_num [surfaceExtinction]

theorem oracle_surface_stock : surfaceSink 1 1 (1 / 10) 4 = 216 / 1000 := by
  norm_num [surfaceSink, surfaceRadius]

theorem oracle_surface_position :
    1 / 10 + 1 / 20 * 8 + surfaceSlip (3 / 100) 1 (1 / 10) 8 = 5992 / 10000 := by
  norm_num [surfaceSlip]

theorem oracle_diffusion_extinction : diffusionExtinction 1 (1 / 5) (3 / 50) = 8 := by
  norm_num [diffusionExtinction]

theorem oracle_diffusion_square : diffusionSquare 1 (3 / 50) 4 = 52 / 100 := by
  norm_num [diffusionSquare]

theorem oracle_diffusion_position :
    1 / 10 + 1 / 20 * 8 + diffusionSlip (3 / 100) 1 (3 / 50) 8 = 6248 / 10000 := by
  norm_num [diffusionSlip]

/-! ## Exact grain laws -/

/-- One exact grain flow in one kinetic variable `y`: stock, radius, or squared radius.
`level y t` is the value after time `t`. `slip y t` is the slip displacement. `stock y` is the
salt amount. The threshold is the extinction level. `extinction y` is the remaining time to
it. -/
structure Law where
  level : ℝ → ℝ → ℝ
  slip : ℝ → ℝ → ℝ
  stock : ℝ → ℝ
  threshold : ℝ
  extinction : ℝ → ℝ
  level_zero : ∀ y, level y 0 = y
  level_add : ∀ y u v, level y (u + v) = level (level y u) v
  slip_zero : ∀ y, slip y 0 = 0
  slip_add : ∀ y u v, slip y (u + v) = slip y u + slip (level y u) v
  strictAnti : ∀ y, threshold ≤ y → StrictAnti (level y)
  extinction_nonneg : ∀ y, threshold ≤ y → 0 ≤ extinction y
  level_extinction : ∀ y, threshold ≤ y → level y (extinction y) = threshold
  stock_mono : Monotone stock

namespace Law

variable (law : Law)

/-- The extinction time is the first crossing of the threshold. -/
theorem firstCrossing {y : ℝ} (valid : law.threshold ≤ y) :
    FirstCrossing (law.level y) law.threshold (law.extinction y) :=
  firstCrossing_of_strictAnti (law.strictAnti y valid) (law.extinction_nonneg y valid)
    (law.level_extinction y valid)

theorem threshold_le_iff {y t : ℝ} (valid : law.threshold ≤ y) :
    law.threshold ≤ law.level y t ↔ t ≤ law.extinction y := by
  rw [← law.level_extinction y valid]
  exact (law.strictAnti y valid).le_iff_ge

theorem threshold_lt_iff {y t : ℝ} (valid : law.threshold ≤ y) :
    law.threshold < law.level y t ↔ t < law.extinction y := by
  rw [← law.level_extinction y valid]
  exact (law.strictAnti y valid).lt_iff_gt

/-- A grain already at the threshold has zero remaining extinction time. -/
theorem extinction_threshold : law.extinction law.threshold = 0 := by
  apply (law.strictAnti law.threshold le_rfl).injective
  rw [law.level_extinction _ le_rfl, law.level_zero]

theorem level_le {y t : ℝ} (valid : law.threshold ≤ y) (nonnegative : 0 ≤ t) :
    law.level y t ≤ y := by
  simpa only [law.level_zero] using (law.strictAnti y valid).antitone nonnegative

end Law

/-- Grain material: stock `c a³` with `c = 4π C_s / 3`, slip speed `β a²` with
`β = 2 (ρ_s − ρ_f) g / (9 η)`, and extinction radius `a_min > 0`. -/
structure Material where
  shape : ℝ
  slip : ℝ
  radiusMin : ℝ
  shape_pos : 0 < shape
  radiusMin_pos : 0 < radiusMin

/-- The residual stock `s_min = c a_min³`. -/
def Material.stockMin (p : Material) : ℝ := p.shape * p.radiusMin ^ 3

theorem Material.cube_mono (p : Material) : Monotone fun a : ℝ => p.shape * a ^ 3 :=
  fun _ _ below => mul_le_mul_of_nonneg_left
    ((Odd.strictMono_pow (by decide)).monotone below) p.shape_pos.le

theorem Material.cube_injective (p : Material) : Function.Injective fun a : ℝ => p.shape * a ^ 3 :=
  fun _ _ same => (Odd.strictMono_pow (R := ℝ) (by decide)).injective
    (mul_left_cancel₀ p.shape_pos.ne' same)

/-- First order in the radius variable: `a(t) = a₀ e^{−κt/3}`, so `s(t) = s₀ e^{−κt}`. -/
def firstOrderLaw (p : Material) {κ : ℝ} (rate : 0 < κ) : Law where
  level a t := firstOrderRadius a κ t
  slip a t := firstOrderSlip p.slip a κ t
  stock a := p.shape * a ^ 3
  threshold := p.radiusMin
  extinction a := firstOrderExtinction (p.shape * a ^ 3) p.stockMin κ
  level_zero a := by simp [firstOrderRadius]
  level_add a u v := firstOrderRadius_add a κ u v
  slip_zero a := by simp [firstOrderSlip]
  slip_add a u v := firstOrderSlip_add p.slip a κ u v
  strictAnti a valid := firstOrderRadius_strictAnti (p.radiusMin_pos.trans_le valid) rate
  extinction_nonneg a valid := by
    have below : p.stockMin ≤ p.shape * a ^ 3 := p.cube_mono valid
    have positive : 0 < p.stockMin := mul_pos p.shape_pos (pow_pos p.radiusMin_pos 3)
    exact div_nonneg (Real.log_nonneg ((one_le_div positive).mpr below)) rate.le
  level_extinction a valid := by
    have positive : 0 < p.stockMin := mul_pos p.shape_pos (pow_pos p.radiusMin_pos 3)
    have stock : 0 < p.shape * a ^ 3 :=
      mul_pos p.shape_pos (pow_pos (p.radiusMin_pos.trans_le valid) 3)
    apply p.cube_injective
    change p.shape * firstOrderRadius a κ _ ^ 3 = p.shape * p.radiusMin ^ 3
    rw [firstOrderRadius_stock, firstOrder_extinction stock positive rate.ne']
    rfl
  stock_mono := p.cube_mono

/-- The stock of `firstOrderLaw` is `firstOrder`. -/
theorem firstOrderLaw_stock (p : Material) {κ : ℝ} (rate : 0 < κ) (a t : ℝ) :
    (firstOrderLaw p rate).stock ((firstOrderLaw p rate).level a t) =
      firstOrder (p.shape * a ^ 3) κ t :=
  firstOrderRadius_stock p.shape a κ t

/-- The shrinking sphere in the radius variable. -/
def surfaceLaw (p : Material) {κa : ℝ} (rate : 0 < κa) : Law where
  level a t := surfaceRadius a κa t
  slip a t := surfaceSlip p.slip a κa t
  stock a := p.shape * a ^ 3
  threshold := p.radiusMin
  extinction a := surfaceExtinction a p.radiusMin κa
  level_zero a := by simp [surfaceRadius]
  level_add a u v := surfaceRadius_add a κa u v
  slip_zero a := by simp [surfaceSlip]
  slip_add a u v := surfaceSlip_add p.slip a κa u v
  strictAnti a _ := surfaceRadius_strictAnti a rate
  extinction_nonneg a valid := div_nonneg (sub_nonneg.mpr valid) rate.le
  level_extinction a _ := surfaceRadius_extinction a p.radiusMin rate.ne'
  stock_mono := p.cube_mono

theorem surfaceLaw_stock (p : Material) {κa : ℝ} (rate : 0 < κa) (a t : ℝ) :
    (surfaceLaw p rate).stock ((surfaceLaw p rate).level a t) = surfaceSink p.shape a κa t :=
  rfl

/-- The diffusion sink in the squared-radius variable. -/
def diffusionLaw (p : Material) {K : ℝ} (rate : 0 < K) : Law where
  level q t := diffusionSquare q K t
  slip q t := diffusionSlip p.slip q K t
  stock q := p.shape * Real.sqrt q ^ 3
  threshold := p.radiusMin ^ 2
  extinction q := diffusionExtinction q p.radiusMin K
  level_zero q := by simp [diffusionSquare]
  level_add q u v := diffusionSquare_add q K u v
  slip_zero q := by simp [diffusionSlip]
  slip_add q u v := diffusionSlip_add p.slip q K u v
  strictAnti q _ := diffusionSquare_strictAnti q rate
  extinction_nonneg q valid := div_nonneg (sub_nonneg.mpr valid) (by linarith)
  level_extinction q _ := diffusionSquare_extinction q p.radiusMin rate.ne'
  stock_mono _ _ below := p.cube_mono (Real.sqrt_le_sqrt below)

theorem diffusionLaw_stock (p : Material) {K : ℝ} (rate : 0 < K) (q t : ℝ) :
    (diffusionLaw p rate).stock ((diffusionLaw p rate).level q t) = diffusionSink p.shape q K t :=
  rfl

/-- Each law moves exactly `s_min = c a_min³` at the threshold. -/
theorem firstOrderLaw_stock_threshold (p : Material) {κ : ℝ} (rate : 0 < κ) :
    (firstOrderLaw p rate).stock (firstOrderLaw p rate).threshold = p.stockMin := rfl

theorem surfaceLaw_stock_threshold (p : Material) {κa : ℝ} (rate : 0 < κa) :
    (surfaceLaw p rate).stock (surfaceLaw p rate).threshold = p.stockMin := rfl

theorem diffusionLaw_stock_threshold (p : Material) {K : ℝ} (rate : 0 < K) :
    (diffusionLaw p rate).stock (diffusionLaw p rate).threshold = p.stockMin := by
  change p.shape * Real.sqrt (p.radiusMin ^ 2) ^ 3 = p.shape * p.radiusMin ^ 3
  rw [Real.sqrt_sq p.radiusMin_pos.le]

/-! ## Grain subsystem -/

/-- A grain: a position on the ring of length `L` and the kinetic variable of its law. -/
structure Grain (L : ℝ) where
  position : AddCircle L
  level : ℝ

/-- The grain subsystem. `dissolved` is the salt given to the field during delays. `residual`
is the salt given to the field at extinction. -/
structure GrainState (L : ℝ) where
  grain : Option (Grain L)
  dissolved : ℝ
  residual : ℝ
  clock : ℝ≥0

section GrainModel

variable {L : ℝ} (law : Law) (velocity : ℝ)

/-- The exact grain flow: `y' = level y τ` and `x' = x + v τ + slip y τ` modulo `L`. -/
def move (duration : ℝ≥0) (grain : Grain L) : Grain L where
  position := grain.position +
    (((velocity * duration + law.slip grain.level duration : ℝ)) : AddCircle L)
  level := law.level grain.level duration

/-- The stock of an optional grain. It is zero without a grain. -/
def held : Option (Grain L) → ℝ
  | some grain => law.stock grain.level
  | none => 0

/-- The exact delay. The stock loss goes to `dissolved`. -/
def advance (duration : ℝ≥0) (x : GrainState L) : GrainState L where
  grain := x.grain.map (move law velocity duration)
  dissolved := x.dissolved +
    (held law x.grain - held law (x.grain.map (move law velocity duration)))
  residual := x.residual
  clock := x.clock + duration

/-- Total salt: dissolved salt, residual transfers, and the grain stock. -/
def total (x : GrainState L) : ℝ := x.dissolved + x.residual + held law x.grain

/-- Admissibility: a present grain has kinetic level at least the threshold.
The three material laws then have stock at least `s_min`. -/
def Valid (x : GrainState L) : Prop := ∀ grain, x.grain = some grain → law.threshold ≤ grain.level

/-- Permission to flow: a present grain has kinetic level strictly above the threshold. -/
def Dissolving (x : GrainState L) : Prop :=
  ∀ grain, x.grain = some grain → law.threshold < grain.level

/-- The extinction guard: a present grain has kinetic level at or below the threshold. -/
def Extinct (x : GrainState L) : Prop := ∃ grain, x.grain = some grain ∧ grain.level ≤ law.threshold

/-- The extinction reset: remove the grain and record its stock as residual. -/
def extinguish (x : GrainState L) (grain : Grain L) : GrainState L where
  grain := none
  dissolved := x.dissolved
  residual := x.residual + law.stock grain.level
  clock := x.clock

theorem move_zero (grain : Grain L) : move law velocity 0 grain = grain := by
  simp [move, law.level_zero, law.slip_zero]

theorem move_add (u v : ℝ≥0) (grain : Grain L) :
    move law velocity (u + v) grain = move law velocity v (move law velocity u grain) := by
  simp only [move, NNReal.coe_add, law.level_add, law.slip_add, add_assoc, Grain.mk.injEq,
    and_true]
  rw [← AddCircle.coe_add]
  congr 2
  ring

theorem advance_zero (x : GrainState L) : advance law velocity 0 x = x := by
  have grain : x.grain.map (move law velocity 0) = x.grain := by
    cases x.grain <;> simp [move_zero]
  simp [advance, grain]

theorem advance_add (u v : ℝ≥0) (x : GrainState L) :
    advance law velocity (u + v) x = advance law velocity v (advance law velocity u x) := by
  have grain : x.grain.map (move law velocity (u + v)) =
      (x.grain.map (move law velocity u)).map (move law velocity v) := by
    cases x.grain <;> simp [move_add]
  simp only [advance, grain, GrainState.mk.injEq, true_and, add_assoc, and_true]
  ring

/-- The grain-subsystem instance. The net is the one-token net of `HybridModel`. -/
def model (L : ℝ) (law : Law) (velocity : ℝ) : Model (Fin 1) (Fin 1) (GrainState L) where
  net := HybridModel.net
  valid _ x := Valid law x
  guard _ x _ := Extinct law x
  reset _ x _ := x.grain.map (extinguish law x)
  evolve _ duration x := advance law velocity duration x
  evolve_zero _ x := advance_zero law velocity x
  evolve_add _ u v x := advance_add law velocity u v x
  canFlow _ x := Dissolving law x

/-! ## Ledger -/

theorem evolve_preserves_total (m : Fin 1 → ℕ) (duration : ℝ≥0) (x : GrainState L) :
    total law ((model L law velocity).evolve m duration x) = total law x := by
  change x.dissolved + (held law x.grain - held law (x.grain.map (move law velocity duration))) +
    x.residual + held law (x.grain.map (move law velocity duration)) = total law x
  simp only [total]
  ring

/-- The dissolved salt of a delay is the stock decrease: `deposited + s(t) = s₀`. -/
theorem dissolved_ledger (duration : ℝ≥0) (x : GrainState L) :
    (advance law velocity duration x).dissolved + held law (advance law velocity duration x).grain =
      x.dissolved + held law x.grain := by
  simp only [advance]
  ring

/-- Dissolution only: a delay from a valid state does not decrease `dissolved`. -/
theorem dissolved_monotone (duration : ℝ≥0) (x : GrainState L) (valid : Valid law x) :
    x.dissolved ≤ (advance law velocity duration x).dissolved := by
  simp only [advance, le_add_iff_nonneg_right, sub_nonneg]
  cases present : x.grain with
  | none => simp [held]
  | some grain =>
    exact law.stock_mono (law.level_le (valid grain present) duration.coe_nonneg)

theorem total_conserved_by_reset (m : Fin 1 → ℕ) (a : Fin 1) (x y : GrainState L)
    (reset : (model L law velocity).reset m x a = some y) : total law y = total law x := by
  change x.grain.map (extinguish law x) = some y at reset
  cases present : x.grain with
  | none => simp [present] at reset
  | some grain =>
    simp only [present, Option.map_some, Option.some.injEq] at reset
    subst y
    simp only [total, extinguish, held, present]
    ring

/-- At a valid guard state the grain has `s = s_min`. The reset moves exactly `s_min`. -/
theorem reset_residual (m : Fin 1 → ℕ) (a : Fin 1) (x y : GrainState L) (valid : Valid law x)
    (guard : (model L law velocity).guard m x a)
    (reset : (model L law velocity).reset m x a = some y) :
    y.residual = x.residual + law.stock law.threshold ∧ y.grain = none := by
  obtain ⟨grain, present, below⟩ := guard
  change x.grain.map (extinguish law x) = some y at reset
  simp only [present, Option.map_some, Option.some.injEq] at reset
  subst y
  have level : grain.level = law.threshold := le_antisymm below (valid grain present)
  exact ⟨by simp [extinguish, level], rfl⟩

theorem reset_valid (m : Fin 1 → ℕ) (a : Fin 1) (x y : GrainState L)
    (reset : (model L law velocity).reset m x a = some y) : (model L law velocity).valid m y := by
  change x.grain.map (extinguish law x) = some y at reset
  cases present : x.grain with
  | none => simp [present] at reset
  | some grain =>
    simp only [present, Option.map_some, Option.some.injEq] at reset
    subst y
    intro grain' absent
    simp [extinguish] at absent

/-! ## Maximal delay and urgency -/

variable {law velocity}

theorem valid_advance_iff {x : GrainState L} {grain : Grain L} (present : x.grain = some grain)
    (duration : ℝ≥0) :
    Valid law (advance law velocity duration x) ↔
      law.threshold ≤ law.level grain.level duration := by
  simp [Valid, advance, present, move]

theorem dissolving_advance_iff {x : GrainState L} {grain : Grain L}
    (present : x.grain = some grain) (duration : ℝ≥0) :
    Dissolving law (advance law velocity duration x) ↔
      law.threshold < law.level grain.level duration := by
  simp [Dissolving, advance, present, move]

/-- The maximal-delay theorem. From a valid grain state, a segment of duration `τ` exists iff
`τ ≤ t*`, where `t*` is the remaining extinction time. No crossing occurs strictly before the
endpoint. -/
theorem segment_iff_before_extinction (m : Fin 1 → ℕ) (duration : ℝ≥0) (x y : GrainState L)
    (grain : Grain L) (present : x.grain = some grain) (valid : Valid law x) :
    (model L law velocity).Segment m duration x y ↔
      y = advance law velocity duration x ∧ (duration : ℝ) ≤ law.extinction grain.level := by
  have start := valid grain present
  constructor
  · intro segment
    refine ⟨segment.endpoint, ?_⟩
    by_contra after
    have before : law.extinction grain.level < duration := lt_of_not_ge after
    let time : ℝ≥0 := ⟨law.extinction grain.level, law.extinction_nonneg _ start⟩
    have flowing := (dissolving_advance_iff present time).mp (segment.canFlow time before)
    exact (lt_irrefl _) ((law.threshold_lt_iff start).mp flowing)
  · rintro ⟨endpoint, bound⟩
    refine ⟨endpoint, fun time below => ?_, fun time below => ?_⟩
    · exact (valid_advance_iff present time).mpr
        ((law.threshold_le_iff start).mpr ((NNReal.coe_le_coe.mpr below).trans bound))
    · exact (dissolving_advance_iff present time).mpr
        ((law.threshold_lt_iff start).mpr ((NNReal.coe_lt_coe.mpr below).trans_le bound))

/-- The clock form: a delay exists iff it ends no later than the absolute extinction time. -/
theorem segment_exists_iff (m : Fin 1 → ℕ) (duration : ℝ≥0) (x : GrainState L)
    (grain : Grain L) (present : x.grain = some grain) (valid : Valid law x) :
    (∃ y, (model L law velocity).Segment m duration x y) ↔
      ((advance law velocity duration x).clock : ℝ) ≤ x.clock + law.extinction grain.level := by
  simp only [segment_iff_before_extinction m duration x _ grain present valid, exists_eq_left,
    advance, NNReal.coe_add, add_le_add_iff_left]

/-- After release, time passes freely. -/
theorem segment_iff_released (m : Fin 1 → ℕ) (duration : ℝ≥0) (x y : GrainState L)
    (absent : x.grain = none) :
    (model L law velocity).Segment m duration x y ↔ y = advance law velocity duration x := by
  constructor
  · exact fun segment => segment.endpoint
  · intro endpoint
    refine ⟨endpoint, fun time _ grain present => ?_, fun time _ grain present => ?_⟩ <;>
    · change x.grain.map (move law velocity time) = some grain at present
      simp [absent] at present

/-- Urgency: at `s ≤ s_min`, no positive-duration segment exists. -/
theorem no_flow_after_extinction (m : Fin 1 → ℕ) (duration : ℝ≥0) (positive : 0 < duration)
    (x y : GrainState L) (extinct : Extinct law x) :
    ¬(model L law velocity).Segment m duration x y := by
  intro segment
  obtain ⟨grain, present, below⟩ := extinct
  have flowing := segment.canFlow 0 positive
  change Dissolving law (advance law velocity 0 x) at flowing
  rw [advance_zero] at flowing
  exact absurd (flowing grain present) (not_lt.mpr below)

/-- The remaining extinction time as a duration. -/
def extinctionDelay (grain : Grain L) (valid : law.threshold ≤ grain.level) : ℝ≥0 :=
  ⟨law.extinction grain.level, law.extinction_nonneg _ valid⟩

/-- The segment of duration `t*` ends at `s = s_min`. There the guard holds and the reset is
defined. -/
theorem arrival_at_extinction (m : Fin 1 → ℕ) (x : GrainState L) (grain : Grain L)
    (present : x.grain = some grain) (valid : Valid law x) :
    let target := advance law velocity (extinctionDelay grain (valid grain present)) x
    (model L law velocity).Segment m (extinctionDelay grain (valid grain present)) x target ∧
      (model L law velocity).guard m target 0 ∧
      (model L law velocity).reset m target 0 =
        some (extinguish law target (move law velocity
          (extinctionDelay grain (valid grain present)) grain)) := by
  intro target
  have start := valid grain present
  have arrived : target.grain =
      some (move law velocity (extinctionDelay grain start) grain) := by
    simp [target, advance, present]
  refine ⟨(segment_iff_before_extinction m _ x target grain present valid).mpr ⟨rfl, le_rfl⟩,
    ⟨_, arrived, ?_⟩, ?_⟩
  · exact (law.level_extinction _ start).le
  · change target.grain.map (extinguish law target) = _
    rw [arrived]
    rfl

/-- The remaining extinction time is the unique first crossing of the grain level. -/
theorem extinction_firstCrossing (grain : Grain L) (valid : law.threshold ≤ grain.level) :
    FirstCrossing (law.level grain.level) law.threshold (extinctionDelay grain valid) :=
  law.firstCrossing valid

/-! ## Petri steps -/

variable (law velocity)

/-- A valid state with the token. -/
def loaded (x : GrainState L) (valid : Valid law x) : (model L law velocity).State :=
  ⟨(HybridModel.net.initial, x), valid⟩

/-- The state after extinction: no token, no grain, the residual recorded. -/
def extinguished (x : GrainState L) (grain : Grain L) : (model L law velocity).State :=
  ⟨(HybridModel.spent, extinguish law x grain), fun _ absent => by
    simp [extinguish] at absent⟩

theorem extinction_action (x : GrainState L) (valid : Valid law x) (grain : Grain L)
    (present : x.grain = some grain) (below : grain.level ≤ law.threshold) :
    (model L law velocity).Action (loaded law velocity x valid) 0
      (extinguished law velocity x grain) := by
  refine ⟨⟨HybridModel.release_enabled, HybridModel.release_fires.symm⟩, ⟨grain, present, below⟩,
    ?_⟩
  change x.grain.map (extinguish law x) = some (extinguish law x grain)
  rw [present]
  rfl

/-- Without the token, no action is possible. -/
theorem no_second_extinction (s t : (model L law velocity).State) (a : Fin 1)
    (empty : s.val.1 = HybridModel.spent) : ¬(model L law velocity).Action s a t := by
  rintro ⟨⟨enabled, _⟩, _⟩
  have token : 1 ≤ s.val.1 0 := enabled 0
  rw [empty] at token
  exact Nat.not_succ_le_zero 0 token

/-- Urgency on the state space: no delay step leaves an extinct state. -/
theorem no_delay_when_extinct (s t : (model L law velocity).State) (duration : PositiveDuration)
    (extinct : Extinct law s.val.2) : ¬(model L law velocity).system.step s (.delay duration) t :=
  fun step => no_flow_after_extinction s.val.1 duration.val duration.property _ _ extinct step.2

/-- From a dissolving grain, one delay of `t*` and one extinction. The endpoint keeps the total
salt and records exactly `s_min` as residual. -/
theorem path_to_extinction (x : GrainState L) (valid : Valid law x) (grain : Grain L)
    (present : x.grain = some grain) (dissolving : law.threshold < grain.level) :
    ∃ t : (model L law velocity).State,
      (model L law velocity).system.Path
        [.delay ⟨extinctionDelay grain (valid grain present),
          (law.threshold_lt_iff (valid grain present)).mp (by simpa [law.level_zero])⟩,
         .action 0] (loaded law velocity x valid) t ∧
      t.val.1 = HybridModel.spent ∧ t.val.2.grain = none ∧
      t.val.2.residual = x.residual + law.stock law.threshold ∧
      total law t.val.2 = total law x := by
  have start := valid grain present
  obtain ⟨segment, guard, reset⟩ :=
    arrival_at_extinction (law := law) (velocity := velocity) HybridModel.net.initial x grain
      present valid
  let y := advance law velocity (extinctionDelay grain start) x
  have validY : Valid law y := segment.target (model L law velocity)
  let moved := move law velocity (extinctionDelay grain start) grain
  have arrived : y.grain = some moved := by simp [y, moved, advance, present]
  have level : moved.level = law.threshold := law.level_extinction _ start
  refine ⟨extinguished law velocity y moved, ?_, rfl, rfl, ?_, ?_⟩
  · exact .cons (q := loaded law velocity y validY) ⟨rfl, segment⟩
      (.cons (extinction_action law velocity y validY moved arrived level.le) (.nil _))
  · simp [extinguished, extinguish, y, advance, level]
  · calc total law (extinguish law y moved) = total law y :=
          total_conserved_by_reset law velocity HybridModel.net.initial 0 y _ reset
      _ = total law x := evolve_preserves_total law velocity HybridModel.net.initial _ x

end GrainModel

/-! ## Strang reference step with the field

This is the reference form of the provider sub-step (design B.2): a half flow `exp(τA/2)`, the
exact grain step with its stock loss put at the midpoint position, and a half flow. It is not a
hybrid model: the Strang map has no semigroup law. It keeps the total salt exactly. -/

section Strang

open HybridModel (Coefficients Field flow flow_mass flow_nonnegative deposit deposit_mass
  deposit_nonnegative)

/-- The Strang ledger: a deposit `D w` with `Σ w = 1` between two half flows moves `D` from the
stock to the field. -/
theorem strang_mass_ledger {N : ℕ} (c : Coefficients) (duration : ℝ≥0) (field weights : Field N)
    (amount stock : ℝ) (normalized : ∑ i, weights i = 1) :
    ∑ i, flow N c (duration / 2) (flow N c (duration / 2) field + amount • weights) i +
      (stock - amount) = ∑ i, field i + stock := by
  rw [flow_mass]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    normalized, flow_mass]
  ring

/-- The field and the grain. -/
structure SplitState (N : ℕ) (L : ℝ) where
  field : Field N
  grain : Option (Grain L)
  clock : ℝ≥0

variable {L : ℝ} (law : Law) {N : ℕ} [NeZero N] [Fact (0 < L)] (c : Coefficients)

/-- The stock loss of one sub-step, put with barycentric weights at the grain position after
half the sub-step. -/
def midpointDeposit (duration : ℝ≥0) (field : Field N) (grain : Grain L) : Field N :=
  deposit field ⟨(move law c.velocity (duration / 2) grain).position,
    law.stock grain.level - law.stock (move law c.velocity duration grain).level⟩

/-- One Strang sub-step. The grain step is the exact flow of `law` at the fluid velocity. -/
def split (duration : ℝ≥0) (x : SplitState N L) : SplitState N L where
  field := flow N c (duration / 2)
    (match x.grain with
      | some grain => midpointDeposit law c duration (flow N c (duration / 2) x.field) grain
      | none => flow N c (duration / 2) x.field)
  grain := x.grain.map (move law c.velocity duration)
  clock := x.clock + duration

/-- The extinction reset with the field: the residual stock goes to the two nearest cells. -/
def splitExtinguish (x : SplitState N L) (grain : Grain L) : SplitState N L where
  field := deposit x.field ⟨grain.position, law.stock grain.level⟩
  grain := none
  clock := x.clock

/-- Total salt with the field: `Σ n + s`. -/
def splitTotal (x : SplitState N L) : ℝ := ∑ i, x.field i + held law x.grain

/-- A nonnegative field and a grain whose kinetic level is at least the threshold. -/
def SplitValid (x : SplitState N L) : Prop :=
  (∀ i, 0 ≤ x.field i) ∧ ∀ grain, x.grain = some grain → law.threshold ≤ grain.level

/-- The field-coupled ledger: one Strang sub-step keeps `Σ n + s` exactly. -/
theorem split_mass_ledger (duration : ℝ≥0) (x : SplitState N L) :
    splitTotal law (split law c duration x) = splitTotal law x := by
  cases present : x.grain with
  | none =>
    simp only [splitTotal, split, present, Option.map_none, held, flow_mass]
  | some grain =>
    simp only [splitTotal, split, present, Option.map_some, held, flow_mass, midpointDeposit,
      deposit_mass]
    ring

theorem split_field_nonnegative (duration : ℝ≥0) (x : SplitState N L) (valid : SplitValid law x) :
    ∀ i, 0 ≤ (split law c duration x).field i := by
  have half := flow_nonnegative N c (duration / 2) x.field valid.1
  cases present : x.grain with
  | none =>
    simp only [split, present]
    exact flow_nonnegative N c _ _ half
  | some grain =>
    simp only [split, present]
    refine flow_nonnegative N c _ _ (deposit_nonnegative _ _ half ?_)
    exact sub_nonneg.mpr
      (law.stock_mono (law.level_le (valid.2 grain present) duration.coe_nonneg))

/-- A split endpoint stays admissible within each present grain's extinction horizon.
The ledger alone does not establish this condition. -/
theorem split_valid (duration : ℝ≥0) (x : SplitState N L) (valid : SplitValid law x)
    (bound : ∀ grain, x.grain = some grain → (duration : ℝ) ≤ law.extinction grain.level) :
    SplitValid law (split law c duration x) := by
  refine ⟨split_field_nonnegative law c duration x valid, ?_⟩
  intro moved arrived
  cases present : x.grain with
  | none => simp [split, present] at arrived
  | some grain =>
    simp only [split, present, Option.map_some, Option.some.injEq] at arrived
    subst moved
    exact (law.threshold_le_iff (valid.2 grain present)).mpr (bound grain present)

theorem splitExtinguish_mass (x : SplitState N L) (grain : Grain L)
    (present : x.grain = some grain) :
    splitTotal law (splitExtinguish law x grain) = splitTotal law x := by
  simp only [splitTotal, splitExtinguish, held, present, deposit_mass]
  ring

theorem splitExtinguish_nonnegative (x : SplitState N L) (valid : SplitValid law x)
    (grain : Grain L) (present : x.grain = some grain) (positive : 0 ≤ law.stock law.threshold) :
    ∀ i, 0 ≤ (splitExtinguish law x grain).field i :=
  deposit_nonnegative _ _ valid.1
    (positive.trans (law.stock_mono (valid.2 grain present)))

end Strang

/-! ## Exact field coupling

The exact delay adds the Duhamel term `∫₀^τ exp((τ − σ) A) Q(σ) w(x(σ)) dσ` to `exp(τ A) n`
(design A.2). `Q` is the stock loss rate and `w(x)` holds the barycentric weights at the grain
position. The term has the semigroup law, so the coupled system is a `Hybrid.Model`. -/

open MeasureTheory
open HybridModel (Coefficients Field flow generator deposit deposit_mass deposit_nonnegative
  exponential_add exponential_preserves flow_nonnegative mass generator_mass)

section Propagator

variable (N : ℕ) (c : Coefficients)

/-- The field propagator `exp(t A)` for real `t`. -/
def propagator (t : ℝ) : Field N →L[ℝ] Field N := NormedSpace.exp (t • generator N c)

theorem flow_eq_propagator (duration : ℝ≥0) : flow N c duration = propagator N c duration := rfl

theorem propagator_add (s t : ℝ) :
    propagator N c (s + t) = propagator N c t * propagator N c s := by
  have commute : Commute (t • generator N c) (s • generator N c) :=
    ((Commute.refl (generator N c)).smul_left _).smul_right _
  rw [propagator, add_smul, add_comm, exponential_add _ _ commute]
  rfl

theorem propagator_continuous : Continuous (propagator N c) :=
  continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) (generator N c) t).continuousAt

theorem propagator_mass (t : ℝ) (q : Field N) : ∑ i, propagator N c t q i = ∑ i, q i :=
  exponential_preserves _ (mass N) q fun r => by
    change mass N (t • generator N c r) = 0
    rw [map_smul, generator_mass, smul_zero]

theorem propagator_nonnegative {t : ℝ} (nonnegative : 0 ≤ t) (q : Field N)
    (positive : ∀ i, 0 ≤ q i) : ∀ i, 0 ≤ propagator N c t q i :=
  flow_nonnegative N c ⟨t, nonnegative⟩ q positive

end Propagator

section Weights

variable (N : ℕ) {L : ℝ} [NeZero N] [Fact (0 < L)]

/-- Barycentric weights at a position: the deposit of one unit into a zero field. -/
def weights (position : AddCircle L) : Field N := deposit 0 ⟨position, 1⟩

theorem deposit_eq (field : Field N) (packet : HybridModel.Packet L) :
    deposit field packet = field + packet.stock • weights N packet.position := by
  ext i
  simp only [deposit, weights, Pi.add_apply, Pi.smul_apply, zero_add, smul_eq_mul,
    Pi.single_apply]
  split_ifs <;> ring

theorem weights_sum (position : AddCircle L) : ∑ i, weights N position i = 1 := by
  rw [weights, deposit_mass]
  simp

theorem weights_nonnegative (position : AddCircle L) : ∀ i, 0 ≤ weights N position i :=
  deposit_nonnegative 0 ⟨position, 1⟩ (fun _ => le_rfl) zero_le_one

theorem weights_norm (position : AddCircle L) : ‖weights N position‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [Real.norm_of_nonneg (weights_nonnegative N position i), ← weights_sum N position]
  exact Finset.single_le_sum (fun j _ => weights_nonnegative N position j) (Finset.mem_univ i)

omit [NeZero N] in
theorem measurable_coordinate : Measurable (HybridModel.coordinate (L := L) N) := by
  unfold HybridModel.coordinate
  have h : Measurable fun p : AddCircle L => ((AddCircle.equivIco L 0 p : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco L 0).measurable
  fun_prop

theorem measurable_weights : Measurable (weights (L := L) N) := by
  rw [measurable_pi_iff]
  intro j
  simp only [weights, deposit, Pi.add_apply, zero_add, Pi.single_apply, mul_one]
  have z := measurable_coordinate (L := L) N
  have cell : Measurable fun p : AddCircle L =>
      (Fin.intCast ⌊HybridModel.coordinate N p⌋ : Fin N) :=
    (measurable_from_top (f := fun k : ℤ => (Fin.intCast k : Fin N))).comp
      (Int.measurable_floor.comp z)
  have next : Measurable fun p : AddCircle L =>
      finRotate N (Fin.intCast ⌊HybridModel.coordinate N p⌋ : Fin N) :=
    measurable_from_top.comp cell
  refine Measurable.add ?_ ?_
  · refine Measurable.ite ?_ (measurable_const.sub (measurable_fract.comp z)) measurable_const
    rw [show {p : AddCircle L | j = (Fin.intCast ⌊HybridModel.coordinate N p⌋ : Fin N)} =
      (fun p : AddCircle L => (Fin.intCast ⌊HybridModel.coordinate N p⌋ : Fin N)) ⁻¹' {j} from
      Set.ext fun _ => eq_comm]
    exact cell (measurableSet_singleton j)
  · refine Measurable.ite ?_ (measurable_fract.comp z) measurable_const
    rw [show {p : AddCircle L |
        j = finRotate N (Fin.intCast ⌊HybridModel.coordinate N p⌋ : Fin N)} =
      (fun p : AddCircle L => finRotate N (Fin.intCast ⌊HybridModel.coordinate N p⌋ : Fin N)) ⁻¹'
        {j} from Set.ext fun _ => eq_comm]
    exact next (measurableSet_singleton j)

end Weights

section Duhamel

/-- Rate data for the field coupling. `rate y` is the stock loss rate at level `y`. -/
structure Rate (law : Law) where
  rate : ℝ → ℝ
  rate_continuous : Continuous rate
  rate_nonneg : ∀ y, law.threshold ≤ y → 0 ≤ rate y
  level_continuous : ∀ y, Continuous (law.level y)
  slip_continuous : ∀ y, Continuous (law.slip y)
  stock_hasDerivAt : ∀ y t, law.threshold ≤ law.level y t →
    HasDerivAt (fun t => law.stock (law.level y t)) (-rate (law.level y t)) t
  residual_nonneg : 0 ≤ law.stock law.threshold

variable {L : ℝ} (law : Law) (velocity : ℝ)

/-- The grain position at real time `σ`. -/
def track (grain : Grain L) (σ : ℝ) : AddCircle L :=
  grain.position + ((velocity * σ + law.slip grain.level σ : ℝ) : AddCircle L)

theorem track_move (u : ℝ≥0) (grain : Grain L) (σ : ℝ) :
    track law velocity (move law velocity u grain) σ = track law velocity grain (u + σ) := by
  simp only [track, move, law.slip_add, add_assoc]
  rw [← AddCircle.coe_add]
  congr 2
  ring

theorem continuous_track (source : Rate law) (grain : Grain L) :
    Continuous (track law velocity grain) :=
  continuous_const.add ((AddCircle.continuous_mk' L).comp
    ((continuous_const.mul continuous_id).add (source.slip_continuous _)))

variable (N : ℕ) (c : Coefficients) [NeZero N] [Fact (0 < L)] {law} (source : Rate law)

/-- The deposit density `Q(σ) w(x(σ))`. -/
def density (grain : Grain L) (σ : ℝ) : Field N :=
  source.rate (law.level grain.level σ) • weights N (track law velocity grain σ)

theorem density_move (u : ℝ≥0) (grain : Grain L) (σ : ℝ) :
    density velocity N source (move law velocity u grain) σ =
      density velocity N source grain (u + σ) := by
  simp only [density, track_move]
  rw [law.level_add]
  rfl

theorem measurable_density (grain : Grain L) : Measurable (density velocity N source grain) :=
  (source.rate_continuous.comp (source.level_continuous _)).measurable.smul
    ((measurable_weights N).comp (continuous_track law velocity source grain).measurable)

theorem density_norm (grain : Grain L) (σ : ℝ) :
    ‖density velocity N source grain σ‖ ≤ ‖source.rate (law.level grain.level σ)‖ := by
  rw [density, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (weights_norm N _)

/-- The Duhamel integrand `exp((T − σ) A) Q(σ) w(x(σ))`. -/
def integrand (T : ℝ) (grain : Grain L) (σ : ℝ) : Field N :=
  propagator N c (T - σ) (density velocity N source grain σ)

theorem integrand_intervalIntegrable (T a b : ℝ) (grain : Grain L) :
    IntervalIntegrable (integrand velocity N c source T grain) volume a b := by
  have operator : Continuous fun σ : ℝ => propagator N c (T - σ) :=
    (propagator_continuous N c).comp (continuous_const.sub continuous_id)
  have rate : Continuous fun σ => source.rate (law.level grain.level σ) :=
    source.rate_continuous.comp (source.level_continuous _)
  have measurable : AEStronglyMeasurable (integrand velocity N c source T grain) volume :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      operator.aestronglyMeasurable
      (measurable_density velocity N source grain).aestronglyMeasurable
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    operator.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    rate.continuousOn
  refine IntegrableOn.intervalIntegrable
    (Measure.integrableOn_of_bounded (M := C * D) isCompact_uIcc.measure_lt_top.ne measurable ?_)
  refine ae_restrict_of_forall_mem measurableSet_uIcc fun σ inside => ?_
  exact ((propagator N c (T - σ)).le_opNorm _).trans (mul_le_mul (hC σ inside)
    ((density_norm velocity N source grain σ).trans (hD σ inside)) (norm_nonneg _)
    ((norm_nonneg _).trans (hC σ inside)))

/-- The exact deposit of one delay: `∫₀^T exp((T − σ) A) Q(σ) w(x(σ)) dσ`. -/
def duhamel (grain : Grain L) (T : ℝ) : Field N :=
  ∫ σ in (0 : ℝ)..T, integrand velocity N c source T grain σ

theorem duhamel_add (u : ℝ≥0) (v : ℝ) (grain : Grain L) :
    duhamel velocity N c source grain (u + v) =
      propagator N c v (duhamel velocity N c source grain u) +
        duhamel velocity N c source (move law velocity u grain) v := by
  have integrable := integrand_intervalIntegrable (L := L) velocity N c source
  rw [duhamel, ← intervalIntegral.integral_add_adjacent_intervals (b := (u : ℝ))
    (integrable _ _ _ grain) (integrable _ _ _ grain)]
  congr 1
  · rw [duhamel, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (integrable _ _ _ grain)]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    simp only [integrand]
    rw [show (u : ℝ) + v - σ = (u - σ) + v by ring, propagator_add]
    rfl
  · rw [duhamel]
    have shift := intervalIntegral.integral_comp_add_left
      (fun σ => integrand velocity N c source ((u : ℝ) + v) grain σ) (u : ℝ) (a := 0) (b := v)
    rw [add_zero] at shift
    rw [← shift]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    simp only [integrand, density_move]
    congr 2
    ring

theorem duhamel_zero (grain : Grain L) : duhamel velocity N c source grain 0 = 0 := by
  simp [duhamel]

/-- The deposit of a delay is the stock loss while the grain stays above the threshold. -/
theorem duhamel_mass (grain : Grain L) {T : ℝ} (horizon : 0 ≤ T)
    (above : ∀ σ ∈ Set.Icc 0 T, law.threshold ≤ law.level grain.level σ) :
    ∑ i, duhamel velocity N c source grain T i =
      law.stock grain.level - law.stock (law.level grain.level T) := by
  have comm := (mass N).intervalIntegral_comp_comm
    (integrand_intervalIntegrable velocity N c source T 0 T grain)
  change mass N (duhamel velocity N c source grain T) = _
  rw [duhamel, ← comm]
  have pointwise : ∀ σ, mass N (integrand velocity N c source T grain σ) =
      source.rate (law.level grain.level σ) := by
    intro σ
    rw [HybridModel.mass_apply, integrand, propagator_mass, density]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, weights_sum, mul_one]
  simp_rw [pointwise]
  have rate : Continuous fun σ => source.rate (law.level grain.level σ) :=
    source.rate_continuous.comp (source.level_continuous _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -law.stock (law.level grain.level t))
    (fun t inside => ((source.stock_hasDerivAt _ _
      (above t (Set.uIcc_of_le horizon ▸ inside))).neg).congr_deriv (neg_neg _))
    (rate.intervalIntegrable 0 T), law.level_zero]
  ring

theorem duhamel_nonnegative (grain : Grain L) {T : ℝ} (horizon : 0 ≤ T)
    (above : ∀ σ ∈ Set.Icc 0 T, law.threshold ≤ law.level grain.level σ) :
    ∀ i, 0 ≤ duhamel velocity N c source grain T i := by
  intro i
  have comm :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).intervalIntegral_comp_comm
    (integrand_intervalIntegrable velocity N c source T 0 T grain)
  change 0 ≤ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i
    (duhamel velocity N c source grain T)
  rw [duhamel, ← comm]
  refine intervalIntegral.integral_nonneg horizon fun σ inside => ?_
  exact propagator_nonnegative N c (sub_nonneg.mpr inside.2) _
    (fun j => mul_nonneg (source.rate_nonneg _ (above σ inside)) (weights_nonnegative N _ j)) i

end Duhamel

/-! ## Rate data of the three laws -/

/-- First order: `Q = κ s = κ c a³`. -/
def firstOrderRate (p : Material) {κ : ℝ} (rate : 0 < κ) : Rate (firstOrderLaw p rate) where
  rate a := κ * (p.shape * a ^ 3)
  rate_continuous := by fun_prop
  rate_nonneg a valid := mul_nonneg rate.le
    (mul_nonneg p.shape_pos.le (pow_nonneg (p.radiusMin_pos.le.trans valid) 3))
  level_continuous a := by
    change Continuous fun t => firstOrderRadius a κ t
    unfold firstOrderRadius
    fun_prop
  slip_continuous a := by
    change Continuous fun t => firstOrderSlip p.slip a κ t
    unfold firstOrderSlip
    fun_prop
  stock_hasDerivAt a t _ := by
    have stock : (fun t => p.shape * firstOrderRadius a κ t ^ 3) = firstOrder (p.shape * a ^ 3) κ :=
      funext (firstOrderRadius_stock p.shape a κ)
    change HasDerivAt (fun t => p.shape * firstOrderRadius a κ t ^ 3)
      (-(κ * (p.shape * firstOrderRadius a κ t ^ 3))) t
    rw [stock, firstOrderRadius_stock]
    exact (firstOrder_hasDerivAt _ κ t).congr_deriv (by ring)
  residual_nonneg := (mul_pos p.shape_pos (pow_pos p.radiusMin_pos 3)).le

/-- Surface sink: `Q = 4π k a² = 3 c κₐ a²`. -/
def surfaceRate (p : Material) {κa : ℝ} (rate : 0 < κa) : Rate (surfaceLaw p rate) where
  rate a := 3 * p.shape * κa * a ^ 2
  rate_continuous := by fun_prop
  rate_nonneg _ _ := mul_nonneg (by nlinarith [p.shape_pos]) (sq_nonneg _)
  level_continuous a := by
    change Continuous fun t => surfaceRadius a κa t
    unfold surfaceRadius
    fun_prop
  slip_continuous a := by
    change Continuous fun t => surfaceSlip p.slip a κa t
    unfold surfaceSlip
    fun_prop
  stock_hasDerivAt a t _ := by
    change HasDerivAt (surfaceSink p.shape a κa) (-(3 * p.shape * κa * surfaceRadius a κa t ^ 2)) t
    exact (surfaceSink_hasDerivAt p.shape a κa t).congr_deriv (by ring)
  residual_nonneg := (mul_pos p.shape_pos (pow_pos p.radiusMin_pos 3)).le

/-- Diffusion sink: `Q = 4π D c_sat a = 3 c K √(a²)`. -/
def diffusionRate (p : Material) {K : ℝ} (rate : 0 < K) : Rate (diffusionLaw p rate) where
  rate q := 3 * p.shape * K * Real.sqrt q
  rate_continuous := by fun_prop
  rate_nonneg _ _ := mul_nonneg (by nlinarith [p.shape_pos]) (Real.sqrt_nonneg _)
  level_continuous q := by
    change Continuous fun t => diffusionSquare q K t
    unfold diffusionSquare
    fun_prop
  slip_continuous q := by
    change Continuous fun t => diffusionSlip p.slip q K t
    unfold diffusionSlip
    fun_prop
  stock_hasDerivAt q t above := by
    have inside : 0 < diffusionSquare q K t :=
      (pow_pos p.radiusMin_pos 2).trans_le above
    change HasDerivAt (diffusionSink p.shape q K)
      (-(3 * p.shape * K * Real.sqrt (diffusionSquare q K t))) t
    exact (diffusionSink_hasDerivAt p.shape inside).congr_deriv (by
      simp only [diffusionRadius]
      ring)
  residual_nonneg := (diffusionLaw_stock_threshold p rate).symm ▸
    (mul_pos p.shape_pos (pow_pos p.radiusMin_pos 3)).le

/-! ## Exact field-coupled model -/

namespace Coupled

/-- The reference state: the dissolved field, the optional grain, and the clock. -/
structure State (N : ℕ) (L : ℝ) where
  field : Field N
  grain : Option (Grain L)
  clock : ℝ≥0

section Definitions

variable {N : ℕ} [NeZero N] {L : ℝ} [Fact (0 < L)] (c : Coefficients) (law : Law)

/-- The extinction reset: `n ← n + s w(x)` and the grain is removed. -/
def extinguish (x : State N L) (grain : Grain L) : State N L where
  field := deposit x.field ⟨grain.position, law.stock grain.level⟩
  grain := none
  clock := x.clock

/-- Total salt `I = Σ n + s`. -/
def total (x : State N L) : ℝ := ∑ i, x.field i + held law x.grain

/-- A nonnegative field and a grain whose kinetic level is at least the threshold. -/
def Valid (x : State N L) : Prop :=
  (∀ i, 0 ≤ x.field i) ∧ ∀ grain, x.grain = some grain → law.threshold ≤ grain.level

variable {law} (source : Rate law)

/-- The exact deposit of a delay. It is zero without a grain. -/
def deposited (duration : ℝ≥0) : Option (Grain L) → Field N
  | some grain => duhamel c.velocity N c source grain duration
  | none => 0

/-- The exact delay: `n' = exp(τA) n + ∫₀^τ exp((τ − σ)A) Q(σ) w(x(σ)) dσ`. The grain follows its
exact law at the fluid velocity. -/
def advance (duration : ℝ≥0) (x : State N L) : State N L where
  field := flow N c duration x.field + deposited c source duration x.grain
  grain := x.grain.map (move law c.velocity duration)
  clock := x.clock + duration

theorem advance_zero (x : State N L) : advance c source 0 x = x := by
  have grain : x.grain.map (move law c.velocity 0) = x.grain := by
    cases x.grain <;> simp [move_zero]
  have zero : deposited c source 0 x.grain = (0 : Field N) := by
    cases x.grain <;> simp [deposited, duhamel_zero]
  simp [advance, grain, zero, HybridModel.flow_zero]

theorem advance_add (u v : ℝ≥0) (x : State N L) :
    advance c source (u + v) x = advance c source v (advance c source u x) := by
  have grain : x.grain.map (move law c.velocity (u + v)) =
      (x.grain.map (move law c.velocity u)).map (move law c.velocity v) := by
    cases x.grain <;> simp [move_add]
  have field : flow N c (u + v) x.field + deposited c source (u + v) x.grain =
      flow N c v (flow N c u x.field + deposited c source u x.grain) +
        deposited c source v (x.grain.map (move law c.velocity u)) := by
    rw [HybridModel.flow_add, map_add, add_assoc]
    congr 1
    cases x.grain with
    | none => simp [deposited]
    | some grain =>
      simp only [deposited, Option.map_some, NNReal.coe_add]
      exact duhamel_add c.velocity N c source u v grain
  simp only [advance, grain, field, add_assoc]

end Definitions

/-- The field-coupled instance on the one-token net. -/
def model (N : ℕ) [NeZero N] (L : ℝ) [Fact (0 < L)] (c : Coefficients) {law : Law}
    (source : Rate law) : Model (Fin 1) (Fin 1) (State N L) where
  net := HybridModel.net
  valid _ x := Valid law x
  guard _ x _ := ∃ grain, x.grain = some grain ∧ grain.level ≤ law.threshold
  reset _ x _ := x.grain.map (extinguish law x)
  evolve _ duration x := advance c source duration x
  evolve_zero _ x := advance_zero c source x
  evolve_add _ u v x := advance_add c source u v x
  canFlow _ x := ∀ grain, x.grain = some grain → law.threshold < grain.level

section Theorems

variable {N : ℕ} [NeZero N] {L : ℝ} [Fact (0 < L)] (c : Coefficients) {law : Law}
  (source : Rate law)

/-- A delay that ends no later than `t*` keeps a valid state valid. -/
theorem advance_valid (x : State N L) (valid : Valid law x) (duration : ℝ≥0)
    (bound : ∀ grain, x.grain = some grain → (duration : ℝ) ≤ law.extinction grain.level) :
    Valid law (advance c source duration x) := by
  have flowed := flow_nonnegative N c duration x.field valid.1
  cases present : x.grain with
  | none =>
    refine ⟨fun i => ?_, fun grain absent => ?_⟩
    · simpa [advance, present, deposited] using flowed i
    · simp [advance, present] at absent
  | some grain =>
    have start := valid.2 grain present
    have limit := bound grain present
    refine ⟨fun i => ?_, fun moved arrived => ?_⟩
    · simp only [advance, present, deposited, Pi.add_apply]
      exact add_nonneg (flowed i) (duhamel_nonnegative c.velocity N c source grain
        duration.coe_nonneg (fun σ inside => (law.threshold_le_iff start).mpr
          (inside.2.trans limit)) i)
    · simp only [advance, present, Option.map_some, Option.some.injEq] at arrived
      subst moved
      exact (law.threshold_le_iff start).mpr limit

/-- Exact conservation of `I = Σ n + s` over a delay that ends no later than `t*`. -/
theorem advance_total (x : State N L) (valid : Valid law x) (duration : ℝ≥0)
    (bound : ∀ grain, x.grain = some grain → (duration : ℝ) ≤ law.extinction grain.level) :
    total law (advance c source duration x) = total law x := by
  cases present : x.grain with
  | none =>
    simp [total, advance, present, deposited, held, HybridModel.flow_mass]
  | some grain =>
    have start := valid.2 grain present
    simp only [total, advance, present, deposited, Option.map_some, held, Pi.add_apply,
      Finset.sum_add_distrib, HybridModel.flow_mass]
    rw [duhamel_mass c.velocity N c source grain duration.coe_nonneg
      (fun σ inside => (law.threshold_le_iff start).mpr (inside.2.trans (bound grain present)))]
    simp only [move]
    ring

/-- The maximal-delay theorem for the field-coupled model. -/
theorem segment_iff_before_extinction (m : Fin 1 → ℕ) (duration : ℝ≥0) (x y : State N L)
    (grain : Grain L) (present : x.grain = some grain) (valid : Valid law x) :
    (model N L c source).Segment m duration x y ↔
      y = advance c source duration x ∧ (duration : ℝ) ≤ law.extinction grain.level := by
  have start := valid.2 grain present
  constructor
  · intro segment
    refine ⟨segment.endpoint, ?_⟩
    by_contra after
    let time : ℝ≥0 := ⟨law.extinction grain.level, law.extinction_nonneg _ start⟩
    have flowing := segment.canFlow time (lt_of_not_ge after) (move law c.velocity time grain)
      (by simp [model, advance, present])
    exact (lt_irrefl _) ((law.threshold_lt_iff start).mp flowing)
  · rintro ⟨endpoint, bound⟩
    refine ⟨endpoint, fun time below => ?_, fun time below => ?_⟩
    · exact advance_valid c source x valid time fun other same => by
        rw [present, Option.some.injEq] at same
        subst other
        exact (NNReal.coe_le_coe.mpr below).trans bound
    · intro moved arrived
      change (x.grain.map (move law c.velocity time)) = some moved at arrived
      rw [present, Option.map_some, Option.some.injEq] at arrived
      subst moved
      exact (law.threshold_lt_iff start).mpr ((NNReal.coe_lt_coe.mpr below).trans_le bound)

/-- After extinction, time passes freely and the field keeps its sign. -/
theorem segment_iff_released (m : Fin 1 → ℕ) (duration : ℝ≥0) (x y : State N L)
    (absent : x.grain = none) :
    (model N L c source).Segment m duration x y ↔
      y = advance c source duration x ∧ Valid law x := by
  constructor
  · exact fun segment => ⟨segment.endpoint, segment.source _⟩
  · rintro ⟨endpoint, valid⟩
    refine ⟨endpoint, fun time _ => ?_, fun time _ moved arrived => ?_⟩
    · exact advance_valid c source x valid time fun _ present => by simp [absent] at present
    · change (x.grain.map (move law c.velocity time)) = some moved at arrived
      simp [absent] at arrived

/-- Exact conservation of `I = Σ n + s` along every admissible delay. -/
theorem segment_preserves_total (m : Fin 1 → ℕ) (duration : ℝ≥0) (x y : State N L)
    (segment : (model N L c source).Segment m duration x y) : total law y = total law x := by
  have valid : Valid law x := segment.source _
  rw [segment.endpoint]
  refine advance_total c source x valid duration fun grain present => ?_
  exact ((segment_iff_before_extinction c source m duration x _ grain present valid).mp
    segment).2

theorem total_conserved_by_reset (m : Fin 1 → ℕ) (a : Fin 1) (x y : State N L)
    (reset : (model N L c source).reset m x a = some y) : total law y = total law x := by
  change x.grain.map (extinguish law x) = some y at reset
  cases present : x.grain with
  | none => simp [present] at reset
  | some grain =>
    simp only [present, Option.map_some, Option.some.injEq] at reset
    subst y
    simp only [total, extinguish, held, present, HybridModel.deposit_mass]
    ring

theorem reset_valid (m : Fin 1 → ℕ) (a : Fin 1) (x y : State N L) (valid : Valid law x)
    (reset : (model N L c source).reset m x a = some y) : Valid law y := by
  change x.grain.map (extinguish law x) = some y at reset
  cases present : x.grain with
  | none => simp [present] at reset
  | some grain =>
    simp only [present, Option.map_some, Option.some.injEq] at reset
    subst y
    refine ⟨deposit_nonnegative _ _ valid.1
      (source.residual_nonneg.trans (law.stock_mono (valid.2 grain present))), fun _ absent => ?_⟩
    simp [extinguish] at absent

/-- At a valid guard state the grain has `s = s_min`. The reset puts exactly `s_min` into the
two nearest cells. -/
theorem reset_moves_threshold (m : Fin 1 → ℕ) (a : Fin 1) (x y : State N L)
    (valid : Valid law x) (guard : (model N L c source).guard m x a)
    (reset : (model N L c source).reset m x a = some y) :
    ∃ grain, x.grain = some grain ∧
      y.field = deposit x.field ⟨grain.position, law.stock law.threshold⟩ ∧ y.grain = none := by
  obtain ⟨grain, present, below⟩ := guard
  change x.grain.map (extinguish law x) = some y at reset
  simp only [present, Option.map_some, Option.some.injEq] at reset
  subst y
  have level : grain.level = law.threshold := le_antisymm below (valid.2 grain present)
  exact ⟨grain, present, by simp [extinguish, level], rfl⟩

/-- Urgency: at `s ≤ s_min`, no positive-duration segment exists. -/
theorem no_flow_after_extinction (m : Fin 1 → ℕ) (duration : ℝ≥0) (positive : 0 < duration)
    (x y : State N L) (grain : Grain L) (present : x.grain = some grain)
    (below : grain.level ≤ law.threshold) : ¬(model N L c source).Segment m duration x y := by
  intro segment
  have flowing := segment.canFlow 0 positive grain (by
    rw [(model N L c source).evolve_zero, present])
  exact absurd flowing (not_lt.mpr below)

/-- The segment of duration `t*` ends at `s = s_min` with a defined reset. -/
theorem arrival_at_extinction (m : Fin 1 → ℕ) (x : State N L) (grain : Grain L)
    (present : x.grain = some grain) (valid : Valid law x) :
    let target := advance c source (extinctionDelay grain (valid.2 grain present)) x
    (model N L c source).Segment m (extinctionDelay grain (valid.2 grain present)) x target ∧
      (model N L c source).guard m target 0 ∧
      (model N L c source).reset m target 0 =
        some (extinguish law target
          (move law c.velocity (extinctionDelay grain (valid.2 grain present)) grain)) := by
  intro target
  have start := valid.2 grain present
  have arrived : target.grain =
      some (move law c.velocity (extinctionDelay grain start) grain) := by
    simp [target, advance, present]
  refine ⟨(segment_iff_before_extinction c source m _ x target grain present valid).mpr
    ⟨rfl, le_rfl⟩, ⟨_, arrived, (law.level_extinction _ start).le⟩, ?_⟩
  change target.grain.map (extinguish law target) = _
  rw [arrived]
  rfl

/-! ### Petri steps -/

/-- A valid state with the token. -/
def loaded (x : State N L) (valid : Valid law x) : (model N L c source).State :=
  ⟨(HybridModel.net.initial, x), valid⟩

/-- The state after extinction: no token, no grain, the residual in the field. -/
def extinguished (x : State N L) (valid : Valid law x) (grain : Grain L)
    (present : x.grain = some grain) : (model N L c source).State :=
  ⟨(HybridModel.spent, extinguish law x grain),
    reset_valid c source HybridModel.net.initial 0 x _ valid (by
      change x.grain.map (extinguish law x) = _
      rw [present]
      rfl)⟩

theorem extinction_action (x : State N L) (valid : Valid law x) (grain : Grain L)
    (present : x.grain = some grain) (below : grain.level ≤ law.threshold) :
    (model N L c source).Action (loaded c source x valid) 0
      (extinguished c source x valid grain present) := by
  refine ⟨⟨HybridModel.release_enabled, HybridModel.release_fires.symm⟩, ⟨grain, present, below⟩,
    ?_⟩
  change x.grain.map (extinguish law x) = some (extinguish law x grain)
  rw [present]
  rfl

/-- Without the token, no action is possible. -/
theorem no_second_extinction (s t : (model N L c source).State) (a : Fin 1)
    (empty : s.val.1 = HybridModel.spent) : ¬(model N L c source).Action s a t := by
  rintro ⟨⟨enabled, _⟩, _⟩
  have token : 1 ≤ s.val.1 0 := enabled 0
  rw [empty] at token
  exact Nat.not_succ_le_zero 0 token

/-- From a dissolving grain: one delay of `t*`, then extinction. The endpoint has no token and
no grain, and it keeps `I = Σ n + s` exactly. -/
theorem path_to_extinction (x : State N L) (valid : Valid law x) (grain : Grain L)
    (present : x.grain = some grain) (dissolving : law.threshold < grain.level) :
    ∃ t : (model N L c source).State,
      (model N L c source).system.Path
        [.delay ⟨extinctionDelay grain (valid.2 grain present),
          (law.threshold_lt_iff (valid.2 grain present)).mp (by simpa [law.level_zero])⟩,
         .action 0] (loaded c source x valid) t ∧
      t.val.1 = HybridModel.spent ∧ t.val.2.grain = none ∧ total law t.val.2 = total law x := by
  have start := valid.2 grain present
  obtain ⟨segment, _, reset⟩ :=
    arrival_at_extinction c source HybridModel.net.initial x grain present valid
  let y := advance c source (extinctionDelay grain start) x
  have validY : Valid law y := segment.target (model N L c source)
  let moved := move law c.velocity (extinctionDelay grain start) grain
  have arrived : y.grain = some moved := by simp [y, moved, advance, present]
  have level : moved.level = law.threshold := law.level_extinction _ start
  refine ⟨extinguished c source y validY moved arrived, ?_, rfl, rfl, ?_⟩
  · exact .cons (q := loaded c source y validY) ⟨rfl, segment⟩
      (.cons (extinction_action c source y validY moved arrived level.le) (.nil _))
  · calc total law (extinguish law y moved) = total law y :=
          total_conserved_by_reset c source HybridModel.net.initial 0 y _ reset
      _ = total law x :=
          segment_preserves_total c source HybridModel.net.initial _ x y segment

end Theorems

end Coupled

end

end Navier.Semantics.Dissolution

/-- info: 'Navier.Semantics.Dissolution.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.model
/-- info: 'Navier.Semantics.Dissolution.firstOrderLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstOrderLaw
/-- info: 'Navier.Semantics.Dissolution.surfaceLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceLaw
/-- info: 'Navier.Semantics.Dissolution.diffusionLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.diffusionLaw
/-- info: 'Navier.Semantics.Dissolution.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.split
/-- info: 'Navier.Semantics.Dissolution.firstOrderRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstOrderRate
/-- info: 'Navier.Semantics.Dissolution.surfaceRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceRate
/-- info: 'Navier.Semantics.Dissolution.diffusionRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.diffusionRate
/-- info: 'Navier.Semantics.Dissolution.Coupled.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Coupled.model
/-- info: 'Navier.Semantics.Dissolution.FirstCrossing.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.FirstCrossing.unique
/-- info: 'Navier.Semantics.Dissolution.FirstCrossing.mem_Ioc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.FirstCrossing.mem_Ioc
/-- info: 'Navier.Semantics.Dissolution.firstCrossing_of_strictAntiOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstCrossing_of_strictAntiOn
/-- info: 'Navier.Semantics.Dissolution.firstCrossing_of_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstCrossing_of_strictAnti
/-- info: 'Navier.Semantics.Dissolution.FirstCrossing.le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.FirstCrossing.le_iff
/-- info: 'Navier.Semantics.Dissolution.firstOrder_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstOrder_hasDerivAt
/-- info: 'Navier.Semantics.Dissolution.firstOrder_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstOrder_zero
/-- info: 'Navier.Semantics.Dissolution.firstOrder_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstOrder_add
/-- info: 'Navier.Semantics.Dissolution.firstOrder_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstOrder_strictAnti
/-- info: 'Navier.Semantics.Dissolution.firstOrder_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstOrder_antitone
/-- info: 'Navier.Semantics.Dissolution.firstOrder_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstOrder_pos
/-- info: 'Navier.Semantics.Dissolution.firstOrderExtinction_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstOrderExtinction_pos
/-- info: 'Navier.Semantics.Dissolution.firstOrder_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstOrder_extinction
/-- info: 'Navier.Semantics.Dissolution.firstOrder_before_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstOrder_before_extinction
/-- info: 'Navier.Semantics.Dissolution.firstOrder_firstCrossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstOrder_firstCrossing
/-- info: 'Navier.Semantics.Dissolution.surfaceRadius_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceRadius_hasDerivAt
/-- info: 'Navier.Semantics.Dissolution.surfaceSink_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceSink_hasDerivAt
/-- info: 'Navier.Semantics.Dissolution.surfaceSink_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceSink_rate
/-- info: 'Navier.Semantics.Dissolution.surfaceRadius_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceRadius_add
/-- info: 'Navier.Semantics.Dissolution.surfaceRadius_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceRadius_strictAnti
/-- info: 'Navier.Semantics.Dissolution.surfaceSink_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceSink_strictAnti
/-- info: 'Navier.Semantics.Dissolution.surfaceSink_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceSink_antitone
/-- info: 'Navier.Semantics.Dissolution.surfaceSink_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceSink_pos
/-- info: 'Navier.Semantics.Dissolution.surfaceExtinction_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceExtinction_pos
/-- info: 'Navier.Semantics.Dissolution.surfaceRadius_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceRadius_extinction
/-- info: 'Navier.Semantics.Dissolution.surfaceSink_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceSink_extinction
/-- info: 'Navier.Semantics.Dissolution.surfaceSink_before_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceSink_before_extinction
/-- info: 'Navier.Semantics.Dissolution.surfaceSink_firstCrossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceSink_firstCrossing
/-- info: 'Navier.Semantics.Dissolution.diffusionSquare_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.diffusionSquare_hasDerivAt
/-- info: 'Navier.Semantics.Dissolution.diffusionRadius_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.diffusionRadius_hasDerivAt
/-- info: 'Navier.Semantics.Dissolution.diffusionSink_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.diffusionSink_hasDerivAt
/-- info: 'Navier.Semantics.Dissolution.diffusionSink_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.diffusionSink_rate
/-- info: 'Navier.Semantics.Dissolution.diffusionSquare_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.diffusionSquare_add
/-- info: 'Navier.Semantics.Dissolution.diffusionSquare_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.diffusionSquare_strictAnti
/-- info: 'Navier.Semantics.Dissolution.diffusionSink_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.diffusionSink_antitone
/-- info: 'Navier.Semantics.Dissolution.diffusionExtinction_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.diffusionExtinction_pos
/-- info: 'Navier.Semantics.Dissolution.diffusionSquare_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.diffusionSquare_extinction
/-- info: 'Navier.Semantics.Dissolution.diffusionSink_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.diffusionSink_extinction
/-- info: 'Navier.Semantics.Dissolution.diffusionSink_before_extinction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.diffusionSink_before_extinction
/-- info: 'Navier.Semantics.Dissolution.diffusionSink_firstCrossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.diffusionSink_firstCrossing
/-- info: 'Navier.Semantics.Dissolution.exp_third_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.exp_third_cube
/-- info: 'Navier.Semantics.Dissolution.exp_third_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.exp_third_square
/-- info: 'Navier.Semantics.Dissolution.firstOrderRadius_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstOrderRadius_stock
/-- info: 'Navier.Semantics.Dissolution.firstOrderRadius_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstOrderRadius_add
/-- info: 'Navier.Semantics.Dissolution.firstOrderRadius_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstOrderRadius_strictAnti
/-- info: 'Navier.Semantics.Dissolution.firstOrderSlip_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstOrderSlip_hasDerivAt
/-- info: 'Navier.Semantics.Dissolution.firstOrderSlip_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstOrderSlip_add
/-- info: 'Navier.Semantics.Dissolution.surfaceSlip_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceSlip_hasDerivAt
/-- info: 'Navier.Semantics.Dissolution.surfaceSlip_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceSlip_add
/-- info: 'Navier.Semantics.Dissolution.surfaceSlip_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceSlip_eq
/-- info: 'Navier.Semantics.Dissolution.diffusionSlip_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.diffusionSlip_hasDerivAt
/-- info: 'Navier.Semantics.Dissolution.diffusionRadius_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.diffusionRadius_sq
/-- info: 'Navier.Semantics.Dissolution.diffusionSlip_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.diffusionSlip_add
/-- info: 'Navier.Semantics.Dissolution.oracle_firstOrder_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.oracle_firstOrder_extinction
/-- info: 'Navier.Semantics.Dissolution.exp_log_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.exp_log_five
/-- info: 'Navier.Semantics.Dissolution.oracle_firstOrder_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.oracle_firstOrder_stock
/-- info: 'Navier.Semantics.Dissolution.oracle_firstOrder_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.oracle_firstOrder_position
/-- info: 'Navier.Semantics.Dissolution.oracle_surface_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.oracle_surface_extinction
/-- info: 'Navier.Semantics.Dissolution.oracle_surface_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.oracle_surface_stock
/-- info: 'Navier.Semantics.Dissolution.oracle_surface_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.oracle_surface_position
/-- info: 'Navier.Semantics.Dissolution.oracle_diffusion_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.oracle_diffusion_extinction
/-- info: 'Navier.Semantics.Dissolution.oracle_diffusion_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.oracle_diffusion_square
/-- info: 'Navier.Semantics.Dissolution.oracle_diffusion_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.oracle_diffusion_position
/-- info: 'Navier.Semantics.Dissolution.Law.firstCrossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Law.firstCrossing
/-- info: 'Navier.Semantics.Dissolution.Law.threshold_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Law.threshold_le_iff
/-- info: 'Navier.Semantics.Dissolution.Law.threshold_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Law.threshold_lt_iff
/-- info: 'Navier.Semantics.Dissolution.Law.level_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Law.level_le
/-- info: 'Navier.Semantics.Dissolution.Material.cube_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Material.cube_mono
/-- info: 'Navier.Semantics.Dissolution.Material.cube_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Material.cube_injective
/-- info: 'Navier.Semantics.Dissolution.firstOrderLaw_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstOrderLaw_stock
/-- info: 'Navier.Semantics.Dissolution.surfaceLaw_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceLaw_stock
/-- info: 'Navier.Semantics.Dissolution.diffusionLaw_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.diffusionLaw_stock
/-- info: 'Navier.Semantics.Dissolution.firstOrderLaw_stock_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstOrderLaw_stock_threshold
/-- info: 'Navier.Semantics.Dissolution.surfaceLaw_stock_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.surfaceLaw_stock_threshold
/-- info: 'Navier.Semantics.Dissolution.diffusionLaw_stock_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.diffusionLaw_stock_threshold
/-- info: 'Navier.Semantics.Dissolution.move_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.move_zero
/-- info: 'Navier.Semantics.Dissolution.move_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.move_add
/-- info: 'Navier.Semantics.Dissolution.advance_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.advance_zero
/-- info: 'Navier.Semantics.Dissolution.advance_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.advance_add
/-- info: 'Navier.Semantics.Dissolution.evolve_preserves_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.evolve_preserves_total
/-- info: 'Navier.Semantics.Dissolution.dissolved_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.dissolved_ledger
/-- info: 'Navier.Semantics.Dissolution.dissolved_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.dissolved_monotone
/-- info: 'Navier.Semantics.Dissolution.total_conserved_by_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.total_conserved_by_reset
/-- info: 'Navier.Semantics.Dissolution.reset_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.reset_residual
/-- info: 'Navier.Semantics.Dissolution.reset_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.reset_valid
/-- info: 'Navier.Semantics.Dissolution.valid_advance_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.valid_advance_iff
/-- info: 'Navier.Semantics.Dissolution.dissolving_advance_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.dissolving_advance_iff
/-- info: 'Navier.Semantics.Dissolution.segment_iff_before_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.segment_iff_before_extinction
/-- info: 'Navier.Semantics.Dissolution.segment_exists_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.segment_exists_iff
/-- info: 'Navier.Semantics.Dissolution.segment_iff_released' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.segment_iff_released
/-- info: 'Navier.Semantics.Dissolution.no_flow_after_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.no_flow_after_extinction
/-- info: 'Navier.Semantics.Dissolution.arrival_at_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.arrival_at_extinction
/-- info: 'Navier.Semantics.Dissolution.extinction_firstCrossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.extinction_firstCrossing
/-- info: 'Navier.Semantics.Dissolution.extinction_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.extinction_action
/-- info: 'Navier.Semantics.Dissolution.no_second_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.no_second_extinction
/-- info: 'Navier.Semantics.Dissolution.no_delay_when_extinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.no_delay_when_extinct
/-- info: 'Navier.Semantics.Dissolution.path_to_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.path_to_extinction
/-- info: 'Navier.Semantics.Dissolution.strang_mass_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.strang_mass_ledger
/-- info: 'Navier.Semantics.Dissolution.split_mass_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.split_mass_ledger
/-- info: 'Navier.Semantics.Dissolution.split_field_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.split_field_nonnegative
/-- info: 'Navier.Semantics.Dissolution.splitExtinguish_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.splitExtinguish_mass
/-- info: 'Navier.Semantics.Dissolution.splitExtinguish_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.splitExtinguish_nonnegative
/-- info: 'Navier.Semantics.Dissolution.flow_eq_propagator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.flow_eq_propagator
/-- info: 'Navier.Semantics.Dissolution.propagator_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.propagator_add
/-- info: 'Navier.Semantics.Dissolution.propagator_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.propagator_continuous
/-- info: 'Navier.Semantics.Dissolution.propagator_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.propagator_mass
/-- info: 'Navier.Semantics.Dissolution.propagator_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.propagator_nonnegative
/-- info: 'Navier.Semantics.Dissolution.deposit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.deposit_eq
/-- info: 'Navier.Semantics.Dissolution.weights_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.weights_sum
/-- info: 'Navier.Semantics.Dissolution.weights_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.weights_nonnegative
/-- info: 'Navier.Semantics.Dissolution.weights_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.weights_norm
/-- info: 'Navier.Semantics.Dissolution.measurable_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.measurable_coordinate
/-- info: 'Navier.Semantics.Dissolution.measurable_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.measurable_weights
/-- info: 'Navier.Semantics.Dissolution.track_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.track_move
/-- info: 'Navier.Semantics.Dissolution.continuous_track' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.continuous_track
/-- info: 'Navier.Semantics.Dissolution.density_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.density_move
/-- info: 'Navier.Semantics.Dissolution.measurable_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.measurable_density
/-- info: 'Navier.Semantics.Dissolution.density_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.density_norm
/-- info: 'Navier.Semantics.Dissolution.integrand_intervalIntegrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.integrand_intervalIntegrable
/-- info: 'Navier.Semantics.Dissolution.duhamel_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.duhamel_add
/-- info: 'Navier.Semantics.Dissolution.duhamel_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.duhamel_zero
/-- info: 'Navier.Semantics.Dissolution.duhamel_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.duhamel_mass
/-- info: 'Navier.Semantics.Dissolution.duhamel_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.duhamel_nonnegative
/-- info: 'Navier.Semantics.Dissolution.Coupled.advance_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Coupled.advance_zero
/-- info: 'Navier.Semantics.Dissolution.Coupled.advance_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Coupled.advance_add
/-- info: 'Navier.Semantics.Dissolution.Coupled.advance_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Coupled.advance_valid
/-- info: 'Navier.Semantics.Dissolution.Coupled.advance_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Coupled.advance_total
/-- info: 'Navier.Semantics.Dissolution.Coupled.segment_iff_before_extinction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Coupled.segment_iff_before_extinction
/-- info: 'Navier.Semantics.Dissolution.Coupled.segment_iff_released' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Coupled.segment_iff_released
/-- info: 'Navier.Semantics.Dissolution.Coupled.segment_preserves_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Coupled.segment_preserves_total
/-- info: 'Navier.Semantics.Dissolution.Coupled.total_conserved_by_reset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Coupled.total_conserved_by_reset
/-- info: 'Navier.Semantics.Dissolution.Coupled.reset_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Coupled.reset_valid
/-- info: 'Navier.Semantics.Dissolution.Coupled.reset_moves_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Coupled.reset_moves_threshold
/-- info: 'Navier.Semantics.Dissolution.Coupled.no_flow_after_extinction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Coupled.no_flow_after_extinction
/-- info: 'Navier.Semantics.Dissolution.Coupled.arrival_at_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Coupled.arrival_at_extinction
/-- info: 'Navier.Semantics.Dissolution.Coupled.extinction_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Coupled.extinction_action
/-- info: 'Navier.Semantics.Dissolution.Coupled.no_second_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Coupled.no_second_extinction
/-- info: 'Navier.Semantics.Dissolution.Coupled.path_to_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Coupled.path_to_extinction

/-- info: 'Navier.Semantics.Dissolution.firstCrossing_iff_minerva' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.firstCrossing_iff_minerva
/-- info: 'Navier.Semantics.Dissolution.Law.extinction_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.Law.extinction_threshold
/-- info: 'Navier.Semantics.Dissolution.split_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Dissolution.split_valid
