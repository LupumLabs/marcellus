import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Endpoints of the three-coordinate restart experiment

The hidden damping is the identity, with zero active motion. On the first
window [0, log 2] the three coordinate owners measure (3/16) zᵢ². On the
following window [log 2, log 4] the owner (I − 11ᵀ/3)/2 measures the sum of
the three squared pairwise differences divided by 64. We work with these
integrated rational coefficients and independent closed analog error bounds.
-/

namespace Mhd.RestartObservationBounds

open Matrix
open scoped BigOperators

noncomputable section

abbrev State := Fin 3 → ℝ
abbrev Moment := Matrix (Fin 3) (Fin 3) ℝ

/-- One direct meter reported 3/16 with absolute error at most 3ρ/16. -/
def Meter (ρ squared : ℝ) : Prop := |3 * squared / 16 - 3 / 16| ≤ 3 * ρ / 16

/-- The entire simultaneous observation and its physical energy prior. -/
def Physical (ρ : ℝ) (z : State) : Prop :=
  (∀ i, Meter ρ ((z i) ^ 2)) ∧ (∑ i, (z i) ^ 2) / 2 ≤ 3 * (1 + ρ) / 2

/-- Forecast heat in energy units for the owner assigned half the plane projection. -/
def ownerHeat (z : State) : ℝ :=
  ((z 0 - z 1) ^ 2 + (z 1 - z 2) ^ 2 + (z 2 - z 0) ^ 2) / 64

private theorem decay_window (a b : ℝ) :
    (∫ t in a..b, Real.exp (-2 * t)) = (Real.exp (-2 * a) - Real.exp (-2 * b)) / 2 := by
  have h := intervalIntegral.mul_integral_comp_mul_left (a := a) (b := b) (f := Real.exp) (-2)
  rw [integral_exp] at h
  linarith only [h]

private theorem decay_at_log {x : ℝ} (hx : 0 < x) :
    Real.exp (-2 * Real.log x) = (x ^ 2)⁻¹ := by
  rw [show -2 * Real.log x = -(Real.log x + Real.log x) by ring,
    Real.exp_neg, Real.exp_add, Real.exp_log hx, sq]

/-- Both rational coefficients come from the specified windows on the original clock. -/
theorem logarithmic_window_factors :
    (∫ t in (0 : ℝ)..Real.log 2, Real.exp (-2 * t)) = 3 / 8 ∧
    (∫ t in Real.log 2..Real.log 4, Real.exp (-2 * t)) = 3 / 32 := by
  constructor
  · rw [decay_window, decay_at_log (x := 2) (by norm_num)]
    norm_num
  · rw [decay_window, decay_at_log (x := 2) (by norm_num), decay_at_log (x := 4) (by norm_num)]
    norm_num

/-- The coordinate and owner powers of the freely decaying state give the
readings and forecast below. The owner operator is half the orthogonal
projector I − 11ᵀ/3. -/
theorem integrated_heats (z : State) :
    (∀ i, (∫ t in (0 : ℝ)..Real.log 2, Real.exp (-2 * t) * ((z i) ^ 2 / 2)) =
      3 * (z i) ^ 2 / 16) ∧
    (∫ t in Real.log 2..Real.log 4, Real.exp (-2 * t) *
      (((∑ i, (z i) ^ 2) - (∑ i, z i) ^ 2 / 3) / 2)) = ownerHeat z := by
  constructor
  · intro i
    rw [intervalIntegral.integral_mul_const, logarithmic_window_factors.1]
    ring
  · rw [intervalIntegral.integral_mul_const, logarithmic_window_factors.2]
    simp only [Fin.sum_univ_three, ownerHeat]
    ring

theorem meter_iff (ρ squared : ℝ) :
    Meter ρ squared ↔ 1 - ρ ≤ squared ∧ squared ≤ 1 + ρ := by
  rw [Meter, abs_le]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-- Two actual signed restarts at opposite endpoints. -/
def equalSigns (B : ℝ) : State := fun _ ↦ B

def mixedSigns (B : ℝ) : State := ![B, B, -B]

private theorem corner_physical {ρ B : ℝ} (hρ : 0 ≤ ρ) (hB : B ^ 2 = 1 + ρ)
    {z : State} (hz : ∀ i, (z i) ^ 2 = B ^ 2) : Physical ρ z := by
  constructor
  · intro i
    rw [meter_iff, hz i, hB]
    exact ⟨by linarith, le_rfl⟩
  · rw [Fin.sum_univ_three, hz 0, hz 1, hz 2, hB]
    linarith

theorem equalSigns_physical {ρ B : ℝ} (hρ : 0 ≤ ρ) (hB : B ^ 2 = 1 + ρ) :
    Physical ρ (equalSigns B) :=
  corner_physical hρ hB (fun _ ↦ rfl)

theorem mixedSigns_physical {ρ B : ℝ} (hρ : 0 ≤ ρ) (hB : B ^ 2 = 1 + ρ) :
    Physical ρ (mixedSigns B) := by
  apply corner_physical hρ hB
  intro i
  fin_cases i <;> simp [mixedSigns, cons_val_two]

@[simp] theorem heat_equalSigns (B : ℝ) : ownerHeat (equalSigns B) = 0 := by
  simp [ownerHeat, equalSigns]

@[simp] theorem heat_mixedSigns (B : ℝ) : ownerHeat (mixedSigns B) = B ^ 2 / 8 := by
  simp [ownerHeat, mixedSigns, cons_val_two]
  ring

private theorem ordered_distance_bound {a b c B : ℝ}
    (ha : -B ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ B) :
    (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 ≤ 8 * B ^ 2 := by
  have width : (c - a) ^ 2 ≤ (2 * B) ^ 2 :=
    (sq_le_sq₀ (by linarith) (by linarith)).2 (by linarith)
  nlinarith only [width, mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc)]

private theorem cube_distance_bound {a b c B : ℝ}
    (ha : -B ≤ a ∧ a ≤ B) (hb : -B ≤ b ∧ b ≤ B) (hc : -B ≤ c ∧ c ≤ B) :
    (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 ≤ 8 * B ^ 2 := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ordered_distance_bound ha.1 hab hbc hc.2
    · rcases le_total a c with hac | hca
      · linarith only [ordered_distance_bound ha.1 hac hcb hb.2]
      · linarith only [ordered_distance_bound hc.1 hca hab hb.2]
  · rcases le_total a c with hac | hca
    · linarith only [ordered_distance_bound hb.1 hba hac hc.2]
    · rcases le_total b c with hbc | hcb
      · linarith only [ordered_distance_bound hb.1 hbc hca ha.2]
      · linarith only [ordered_distance_bound hc.1 hcb hba ha.2]

/-- Both bounds are attained by the signed restarts above, even for nonzero noise. -/
theorem physical_bounds {ρ B : ℝ} (hB : 0 ≤ B) (hBsq : B ^ 2 = 1 + ρ)
    {z : State} (hz : Physical ρ z) : 0 ≤ ownerHeat z ∧ ownerHeat z ≤ B ^ 2 / 8 := by
  have bound (i : Fin 3) : -B ≤ z i ∧ z i ≤ B := by
    apply abs_le_of_sq_le_sq' _ hB
    rw [hBsq]
    exact ((meter_iff _ _).mp (hz.1 i)).2
  unfold ownerHeat
  constructor
  · linarith only [sq_nonneg (z 0 - z 1), sq_nonneg (z 1 - z 2), sq_nonneg (z 2 - z 0)]
  · linarith only [cube_distance_bound (bound 0) (bound 1) (bound 2)]

theorem exact_fiber_iff (z : State) :
    Physical 0 z ↔ ∀ i, z i = 1 ∨ z i = -1 := by
  constructor
  · intro hz i
    apply sq_eq_one_iff.mp
    have ⟨lo, hi⟩ := (meter_iff _ _).mp (hz.1 i)
    linarith
  · intro hz
    exact corner_physical (B := 1) le_rfl (by norm_num) (fun i ↦ by
      simpa using sq_eq_one_iff.mpr (hz i))

/-- The image on this fiber consists of exactly two heat values. -/
theorem exact_heat_values {z : State} (hz : Physical 0 z) :
    ownerHeat z = 0 ∨ ownerHeat z = 1 / 8 := by
  have h := (exact_fiber_iff z).mp hz
  rcases h 0 with h₀ | h₀ <;> rcases h 1 with h₁ | h₁ <;> rcases h 2 with h₂ | h₂ <;>
    norm_num [ownerHeat, h₀, h₁, h₂]

/-- Closed absolute tolerance for any scalar candidate on the exact transcript. -/
theorem exact_tolerance_iff (s τ : ℝ) :
    (∀ z, Physical 0 z → |ownerHeat z - s| ≤ τ) ↔ |0 - s| ≤ τ ∧ |1 / 8 - s| ≤ τ := by
  constructor
  · intro h
    constructor
    · simpa using h (equalSigns 1) (equalSigns_physical le_rfl (by norm_num))
    · simpa using h (mixedSigns 1) (mixedSigns_physical le_rfl (by norm_num))
  · rintro ⟨lo, hi⟩ z hz
    rcases exact_heat_values hz with h | h
    · rwa [h]
    · rwa [h]

theorem exact_midpoint : ∀ z, Physical 0 z → |ownerHeat z - 1 / 16| ≤ 1 / 16 := by
  rw [exact_tolerance_iff]
  norm_num

theorem scalar_radius_lower {s τ : ℝ} (h : ∀ z, Physical 0 z → |ownerHeat z - s| ≤ τ) :
    1 / 16 ≤ τ := by
  obtain ⟨lo, hi⟩ := (exact_tolerance_iff _ _).mp h
  linarith only [(abs_le.mp lo).1, (abs_le.mp hi).2]

/-- At zero meter noise, requiring a physical restart doubles the scalar minimax radius. -/
theorem physical_restart_gap {z : State} (hz : Physical 0 z) :
    ∃ w, Physical 0 w ∧ |ownerHeat w - ownerHeat z| = 1 / 8 := by
  rcases exact_heat_values hz with h | h
  · refine ⟨mixedSigns 1, mixedSigns_physical le_rfl (by norm_num), ?_⟩
    norm_num [h]
  · refine ⟨equalSigns 1, equalSigns_physical le_rfl (by norm_num), ?_⟩
    norm_num [h]

/-- The rank-relaxed observation has the same three readings and trace cap. -/
def Relaxed (ρ : ℝ) (X : Moment) : Prop :=
  X.PosSemidef ∧ (∀ i, Meter ρ (X i i)) ∧ X.trace / 2 ≤ 3 * (1 + ρ) / 2

def ones : State := fun _ ↦ 1

/-- Pairing of the integrated owner matrix (3I − 11ᵀ)/64 with the lift. -/
def liftedHeat (X : Moment) : ℝ := (3 * X.trace - ones ⬝ᵥ (X *ᵥ ones)) / 64

/-- Physical vectors embed in the relaxation through their own outer product. -/
theorem physical_lifts {ρ : ℝ} {z : State} (hz : Physical ρ z) :
    Relaxed ρ (vecMulVec z z) ∧ liftedHeat (vecMulVec z z) = ownerHeat z := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · simpa only [star_trivial] using posSemidef_vecMulVec_self_star z
    · intro i
      simpa only [vecMulVec_apply, ← sq] using hz.1 i
    · simpa only [trace, diag_apply, vecMulVec_apply, ← sq] using hz.2
  · simp [liftedHeat, trace, vecMulVec_apply, ones, mulVec, dotProduct, Fin.sum_univ_three,
      ownerHeat]
    ring

theorem relaxed_upper {ρ : ℝ} {X : Moment} (hX : Relaxed ρ X) :
    liftedHeat X ≤ 9 * (1 + ρ) / 64 := by
  have hn : 0 ≤ ones ⬝ᵥ (X *ᵥ ones) := by
    simpa only [star_trivial] using hX.1.dotProduct_mulVec_nonneg ones
  unfold liftedHeat
  linarith only [hn, hX.2.2]

/-- B² times the correlation matrix with off-diagonal entries −1/2. -/
def planeMoment (B : ℝ) : Moment := Matrix.of fun i j ↦
  if i = j then B ^ 2 else -(B ^ 2) / 2

private theorem plane_form (B : ℝ) (v : State) :
    v ⬝ᵥ (planeMoment B *ᵥ v) =
      B ^ 2 * ((v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 0) ^ 2) / 2 := by
  simp +decide [planeMoment, mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem planeMoment_psd (B : ℝ) : (planeMoment B).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    by_cases h : i = j
    · subst j
      simp [planeMoment, conjTranspose_apply]
    · simp [planeMoment, conjTranspose_apply, h, Ne.symm h]
  · intro v
    rw [star_trivial, plane_form]
    exact div_nonneg (mul_nonneg (sq_nonneg B) (add_nonneg
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))) (by norm_num)

theorem planeMoment_attains {ρ B : ℝ} (hρ : 0 ≤ ρ) (hB : B ^ 2 = 1 + ρ) :
    Relaxed ρ (planeMoment B) ∧ liftedHeat (planeMoment B) = 9 * B ^ 2 / 64 := by
  constructor
  · refine ⟨planeMoment_psd B, ?_, ?_⟩
    · intro i
      rw [meter_iff]
      simp [planeMoment, hB]
      linarith
    · simp [trace, planeMoment, hB]
      linarith
  · rw [liftedHeat, plane_form]
    simp [ones, trace, planeMoment]
    ring

/-- Sharp physical and relaxed upper endpoints for the same complete record. -/
theorem noisy_endpoints {ρ B : ℝ} (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (hBsq : B ^ 2 = 1 + ρ) :
    (∀ z, Physical ρ z → 0 ≤ ownerHeat z ∧ ownerHeat z ≤ B ^ 2 / 8) ∧
    (∃ z, Physical ρ z ∧ ownerHeat z = 0) ∧
    (∃ z, Physical ρ z ∧ ownerHeat z = B ^ 2 / 8) ∧
    (∀ X, Relaxed ρ X → liftedHeat X ≤ 9 * B ^ 2 / 64) ∧
    (∃ X, Relaxed ρ X ∧ liftedHeat X = 9 * B ^ 2 / 64) := by
  refine ⟨fun _ hz ↦ physical_bounds hB hBsq hz,
    ⟨equalSigns B, equalSigns_physical hρ hBsq, heat_equalSigns B⟩,
    ⟨mixedSigns B, mixedSigns_physical hρ hBsq, heat_mixedSigns B⟩,
    fun X hX ↦ ?_, ⟨planeMoment B, planeMoment_attains hρ hBsq⟩⟩
  rw [hBsq]
  exact relaxed_upper hX

/-- At zero noise the feasible PSD optimizer strictly exceeds the closed band that
the physical scalar forecast meets. -/
theorem exact_relaxation_crosses :
    Relaxed 0 (planeMoment 1) ∧ liftedHeat (planeMoment 1) - 1 / 16 = 5 / 64 ∧
      (1 / 16 : ℝ) < 5 / 64 := by
  obtain ⟨hX, hheat⟩ := planeMoment_attains (ρ := 0) (B := 1) le_rfl (by norm_num)
  exact ⟨hX, by rw [hheat]; norm_num, by norm_num⟩

/-- Rational control with actual nonzero meter noise 25/768 and energy cap 169/96. -/
theorem positive_noise_control :
    3 * (25 / 144 : ℝ) / 16 = 25 / 768 ∧ 3 * (1 + 25 / 144 : ℝ) / 2 = 169 / 96 ∧
    (∀ z, Physical (25 / 144) z → 0 ≤ ownerHeat z ∧ ownerHeat z ≤ 169 / 1152) ∧
    (∃ z, Physical (25 / 144) z ∧ ownerHeat z = 0) ∧
    (∃ z, Physical (25 / 144) z ∧ ownerHeat z = 169 / 1152) ∧
    (∀ X, Relaxed (25 / 144) X → liftedHeat X ≤ 169 / 1024) ∧
    (∃ X, Relaxed (25 / 144) X ∧ liftedHeat X = 169 / 1024) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  convert noisy_endpoints (ρ := 25 / 144) (B := 13 / 12) (by norm_num) (by norm_num)
    (by norm_num) using 1 <;> norm_num

/-- info: 'Mhd.RestartObservationBounds.integrated_heats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integrated_heats

/-- info: 'Mhd.RestartObservationBounds.exact_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_midpoint

/-- info: 'Mhd.RestartObservationBounds.physical_restart_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms physical_restart_gap

/-- info: 'Mhd.RestartObservationBounds.physical_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms physical_lifts

/-- info: 'Mhd.RestartObservationBounds.noisy_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms noisy_endpoints

/-- info: 'Mhd.RestartObservationBounds.positive_noise_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_noise_control

end

end Mhd.RestartObservationBounds
