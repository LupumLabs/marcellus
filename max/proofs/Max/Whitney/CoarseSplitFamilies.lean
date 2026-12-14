import Max.Whitney.CoarseSplitDual
import Max.Whitney.CoarseSplitRank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FinCases

/-!
# Exact family controls for the coarse split certificates

Three two-coordinate families for coarse split comparison, including the N3 rank fixture.
The algebraic family keeps a zero kernel count while the unique split ratio of
the state `(0, 1)` grows. In the restricted profile family the state `(1, 1)` needs
`κ = n` for ratio `n`, and its ratio stays below `1 + 2κ` at fixed `κ`; other states
can exceed `1 + 2κ` (`profile_ratio_not_uniform`). The separate-field lift at
`n = 8` certifies `C = 4` for every state on `κ ∈ [1, 9/5]` and fails at `κ = 2`.
For the rank fixture `A = diag(17, 2)` with its two fine patches and exact energies,
target `C = 4` forces one coarse column, and three copies force three.
-/

namespace Max.CoarseSplitControls

open Matrix Max.MixedPairing Max.CoarseSplit
open scoped BigOperators

set_option autoImplicit false

theorem energy_two (M : Matrix (Fin 2) (Fin 2) ℚ) (x : Fin 2 → ℚ) :
    energy M x = M 0 0 * x 0 ^ 2 + (M 0 1 + M 1 0) * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
  simp [mixed, dotProduct, mulVec, Fin.sum_univ_two]
  ring

theorem column_mulVec (a b : ℚ) (y : Fin 1 → ℚ) : !![a; b] *ᵥ y = ![a * y 0, b * y 0] := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct]

section Algebraic

/-- The algebraic penalty `diag(1, e²)` with base identity. -/
def algPenalty (e : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![1, e ^ 2]

/-- Patches `span (1, 0)` and `span (1, 1)`. -/
def algPatch : Fin 2 → Matrix (Fin 2) (Fin 1) ℚ := ![!![1; 0], !![1; 1]]

theorem alg_energy (κ e : ℚ) (x : Fin 2 → ℚ) :
    energy (1 + κ • algPenalty e) x = x 0 ^ 2 + x 1 ^ 2 + κ * (x 0 ^ 2 + e ^ 2 * x 1 ^ 2) := by
  rw [energy_two]
  simp [algPenalty]
  ring

/-- The kernel count is zero for every `e ≠ 0`. -/
theorem alg_kernel_zero {e : ℚ} (he : e ≠ 0) (x : Fin 2 → ℚ) (hx : algPenalty e *ᵥ x = 0) :
    x = 0 := by
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  simp [algPenalty, mulVec_diagonal, he] at h0 h1
  ext i
  fin_cases i <;> simp [h0, h1]

/-- The unique split of `(0, 1)` costs `3 + κ (2 + e²)` against `1 + κ e²`. -/
theorem alg_split (κ e : ℚ) (y : Fin 2 → Fin 1 → ℚ) (hy : ∑ i, algPatch i *ᵥ y i = ![0, 1]) :
    ∑ i, energy (1 + κ • algPenalty e) (algPatch i *ᵥ y i) = 3 + κ * (2 + e ^ 2) ∧
      energy (1 + κ • algPenalty e) ![0, 1] = 1 + κ * e ^ 2 := by
  simp only [Fin.sum_univ_two, algPatch, Matrix.cons_val_zero, Matrix.cons_val_one,
    column_mulVec] at hy ⊢
  have h0 := congrFun hy 0
  have h1 := congrFun hy 1
  simp at h0 h1
  have hy0 : y 0 0 = -1 := by linarith
  rw [alg_energy, alg_energy, alg_energy]
  simp [hy0, h1]
  ring

/-- At `e = 1/n` and `κ = n²` the split ratio of the state `(0, 1)` is exactly `n² + 2`. -/
theorem alg_ratio {n : ℚ} (hn : n ≠ 0) :
    3 + n ^ 2 * (2 + (1 / n) ^ 2) = (n ^ 2 + 2) * (1 + n ^ 2 * (1 / n) ^ 2) := by
  field_simp
  ring

/-- The kernel count stays zero while no constant bounds the split ratio of the
state `(0, 1)`: `e = 1/n`, `κ = n²` with `n = |C| + 1`. -/
theorem alg_no_uniform_bound (C : ℚ) :
    ∃ e κ : ℚ, e ≠ 0 ∧ 1 ≤ κ ∧ ∀ y : Fin 2 → Fin 1 → ℚ, ∑ i, algPatch i *ᵥ y i = ![0, 1] →
      C * energy (1 + κ • algPenalty e) ![0, 1] <
        ∑ i, energy (1 + κ • algPenalty e) (algPatch i *ᵥ y i) := by
  have hn : (1 : ℚ) ≤ |C| + 1 := by linarith [abs_nonneg C]
  have hn0 : (|C| + 1) ≠ 0 := by linarith
  refine ⟨1 / (|C| + 1), (|C| + 1) ^ 2, by positivity, by nlinarith, fun y hy => ?_⟩
  obtain ⟨hs, ha⟩ := alg_split ((|C| + 1) ^ 2) (1 / (|C| + 1)) y hy
  rw [hs, ha, alg_ratio hn0]
  have two : 1 + (|C| + 1) ^ 2 * (1 / (|C| + 1)) ^ 2 = 2 := by
    field_simp
    ring
  rw [two]
  nlinarith [le_abs_self C, abs_nonneg C]

end Algebraic

section Profile

/-- The restricted profile penalty `b_h(a, p) = (1 - h)(p - a)² + h a²`. -/
def profilePenalty (h : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![1, -(1 - h); -(1 - h), 1 - h]

/-- Velocity mass `a²`. -/
def profileMass : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]

/-- Separate velocity and potential patches. -/
def profilePatch : Fin 2 → Matrix (Fin 2) (Fin 1) ℚ := ![!![1; 0], !![0; 1]]

theorem profile_energy (κ h : ℚ) (x : Fin 2 → ℚ) :
    energy (profileMass + κ • profilePenalty h) x =
      x 0 ^ 2 + κ * ((1 - h) * (x 1 - x 0) ^ 2 + h * x 0 ^ 2) := by
  rw [energy_two]
  simp [profileMass, profilePenalty]
  ring

/-- The kernel count is zero for `0 < h < 1`. -/
theorem profile_kernel_zero {h : ℚ} (h0 : 0 < h) (h1 : h < 1) (x : Fin 2 → ℚ)
    (hx : profilePenalty h *ᵥ x = 0) : x = 0 := by
  have e0 := congrFun hx 0
  have e1 := congrFun hx 1
  simp [profilePenalty, mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
  have hx0 : x 0 = 0 := by nlinarith
  have hx1 : x 1 = 0 := by
    have : (1 - h) * (x 1 - x 0) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · linarith
  ext i
  fin_cases i <;> simp [hx0, hx1]

/-- The unique split of `(1, 1)` costs `1 + κ (2 - h)` against `1 + κ h`. -/
theorem profile_split (κ h : ℚ) (y : Fin 2 → Fin 1 → ℚ)
    (hy : ∑ i, profilePatch i *ᵥ y i = ![1, 1]) :
    ∑ i, energy (profileMass + κ • profilePenalty h) (profilePatch i *ᵥ y i) = 1 + κ * (2 - h) ∧
      energy (profileMass + κ • profilePenalty h) ![1, 1] = 1 + κ * h := by
  simp only [Fin.sum_univ_two, profilePatch, Matrix.cons_val_zero, Matrix.cons_val_one,
    column_mulVec] at hy ⊢
  have h0 := congrFun hy 0
  have h1 := congrFun hy 1
  simp at h0 h1
  rw [profile_energy, profile_energy, profile_energy]
  simp [h0, h1]
  ring

/-- At the state `(1, 1)` with `h = 1/n`, the split ratio of `profile_split` reaches
`n` exactly when `κ ≥ n`. -/
theorem profile_ratio_iff {n κ : ℚ} (hn : 1 < n) :
    n * (1 + κ * (1 / n)) ≤ 1 + κ * (2 - 1 / n) ↔ n ≤ κ := by
  have hn0 : 0 < n := by linarith
  have key : 1 + κ * (2 - 1 / n) - n * (1 + κ * (1 / n)) = (n - 1) * (κ - n) / n := by
    field_simp
    ring
  have hpos : 0 < (n - 1) / n := div_pos (by linarith) hn0
  constructor
  · intro h
    have : 0 ≤ (n - 1) * (κ - n) / n := by linarith
    rw [mul_div_right_comm] at this
    nlinarith [(mul_nonneg_iff_of_pos_left hpos).mp this]
  · intro h
    have : 0 ≤ (n - 1) * (κ - n) / n := by
      apply div_nonneg _ hn0.le
      exact mul_nonneg (by linarith) (by linarith)
    linarith

/-- At the state `(1, 1)` and fixed `κ > 0`, the split ratio of `profile_split` stays
below `1 + 2κ` for every `h > 0`. Other states can exceed it. -/
theorem profile_fixed_contrast {κ h : ℚ} (hκ : 0 < κ) (h0 : 0 < h) :
    1 + κ * (2 - h) < (1 + 2 * κ) * (1 + κ * h) := by
  nlinarith [mul_pos hκ h0, mul_pos (mul_pos hκ hκ) h0]

/-- At the state `(1, 1)` with `h = 1/n`, the split ratio of `profile_split` is below
`2n - 1` for every `κ ≥ 0` and exceeds every smaller value at some contrast. -/
theorem profile_supremum {n : ℚ} (hn : 1 < n) :
    (∀ κ : ℚ, 0 ≤ κ → 1 + κ * (2 - 1 / n) < (2 * n - 1) * (1 + κ * (1 / n))) ∧
      ∀ ρ < 2 * n - 1, ∃ κ : ℚ, 0 ≤ κ ∧ ρ * (1 + κ * (1 / n)) < 1 + κ * (2 - 1 / n) := by
  have hn0 : 0 < n := by linarith
  refine ⟨fun κ hκ => ?_, fun ρ hρ => ?_⟩
  · have key : (2 * n - 1) * (1 + κ * (1 / n)) - (1 + κ * (2 - 1 / n)) = 2 * n - 2 := by
      field_simp
      ring
    linarith
  · set g := 2 - 1 / n - ρ / n
    have hg : 0 < g := by
      have : ρ / n < (2 * n - 1) / n := div_lt_div_of_pos_right hρ hn0
      have e : (2 * n - 1) / n = 2 - 1 / n := by field_simp
      simp only [g]
      linarith
    refine ⟨(|ρ| + 1) / g, by positivity, ?_⟩
    have cancel : (|ρ| + 1) / g * g = |ρ| + 1 := div_mul_cancel₀ _ hg.ne'
    have key : 1 + (|ρ| + 1) / g * (2 - 1 / n) - ρ * (1 + (|ρ| + 1) / g * (1 / n)) =
        1 - ρ + (|ρ| + 1) / g * g := by
      simp only [g]
      ring
    linarith [le_abs_self ρ]

/-- Regression: the profile bound `1 + 2κ` is proved at the state `(1, 1)` and does not extend
uniformly to all states. At `κ = 1` and `h = 1/16` the state `(1, 3/2)` has unique split cost
`263/64` against assembled energy `83/64`, ratio `263/83 > 3 = 1 + 2κ`. Other states may still
meet the bound. -/
theorem profile_ratio_not_uniform (y : Fin 2 → Fin 1 → ℚ)
    (hy : ∑ i, profilePatch i *ᵥ y i = ![1, 3 / 2]) :
    ∑ i, energy (profileMass + (1 : ℚ) • profilePenalty (1 / 16)) (profilePatch i *ᵥ y i) =
        263 / 64 ∧
      energy (profileMass + (1 : ℚ) • profilePenalty (1 / 16)) ![1, 3 / 2] = 83 / 64 ∧
      (1 + 2 * 1) * (83 / 64 : ℚ) < 263 / 64 := by
  simp only [Fin.sum_univ_two, profilePatch, Matrix.cons_val_zero, Matrix.cons_val_one,
    column_mulVec] at hy ⊢
  have h0 := congrFun hy 0
  have h1 := congrFun hy 1
  simp at h0 h1
  rw [profile_energy, profile_energy, profile_energy]
  simp [h0, h1]
  norm_num

/-- Separate-field lifts. -/
def profileLifts : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := ![!![1, 0; 0, 0], !![0, 0; 0, 1]]

/-- Slack replays of `C = 4` at `n = 8` for contrasts `1` and `9/5`. -/
theorem profile_replays :
    slackReplay 4 (profileMass + (1 : ℚ) • profilePenalty (1 / 8)) profileLifts
        !![1, -7/12; 0, 1] ![6, 7/12] = true ∧
      slackReplay 4 (profileMass + (9 / 5 : ℚ) • profilePenalty (1 / 8)) profileLifts
        !![1, -3/4] ![42/5] = true := by
  decide +kernel

/-- The interval lemma certifies the form inequality for `C = 4` on all of `[1, 9/5]`.
This is a Gram statement, not a split; `profile_interval_split` adds landing and
reconstruction. -/
theorem profile_interval {κ : ℚ} (h₁ : 1 ≤ κ) (h₂ : κ ≤ 9 / 5) :
    EnergyLe (liftGram (profileMass + κ • profilePenalty (1 / 8)) profileLifts)
      ((4 : ℚ) • (profileMass + κ • profilePenalty (1 / 8))) :=
  slack_interval h₁ h₂ (slackReplay_sound profile_replays.1) (slackReplay_sound profile_replays.2)

/-- The separate-field lifts land in their patch images. -/
theorem profile_lifts_land (i : Fin 2) (x : Fin 2 → ℚ) :
    profileLifts i *ᵥ x ∈ LinearMap.range (profilePatch i).mulVecLin := by
  fin_cases i
  · refine ⟨![x 0], ?_⟩
    rw [Matrix.mulVecLin_apply]
    ext j
    fin_cases j <;> simp [profileLifts, profilePatch, mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨![x 1], ?_⟩
    rw [Matrix.mulVecLin_apply]
    ext j
    fin_cases j <;> simp [profileLifts, profilePatch, mulVec, dotProduct, Fin.sum_univ_two]

theorem profile_interval_lift :
    IntervalLift profileMass (profilePenalty (1 / 8))
      (fun i => LinearMap.range (profilePatch i).mulVecLin) profileLifts 4 1 (9 / 5) :=
  IntervalLift.of_replays (by decide +kernel) profile_lifts_land profile_replays.1
    profile_replays.2

/-- The interval fixture certifies a split: for every state and `κ ∈ [1, 9/5]` each
lifted piece lies in its patch image, the pieces sum to the state, and they cost at
most `4` times its energy. -/
theorem profile_interval_split {κ : ℚ} (h₁ : 1 ≤ κ) (h₂ : κ ≤ 9 / 5) (x : Fin 2 → ℚ) :
    (∀ i, profileLifts i *ᵥ x ∈ LinearMap.range (profilePatch i).mulVecLin) ∧
      ∑ i, profileLifts i *ᵥ x = x ∧
      ∑ i, energy (profileMass + κ • profilePenalty (1 / 8)) (profileLifts i *ᵥ x) ≤
        4 * energy (profileMass + κ • profilePenalty (1 / 8)) x :=
  profile_interval_lift.stable_split h₁ h₂ x

/-- The separate-field lifts in swapped order. -/
def swappedLifts : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := ![profileLifts 1, profileLifts 0]

/-- Regression: swapping the lifts keeps both endpoint replays, `Σ Lᵢ = 1` and the
interval form inequality, because the lifted Gram is a sum, yet the second lift maps
`(1, 0)` outside the second patch image. Only landing rejects it. -/
theorem profile_swapped_lifts :
    slackReplay 4 (profileMass + (1 : ℚ) • profilePenalty (1 / 8)) swappedLifts
        !![1, -7/12; 0, 1] ![6, 7/12] = true ∧
      slackReplay 4 (profileMass + (9 / 5 : ℚ) • profilePenalty (1 / 8)) swappedLifts
        !![1, -3/4] ![42/5] = true ∧
      ∑ i, swappedLifts i = 1 ∧
      (∀ κ : ℚ, 1 ≤ κ → κ ≤ 9 / 5 →
        EnergyLe (liftGram (profileMass + κ • profilePenalty (1 / 8)) swappedLifts)
          ((4 : ℚ) • (profileMass + κ • profilePenalty (1 / 8)))) ∧
      swappedLifts 1 *ᵥ ![1, 0] = ![1, 0] ∧
      swappedLifts 1 *ᵥ ![1, 0] ∉ LinearMap.range (profilePatch 1).mulVecLin := by
  have hr : slackReplay 4 (profileMass + (1 : ℚ) • profilePenalty (1 / 8)) swappedLifts
        !![1, -7/12; 0, 1] ![6, 7/12] = true ∧
      slackReplay 4 (profileMass + (9 / 5 : ℚ) • profilePenalty (1 / 8)) swappedLifts
        !![1, -3/4] ![42/5] = true ∧
      ∑ i, swappedLifts i = 1 ∧ swappedLifts 1 *ᵥ ![1, 0] = ![1, 0] := by
    decide +kernel
  obtain ⟨h₁, h₂, hSum, hMap⟩ := hr
  refine ⟨h₁, h₂, hSum, fun κ a b => slack_interval a b (slackReplay_sound h₁)
    (slackReplay_sound h₂), hMap, ?_⟩
  rw [hMap]
  rintro ⟨y, hy⟩
  have := congrFun hy 0
  simp [profilePatch, mulVec, dotProduct] at this

/-- The slack determinant is `-(7/8) κ (5κ - 9)`. -/
theorem profile_slack_det (κ : ℚ) :
    ((4 : ℚ) • (profileMass + κ • profilePenalty (1 / 8)) -
        liftGram (profileMass + κ • profilePenalty (1 / 8)) profileLifts).det =
      -(7 / 8) * κ * (5 * κ - 9) := by
  rw [det_fin_two]
  simp [liftGram, profileLifts, profileMass, profilePenalty, Fin.sum_univ_two, Matrix.mul_apply]
  ring

/-- The same certificate fails at `κ = 2`, witnessed by `(7, 9)` with slack `-63/4`. -/
theorem profile_extrapolation_fails :
    energy ((4 : ℚ) • (profileMass + (2 : ℚ) • profilePenalty (1 / 8)) -
        liftGram (profileMass + (2 : ℚ) • profilePenalty (1 / 8)) profileLifts) ![7, 9] =
        -63 / 4 ∧
      ¬ EnergyLe (liftGram (profileMass + (2 : ℚ) • profilePenalty (1 / 8)) profileLifts)
        ((4 : ℚ) • (profileMass + (2 : ℚ) • profilePenalty (1 / 8))) := by
  have h : energy ((4 : ℚ) • (profileMass + (2 : ℚ) • profilePenalty (1 / 8)) -
      liftGram (profileMass + (2 : ℚ) • profilePenalty (1 / 8)) profileLifts) ![7, 9] =
      -63 / 4 := by
    decide +kernel
  refine ⟨h, fun hle => ?_⟩
  have := ((energyLe_iff_slack _ _).1 hle) ![7, 9]
  rw [h] at this
  norm_num at this

end Profile

section RankFixture

/-- The rank fixture operator `A = diag(17, 2)`. -/
def rankBase : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![17, 2]

/-- Fine patches `span (1, 0)` and `span (1, 1)`. -/
def rankPatch : Fin 2 → Matrix (Fin 2) (Fin 1) ℚ := ![!![1; 0], !![1; 1]]

/-- Inverses of the injected Grams `17` and `19`. -/
def rankInverse : Fin 2 → Matrix (Fin 1) (Fin 1) ℚ := ![!![1/17], !![1/19]]

def rankWitness : Matrix (Fin 2) (Fin 1) ℚ := !![0; 1]

/-- The exact patch inverse `H`, the shifted form `A H A - A/4` and its compression. -/
theorem rank_fixture :
    (∀ i, ((rankPatch i)ᵀ * rankBase * rankPatch i) * rankInverse i = 1) ∧
    ∑ i, rankPatch i * rankInverse i * (rankPatch i)ᵀ = !![36/323, 1/19; 1/19, 1/19] ∧
    rankBase * (∑ i, rankPatch i * rankInverse i * (rankPatch i)ᵀ) * rankBase -
        (1 / 4 : ℚ) • rankBase = !![2125/76, 34/19; 34/19, -11/38] ∧
    rankWitnessᵀ * (rankBase * (∑ i, rankPatch i * rankInverse i * (rankPatch i)ᵀ) * rankBase -
        (1 / 4 : ℚ) • rankBase) * rankWitness = !![-11/38] := by
  decide +kernel

theorem rank_shifted_det : (!![2125/76, 34/19; 34/19, -11/38] : Matrix (Fin 2) (Fin 2) ℚ).det =
    -1717 / 152 := by
  rw [det_fin_two]
  norm_num

theorem energy_neg_scalar {d : Type*} [Fintype d] [DecidableEq d] {a : ℚ} (ha : 0 < a)
    (c : d → ℚ) (hc : c ≠ 0) : energy ((-a) • (1 : Matrix d d ℚ)) c < 0 := by
  have hpos : 0 < c ⬝ᵥ c := by
    rcases (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (c i)).eq_or_lt
      with h | h
    · exact absurd (dotProduct_self_eq_zero.mp h.symm) hc
    · exact h
  have e : energy ((-a) • (1 : Matrix d d ℚ)) c = -a * (c ⬝ᵥ c) := by
    rw [energy_smul_matrix]
    simp [mixed]
  rw [e]
  nlinarith

theorem rankBase_symm : rankBase.IsSymm := by
  unfold Matrix.IsSymm
  decide +kernel

theorem rankBase_nonneg : QuadraticNonnegative rankBase := fun x => by
  rw [energy_two]
  simp [rankBase]
  positivity

/-- N3 on the fixture: at this operator, with these two fine patches only, splits of
some `v` in the `e₂` direction cost more than `4 a(v)`, so this patch system needs at
least one coarse column for `C = 4`. -/
theorem rank_fixture_obstruction :
    ∃ c : Fin 1 → ℚ, c ≠ 0 ∧
      ∀ y : Fin 2 → Fin 1 → ℚ, ∑ i, rankPatch i *ᵥ y i = rankWitness *ᵥ c →
        energy rankBase (rankWitness *ᵥ c) < 1 / 4 * ∑ i, energy rankBase (rankPatch i *ᵥ y i) := by
  obtain ⟨hInv, -, -, hComp⟩ := rank_fixture
  obtain ⟨c, hc, -, h⟩ := rank_obstruction_of_inverse rankBase rankBase_symm rankBase_nonneg
    rankPatch rankInverse hInv rankWitness (t := 1 / 4) (by norm_num)
    (fun c hc => by
      rw [hComp, show (!![-11/38] : Matrix (Fin 1) (Fin 1) ℚ) = (-(11 / 38 : ℚ)) • 1 by
        decide +kernel]
      exact energy_neg_scalar (by norm_num) c hc)
    (0 : Matrix (Fin 2) (Fin 0) ℚ) (by simp)
  refine ⟨c, hc, fun y hy => ?_⟩
  have := h 0 y (by simpa using hy)
  have h0 : energy rankBase (0 : Fin 2 → ℚ) = 0 := by simp [mixed]
  simpa [h0] using this

/-- Three disjoint copies. -/
def tripleBase : Matrix (Fin 6) (Fin 6) ℚ := diagonal ![17, 2, 17, 2, 17, 2]

def triplePatch : Fin 6 → Matrix (Fin 6) (Fin 1) ℚ :=
  ![!![1; 0; 0; 0; 0; 0], !![1; 1; 0; 0; 0; 0], !![0; 0; 1; 0; 0; 0], !![0; 0; 1; 1; 0; 0],
    !![0; 0; 0; 0; 1; 0], !![0; 0; 0; 0; 1; 1]]

def tripleInverse : Fin 6 → Matrix (Fin 1) (Fin 1) ℚ :=
  ![!![1/17], !![1/19], !![1/17], !![1/19], !![1/17], !![1/19]]

/-- The columns `e₂, e₄, e₆`. -/
def tripleWitness : Matrix (Fin 6) (Fin 3) ℚ :=
  !![0, 0, 0; 1, 0, 0; 0, 0, 0; 0, 1, 0; 0, 0, 0; 0, 0, 1]

theorem triple_fixture :
    (∀ i, ((triplePatch i)ᵀ * tripleBase * triplePatch i) * tripleInverse i = 1) ∧
    tripleWitnessᵀ * (tripleBase * (∑ i, triplePatch i * tripleInverse i * (triplePatch i)ᵀ) *
        tripleBase - (1 / 4 : ℚ) • tripleBase) * tripleWitness = (-(11 / 38 : ℚ)) • 1 := by
  decide +kernel

/-- Three copies: at this operator and for these six fine patches, every coarse image
of at most two columns, of any support, misses decomposition constant `4`. -/
theorem triple_rank_obstruction (J₀ : Matrix (Fin 6) (Fin 2) ℚ) :
    ∃ c : Fin 3 → ℚ, c ≠ 0 ∧ (J₀ᵀ * tripleBase) *ᵥ (tripleWitness *ᵥ c) = 0 ∧
      ∀ (y₀ : Fin 2 → ℚ) (y : Fin 6 → Fin 1 → ℚ),
        J₀ *ᵥ y₀ + ∑ i, triplePatch i *ᵥ y i = tripleWitness *ᵥ c →
        energy tripleBase (tripleWitness *ᵥ c) <
          1 / 4 * (energy tripleBase (J₀ *ᵥ y₀) + ∑ i, energy tripleBase (triplePatch i *ᵥ y i)) := by
  obtain ⟨hInv, hComp⟩ := triple_fixture
  have hSymm : tripleBase.IsSymm := by
    unfold Matrix.IsSymm
    decide +kernel
  have hw : ∀ i, (0 : ℚ) ≤ ![17, 2, 17, 2, 17, 2] i := by decide +kernel
  have hNonneg : QuadraticNonnegative tripleBase := fun x => by
    simp only [tripleBase, mixed, mulVec_diagonal, dotProduct]
    exact Finset.sum_nonneg fun i _ => by nlinarith [hw i, mul_self_nonneg (x i)]
  exact rank_obstruction_of_inverse tripleBase hSymm hNonneg triplePatch tripleInverse hInv
    tripleWitness (t := 1 / 4) (by norm_num)
    (fun c hc => by rw [hComp]; exact energy_neg_scalar (by norm_num) c hc) J₀ (by simp)

/-- A semidefinite base `diag(1, 0)` with patches `span (1, 0)` and `span (1, 1)`. -/
def semiBase : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![1, 0]

def semiPatch : Fin 2 → Matrix (Fin 2) (Fin 1) ℚ := ![!![1; 0], !![1; 1]]

/-- Regression: a pointwise split bound gives no spectral bound for a semidefinite
form. Both local Grams are `1`, and `(1, 0)` splits as `1 · (1, 0) + 0 · (1, 1)` with
`C = 1`. Yet the exact additive operator maps `(a, b)` to `(2a, a)` and has
eigenvalue `0` at `(0, 1)`, where `a(0, 1) = 0`. -/
theorem schwarz_pointwise_not_spectral :
    (∀ i, ((semiPatch i)ᵀ * semiBase * semiPatch i) * (1 : Matrix (Fin 1) (Fin 1) ℚ) = 1) ∧
      ∑ i, semiPatch i *ᵥ ![![1], ![0]] i = ![1, 0] ∧
      ∑ i, energy semiBase (semiPatch i *ᵥ ![![1], ![0]] i) ≤ 1 * energy semiBase ![1, 0] ∧
      ∑ i, semiPatch i * (1 : Matrix (Fin 1) (Fin 1) ℚ) * (semiPatch i)ᵀ * semiBase =
        !![2, 0; 1, 0] ∧
      (∑ i, semiPatch i * (1 : Matrix (Fin 1) (Fin 1) ℚ) * (semiPatch i)ᵀ * semiBase) *ᵥ
        ![0, 1] = (0 : ℚ) • ![0, 1] ∧
      energy semiBase ![0, 1] = 0 := by
  decide +kernel

end RankFixture

end Max.CoarseSplitControls

/-- info: 'Max.CoarseSplitControls.alg_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.alg_split

/-- info: 'Max.CoarseSplitControls.alg_no_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.alg_no_uniform_bound

/-- info: 'Max.CoarseSplitControls.profile_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.profile_split

/-- info: 'Max.CoarseSplitControls.profile_ratio_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.profile_ratio_iff

/-- info: 'Max.CoarseSplitControls.profile_fixed_contrast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.profile_fixed_contrast

/-- info: 'Max.CoarseSplitControls.profile_supremum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.profile_supremum

/-- info: 'Max.CoarseSplitControls.profile_ratio_not_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.profile_ratio_not_uniform

/-- info: 'Max.CoarseSplitControls.profile_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.profile_interval

/-- info: 'Max.CoarseSplitControls.profile_interval_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.profile_interval_split

/-- info: 'Max.CoarseSplitControls.profile_swapped_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.profile_swapped_lifts

/-- info: 'Max.CoarseSplitControls.profile_extrapolation_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.profile_extrapolation_fails

/-- info: 'Max.CoarseSplitControls.profile_slack_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.profile_slack_det

/-- info: 'Max.CoarseSplitControls.rank_fixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.rank_fixture

/-- info: 'Max.CoarseSplitControls.rank_fixture_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.rank_fixture_obstruction

/-- info: 'Max.CoarseSplitControls.triple_rank_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.triple_rank_obstruction

/-- info: 'Max.CoarseSplitControls.schwarz_pointwise_not_spectral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.schwarz_pointwise_not_spectral
