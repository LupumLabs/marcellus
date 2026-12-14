import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Max.Heat.PatchCoarseBound

/-! Two competing coarse checks on a three-coordinate patch with one supported
row. The two feasible coordinates are the retained and private modes. -/

namespace Max.PatchCoarseBoundRegressions

open Matrix Max.MixedPairing Max.PatchCoarseBound

set_option autoImplicit false

attribute [local simp] Matrix.cons_val_two Matrix.vecHead Matrix.vecTail

abbrev Patch := Fin 3
abbrev Graph := Matrix Patch Patch ℝ

def rows : Matrix (Fin 1) Patch ℝ := !![0, 0, 1]

/-- The axis inside the feasible plane whose coordinate at `off` vanishes. -/
def axis (off : Patch) : Submodule ℝ (Patch → ℝ) where
  carrier := {q | q off = 0 ∧ q 2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := by
    intro v w hv hw
    exact ⟨by simp [Pi.add_apply, hv.1, hw.1], by simp [Pi.add_apply, hv.2, hw.2]⟩
  smul_mem' := by
    intro s v hv
    exact ⟨by simp [Pi.smul_apply, hv.1], by simp [Pi.smul_apply, hv.2]⟩

abbrev retained := axis 1
abbrev omitted := axis 0

private theorem kernel_iff (q : Patch → ℝ) : rows *ᵥ q = 0 ↔ q 2 = 0 := by
  constructor
  · intro h
    simpa [rows, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun h 0
  · intro h
    funext i
    fin_cases i
    simp [rows, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h]

private theorem graph_energy (q : Patch → ℝ) :
    energy (1 : Graph) q = (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 := by
  simp [mixed, dotProduct, Fin.sum_univ_three, pow_two, add_assoc]

private theorem graph_nonnegative : QuadraticNonnegative (1 : Graph) := by
  intro q
  rw [graph_energy]
  positivity

theorem feasible_coordinate_split : FeasibleSplit (1 : Graph) rows retained omitted where
  kernel q := by
    rw [kernel_iff]
    constructor
    · intro h
      refine ⟨![q 0, 0, 0], ⟨rfl, rfl⟩, ![0, q 1, 0], ⟨rfl, rfl⟩, ?_⟩
      funext i
      fin_cases i <;> simp [h]
    · rintro ⟨v, hv, e, he, rfl⟩
      change v 2 + e 2 = 0
      rw [hv.2, he.2, add_zero]
  orthogonal v hv e he := by
    simp [mixed, dotProduct, Fin.sum_univ_three, he.1, hv.1, hv.2]

/-- The private coordinate has any prescribed cut fraction β in the unit interval. -/
def privateCut (β : ℝ) : Graph := !![0, 0, 0; 0, β, 0; 0, 0, 0]

private theorem private_energy (β : ℝ) (q : Patch → ℝ) :
    energy (privateCut β) q = β * (q 1) ^ 2 := by
  simp [privateCut, mixed, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Every retained observation has zero cut energy, while the best feasible
fraction is exactly β. The omitted unit vector attains it with zero trace. -/
theorem retained_only_misses_private_mode (β : ℝ) (hβ : 0 ≤ β) (unit : β ≤ 1) :
    QuadraticNonnegative (privateCut β) ∧ EnergyLe (privateCut β) (1 : Graph) ∧
    (∀ v ∈ retained, energy (privateCut β) v = 0) ∧
    (rows *ᵥ ![0, 1, 0] = 0 ∧ energy (privateCut β) ![0, 1, 0] = β) ∧
    ∀ target : ℝ, (∀ q, rows *ᵥ q = 0 →
      energy (privateCut β) q ≤ target * energy (1 : Graph) q) ↔ β ≤ target := by
  have upper (q : Patch → ℝ) : energy (privateCut β) q ≤ β * energy (1 : Graph) q := by
    rw [private_energy, graph_energy]
    linarith only [mul_nonneg hβ (sq_nonneg (q 0)), mul_nonneg hβ (sq_nonneg (q 2))]
  have feasible : rows *ᵥ ![0, 1, 0] = 0 := (kernel_iff _).mpr rfl
  have observed : energy (privateCut β) ![0, 1, 0] = β := by simp [private_energy]
  refine ⟨fun q => ?_, fun q => ?_, fun v hv => ?_, ⟨feasible, observed⟩, fun target => ?_⟩
  · rw [private_energy]
    exact mul_nonneg hβ (sq_nonneg _)
  · simpa using (upper q).trans (mul_le_mul_of_nonneg_right unit (graph_nonnegative q))
  · simp [private_energy, hv.1]
  · constructor
    · intro h
      simpa [observed, graph_energy] using h ![0, 1, 0] feasible
    · exact fun h q _ => (upper q).trans (mul_le_mul_of_nonneg_right h (graph_nonnegative q))

/-- A negative off-diagonal couples the two feasible coordinates. -/
noncomputable def signedCut (s : ℝ) : Graph := !![1 / 2, -s, 0; -s, 1 / 2, 0; 0, 0, 0]

private theorem signed_energy (s : ℝ) (q : Patch → ℝ) :
    energy (signedCut s) q = ((q 0) ^ 2 + (q 1) ^ 2) / 2 - 2 * s * q 0 * q 1 := by
  simp [signedCut, mixed, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private theorem signed_diagonals (s : ℝ) :
    (∀ v ∈ retained, energy (signedCut s) v = (1 / 2) * energy (1 : Graph) v) ∧
    (∀ e ∈ omitted, energy (signedCut s) e = (1 / 2) * energy (1 : Graph) e) := by
  constructor <;> intro v hv <;>
    rw [signed_energy, graph_energy, hv.1, hv.2] <;> ring

private theorem signed_coupling (s : ℝ) (hs : 0 ≤ s) (v : Patch → ℝ)
    (hv : v ∈ retained) (e : Patch → ℝ) (he : e ∈ omitted) :
    |mixed (signedCut s) v e| = s * √(energy (1 : Graph) v) * √(energy (1 : Graph) e) := by
  have cross : mixed (signedCut s) v e = -(s * v 0 * e 1) := by
    simp [signedCut, mixed, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv.1, hv.2, he.1, he.2]
    ring
  simp [cross, graph_energy, hv.1, hv.2, he.1, he.2, Real.sqrt_sq_eq_abs, abs_of_nonneg hs]

private theorem signed_upper (s : ℝ) (hs : 0 ≤ s) :
    ∀ q, rows *ᵥ q = 0 → energy (signedCut s) q ≤ (1 / 2 + s) * energy (1 : Graph) q := by
  refine energy_le_on_kernel_of_split (1 : Graph) (signedCut s) rows retained omitted
    (a := 1 / 2) (b := 1 / 2) (c := s) (by simp [Matrix.IsSymm]) ?_
    graph_nonnegative feasible_coordinate_split
    (fun v hv => ((signed_diagonals s).1 v hv).le)
    (fun e he => ((signed_diagonals s).2 e he).le)
    (fun v hv e he => (signed_coupling s hs v hv e he).le) (by linarith) (by linarith) hs ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · exact le_of_eq (by ring)

/-- The signed family is a legal cut between zero and the graph. Both diagonal
fractions stay at one half. The feasible opposite-sign pair attains the sharp
joint fraction one half plus s, which can reach one in this same dimension. -/
theorem signed_cut_sharp_threshold (s : ℝ) (hs : 0 ≤ s) (half : s ≤ 1 / 2) :
    QuadraticNonnegative (signedCut s) ∧ EnergyLe (signedCut s) (1 : Graph) ∧
    (∀ v ∈ retained, energy (signedCut s) v = (1 / 2) * energy (1 : Graph) v) ∧
    (∀ e ∈ omitted, energy (signedCut s) e = (1 / 2) * energy (1 : Graph) e) ∧
    mixed (signedCut s) ![1, 0, 0] ![0, 1, 0] = -s ∧
    (rows *ᵥ ![1, -1, 0] = 0 ∧
      energy (signedCut s) ![1, -1, 0] = (1 / 2 + s) * energy (1 : Graph) ![1, -1, 0]) ∧
    ∀ target : ℝ, (∀ q, rows *ᵥ q = 0 →
      energy (signedCut s) q ≤ target * energy (1 : Graph) q) ↔ 1 / 2 + s ≤ target := by
  have feasible : rows *ᵥ ![1, -1, 0] = 0 := (kernel_iff _).mpr rfl
  have attained : energy (signedCut s) ![1, -1, 0] =
      (1 / 2 + s) * energy (1 : Graph) ![1, -1, 0] := by
    norm_num [signed_energy, graph_energy]
    ring
  refine ⟨fun q => ?_, fun q => ?_, (signed_diagonals s).1, (signed_diagonals s).2, ?_,
    ⟨feasible, attained⟩, fun target => ?_⟩
  · rw [signed_energy]
    linarith only [mul_nonneg hs (sq_nonneg (q 0 - q 1)),
      mul_nonneg (sub_nonneg.mpr half) (add_nonneg (sq_nonneg (q 0)) (sq_nonneg (q 1)))]
  · rw [signed_energy, graph_energy]
    linarith only [mul_nonneg hs (sq_nonneg (q 0 + q 1)), sq_nonneg (q 2),
      mul_nonneg (sub_nonneg.mpr half) (add_nonneg (sq_nonneg (q 0)) (sq_nonneg (q 1)))]
  · simp [signedCut, mixed, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · constructor
    · intro h
      have bound := h ![1, -1, 0] feasible
      rw [attained, graph_energy] at bound
      norm_num at bound
      linarith
    · intro h q hq
      exact (signed_upper s hs q hq).trans (mul_le_mul_of_nonneg_right h (graph_nonnegative q))

/-- Two legal cuts on the same kernel agree on every retained and omitted
diagonal test. One passes the three-quarter target and the other violates it. -/
theorem identical_diagonal_checks_opposite_verdicts :
    (∀ v ∈ retained, energy (signedCut 0) v = energy (signedCut (1 / 2)) v) ∧
    (∀ e ∈ omitted, energy (signedCut 0) e = energy (signedCut (1 / 2)) e) ∧
    (∀ q, rows *ᵥ q = 0 → energy (signedCut 0) q ≤ (3 / 4) * energy (1 : Graph) q) ∧
    ¬ (∀ q, rows *ᵥ q = 0 → energy (signedCut (1 / 2)) q ≤ (3 / 4) * energy (1 : Graph) q) := by
  obtain ⟨_, _, v₀, e₀, _, _, uncoupled⟩ := signed_cut_sharp_threshold 0 le_rfl (by norm_num)
  obtain ⟨_, _, v₁, e₁, _, _, coupled⟩ := signed_cut_sharp_threshold (1 / 2) (by norm_num) le_rfl
  exact ⟨fun v h => (v₀ v h).trans (v₁ v h).symm, fun e h => (e₀ e h).trans (e₁ e h).symm,
    (uncoupled _).mpr (by norm_num), fun h => by have impossible := (coupled _).mp h; norm_num at impossible⟩

end Max.PatchCoarseBoundRegressions

/-- info: 'Max.PatchCoarseBoundRegressions.retained_only_misses_private_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchCoarseBoundRegressions.retained_only_misses_private_mode

/-- info: 'Max.PatchCoarseBoundRegressions.signed_cut_sharp_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchCoarseBoundRegressions.signed_cut_sharp_threshold

/-- info: 'Max.PatchCoarseBoundRegressions.identical_diagonal_checks_opposite_verdicts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchCoarseBoundRegressions.identical_diagonal_checks_opposite_verdicts
