import Max.Heat.CandidateHeat
import Max.BackwardEuler.LeapfrogEnergy

/-! # The leapfrog defect ledger

`LeapfrogEnergy.energy_telescope` writes the energy after `N` steps as the initial energy plus
the residual pairings `ρ n (u (n + 2) - u n)`. A computed trajectory with a bounded residual is
therefore enclosed without any stability argument.

* `energy_enclosure`: for symmetric forms, if each pairing has absolute value at most `δ n`, the
  energy after `N` steps lies within `Σ δ n` of the initial energy;
* `step_bound_of_ledger`: for symmetric forms with a slack margin `ε` and a nonnegative scaled
  stiffness, `ε` times the mass of the step after `N` steps is at most four times the upper end of
  that enclosure;
* `radius_rule`: `x^2 ≤ Z err`, `err ≤ E`, `0 ≤ Z`, `E Z ≤ μ^2` and `0 ≤ μ` give `|x| ≤ μ`;
* `energy_enclosure_of_mass`: for a residual represented through a positive semidefinite mass,
  `ρ n = M (r n)`, each pairing obeys `radius_rule` with `E n` bounding the mass of the centered
  step and `Z n` the mass of `r n`;
* `candidate_remainder`: the remainder bound of `CandidateHeat.adjointRemainder_bounds` is
  `radius_rule` with `x` the adjoint remainder, `err` the heat of the current error and `Z` the
  dual energy bound.

The correspondence proved here is only this shared radius rule. In
`CandidateHeat.candidateWork_enclosure` the centre is `wᵀ j - aᵀ(R j - h)` and one remainder is
bounded; in `energy_enclosure` the centre is the initial energy and each of the `N` remainders is
bounded.
-/

namespace Max.LeapfrogLedger

set_option autoImplicit false

open LinearMap (BilinForm)
open Module (Dual)
open LeapfrogEnergy (Steps energy energy_telescope four_energy)

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] {M Kf : BilinForm K V} {c : K} {u : ℕ → V} {ρ : ℕ → Dual K V}

/-- For symmetric forms the energy after `N` steps lies within the sum of the defect bounds of
the initial energy. -/
theorem energy_enclosure (hM : M.IsSymm) (hK : Kf.IsSymm) (h : Steps M Kf c u ρ) {δ : ℕ → K}
    (N : ℕ) (defect : ∀ n < N, |ρ n (u (n + 2) - u n)| ≤ δ n) :
    |energy M Kf c u N - energy M Kf c u 0| ≤ ∑ n ∈ Finset.range N, δ n := by
  rw [energy_telescope hM hK h N]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun n hn => defect n (Finset.mem_range.mp hn))

/-- For symmetric forms, a slack margin `ε` and a nonnegative scaled stiffness bound `ε` times the
mass of the step after `N` steps by four times the upper end of the enclosure. No conservation is
used. -/
theorem step_bound_of_ledger (hM : M.IsSymm) (hK : Kf.IsSymm) (h : Steps M Kf c u ρ)
    (stiff : ∀ x, 0 ≤ c * Kf x x) {ε : K} (slack : ∀ x, ε * M x x ≤ 4 * M x x - c * Kf x x)
    {δ : ℕ → K} (N : ℕ) (defect : ∀ n < N, |ρ n (u (n + 2) - u n)| ≤ δ n) :
    ε * M (u (N + 1) - u N) (u (N + 1) - u N) ≤
      4 * (energy M Kf c u 0 + ∑ n ∈ Finset.range N, δ n) := by
  have four := four_energy hK M c u N
  have enclosed := (abs_le.mp (energy_enclosure hM hK h N defect)).2
  linarith [slack (u (N + 1) - u N), stiff (u (N + 1) + u N)]

/-- The radius rule shared by the ledger and the candidate heat enclosure. -/
theorem radius_rule {x Z err E μ : K} (hx : x ^ 2 ≤ Z * err) (hErr : err ≤ E) (hZ : 0 ≤ Z)
    (hEZ : E * Z ≤ μ ^ 2) (hμ : 0 ≤ μ) : |x| ≤ μ := by
  have square : x ^ 2 ≤ μ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hErr hZ]
  exact abs_le_of_sq_le_sq' square hμ |> abs_le.mpr

/-- One step of the ledger for a residual `M r` represented through a positive semidefinite mass:
`radius_rule` with the Cauchy-Schwarz bound `(M r Δ)^2 ≤ M r r M Δ Δ`. -/
theorem defect_radius (hM : M.IsPosSemidef) (r Δ : V) {E Z μ : K} (hE : M Δ Δ ≤ E)
    (hZ : M r r ≤ Z) (hμ : 0 ≤ μ) (hEZ : E * Z ≤ μ ^ 2) : |M r Δ| ≤ μ := by
  have bound := WorkCurlBudget.pairing_sq_le_energy hM r Δ
  have mass := hM.isNonneg.nonneg Δ
  exact radius_rule (bound.trans (mul_le_mul_of_nonneg_right hZ mass)) hE
    ((hM.isNonneg.nonneg r).trans hZ) hEZ hμ

/-- The energy enclosure for a residual `ρ n = M (r n)` represented through a positive
semidefinite mass, with symmetric stiffness. `E n` bounds the mass of the centered step
`u (n + 2) - u n`, `Z n` the mass of `r n`, and `μ n ≥ 0` with `E n Z n ≤ μ n ^ 2` is the radius
of step `n`. -/
theorem energy_enclosure_of_mass (hM : M.IsPosSemidef) (hK : Kf.IsSymm) {r : ℕ → V}
    (h : Steps M Kf c u fun n => M (r n)) {E Z μ : ℕ → K} (N : ℕ)
    (hE : ∀ n < N, M (u (n + 2) - u n) (u (n + 2) - u n) ≤ E n)
    (hZ : ∀ n < N, M (r n) (r n) ≤ Z n) (hμ : ∀ n < N, 0 ≤ μ n)
    (hEZ : ∀ n < N, E n * Z n ≤ μ n ^ 2) :
    |energy M Kf c u N - energy M Kf c u 0| ≤ ∑ n ∈ Finset.range N, μ n :=
  energy_enclosure hM.isSymm hK h N fun n hn =>
    defect_radius hM (r n) _ (hE n hn) (hZ n hn) (hμ n hn) (hEZ n hn)

section Candidate

open CandidateHeat

variable {cells electrodes faces : Nat}
  (circuit : CurrentCertificate.Circuit cells electrodes faces)

/-- The remainder bound of `CandidateHeat.adjointRemainder_bounds` is `radius_rule`, with the
adjoint remainder as `x`, the heat of the current error as `err` and the dual energy bound `Z`.
-/
theorem candidate_remainder {p : Fin cells → Rat} (hp : circuit.Steady p)
    {w j a : Fin faces → Rat} {u ψ : Fin cells → Rat} {E Z μ : Rat} (hj : circuit.Feasible j)
    (hE : circuit.gap u j ≤ E) (hZ : dualEnergy circuit (adjointResidual circuit w a ψ) ≤ Z)
    (hμ : 0 ≤ μ) (hEZ : E * Z ≤ μ ^ 2) :
    |SteadyDriveResponse.driveWork (adjointResidual circuit w a ψ) (j - circuit.replay p)| ≤ μ :=
  radius_rule
    ((driveWork_sq_le circuit _ _).trans (mul_le_mul_of_nonneg_right hZ (circuit.heat_nonneg _)))
    ((error_heat_le_gap circuit hp hj u).trans hE) ((dualEnergy_nonneg circuit _).trans hZ) hEZ hμ

end Candidate

/--
info: 'Max.LeapfrogLedger.energy_enclosure_of_mass' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms energy_enclosure_of_mass

/--
info: 'Max.LeapfrogLedger.candidate_remainder' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms candidate_remainder

end Max.LeapfrogLedger
