import Navier.ObservationCertificates.ResidualRecurrenceBlock
import Navier.ObservationCertificates.ResidualRecurrenceLift

/-! Exact weak positivity of a selected matrix recurrence as an all-horizon variance budget
for a single finite stationary law, using the same readout in both Poisson equations. -/

namespace Navier.ObservationCertificates.ResidualRecurrence

open Matrix StationaryKernel ProjectedRate ResidualMemory
open scoped BigOperators

namespace Block

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Block ι ℝ)

/-- The full stationary kernel and the doubly represented source-state readout. -/
noncomputable def law (small : Lift.Small B.T) := Lift.kernel B.T small

def residual (ι : Type*) : Bool × Coord ι → ℝ := Lift.Q readout

theorem source_primal {g : ι → ℝ} (solved : B.Solves g) (small : Lift.Small B.T) :
    (B.law small).IsPoissonWitness (residual ι) (Lift.Q (B.primal g)) := by
  have both := congrArg (Lift.Q (I := Coord ι)) (B.primal_poisson solved)
  rw [Lift.Q_sub, ← Lift.action_Q B.T small] at both
  exact congrFun both

theorem source_dual (small : Lift.Small B.T) :
    (Lift.adjoint B.T small).backward.IsPoissonWitness (residual ι) (Lift.Q B.dual) := by
  have both := congrArg (Lift.Q (I := Coord ι)) B.dual_poisson
  rw [Lift.Q_sub, ← Lift.adjoint_action_Q B.T small] at both
  exact congrFun both

theorem source_threshold {g : ι → ℝ} (solved : B.Solves g) (small : Lift.Small B.T) :
    pairing (B.law small) (Lift.Q B.dual) (action (B.law small) (Lift.Q (B.primal g))) = 0 := by
  rw [law, Lift.action_Q, B.action_primal solved, Lift.pairing_Q, B.threshold_zero solved, mul_zero]

theorem source_endpoint {g : ι → ℝ} (solved : B.Solves g) (small : Lift.Small B.T) (j : ℕ) :
    pairing (B.law small) (Lift.Q B.dual)
      (power (B.law small) (j+1) (action (B.law small) (Lift.Q (B.primal g)))) =
      -(Lift.gramScale (Coord ι) * B.ε ^ (j+2)) * (B.x ⬝ᵥ (B.M.mulVec^[j]) B.y) := by
  rw [law, Lift.action_Q, B.action_primal solved,
    power_intertwines _ Lift.Q B.T.mulVec (Lift.action_Q B.T small), Lift.pairing_Q,
    B.endpoint_succ solved]
  ring

/-- The signed excess above the *actual variance rate* at horizon `j+1`. -/
theorem variance_excess {g : ι → ℝ} (solved : B.Solves g) (small : Lift.Small B.T) (j : ℕ) :
    normalizedVariance (B.law small) (residual ι) (j+1) - (B.law small).varianceRate (Lift.Q (B.primal g)) =
      -(2 * Lift.gramScale (Coord ι) * B.ε ^ (j+2) / ((j+1 : ℕ) : ℝ)) *
        (B.x ⬝ᵥ (B.M.mulVec^[j]) B.y) := by
  rw [dual_endpoint (B.law small) (Lift.adjoint B.T small)
    (B.source_primal solved small) (B.source_dual small) (Nat.succ_pos j),
    B.source_threshold solved small, B.source_endpoint solved small j]
  ring

/-- Every negative source term gives a strict budget violation, and every zero gives exact
equality. This equivalence includes the first horizon. -/
theorem horizon_iff {g : ι → ℝ} (solved : B.Solves g) (small : Lift.Small B.T) (positive : 0 < B.ε)
    (j : ℕ) : normalizedVariance (B.law small) (residual ι) (j+1) ≤
      (B.law small).varianceRate (Lift.Q (B.primal g)) ↔ 0 ≤ B.x ⬝ᵥ (B.M.mulVec^[j]) B.y := by
  have scale : 0 < 2 * Lift.gramScale (Coord ι) * B.ε ^ (j+2) / ((j+1 : ℕ) : ℝ) :=
    div_pos (mul_pos (mul_pos (by norm_num) Lift.gramScale_pos) (pow_pos positive _)) (by positivity)
  rw [← sub_nonpos, B.variance_excess solved small j, neg_mul, neg_nonpos,
    mul_nonneg_iff_of_pos_left scale]

theorem all_horizons_iff {g : ι → ℝ} (solved : B.Solves g) (small : Lift.Small B.T)
    (positive : 0 < B.ε) :
    (∀ n, 0 < n → normalizedVariance (B.law small) (residual ι) n ≤
      (B.law small).varianceRate (Lift.Q (B.primal g))) ↔
    ∀ j, 0 ≤ B.x ⬝ᵥ (B.M.mulVec^[j]) B.y := by
  constructor
  · exact fun all j => (B.horizon_iff solved small positive j).mp (all _ (Nat.succ_pos j))
  · intro all n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (B.horizon_iff solved small positive j).mpr (all j)

/-- A nonzero middle-to-last entry has zero reverse entry. Uniform stationarity therefore
does not impose reversibility, including when the selected scalar readout vanishes. -/
theorem distinct_reverse_transition (small : Lift.Small B.T) (positive : 0 < B.ε)
    (i : ι) (nonzero : B.y i ≠ 0) :
    ∃ s t, (B.law small).transition s t ≠ (B.law small).transition t s := by
  refine ⟨(true, Sum.inr (Sum.inl i)), (true, Sum.inr (Sum.inr ())), ?_⟩
  change Lift.mass (Coord ι) + (B.ε * B.y i) / 2 ≠ Lift.mass (Coord ι) + 0 / 2
  simpa only [zero_div, add_zero, ne_eq, add_eq_left, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]
    using mul_ne_zero positive.ne' nonzero

end Block

end Navier.ObservationCertificates.ResidualRecurrence

/-- info: 'Navier.ObservationCertificates.ResidualRecurrence.Block.variance_excess'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualRecurrence.Block.variance_excess

/-- info: 'Navier.ObservationCertificates.ResidualRecurrence.Block.all_horizons_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualRecurrence.Block.all_horizons_iff

/-- info: 'Navier.ObservationCertificates.ResidualRecurrence.Block.distinct_reverse_transition'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualRecurrence.Block.distinct_reverse_transition
