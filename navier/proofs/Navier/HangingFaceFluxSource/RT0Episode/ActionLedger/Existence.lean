import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Modulus
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Compact
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Frozen
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Fatou
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Slab
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Timed
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Bracket
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Nonconvex
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Degenerate
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Closed
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Guard

/-! Existence of weak minimizers by the direct method: the square-root modulus, Arzelà and Ascoli,
frozen sums and Fatou, existence on a slab and for the timed problem, and the counterexamples
for a nonclosed state set, a degenerate metric and a strict guard. -/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.compactness'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compactness

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.limit_admissible'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms limit_admissible

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.action_le_liminf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms action_le_liminf

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.exists_constrained'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_constrained

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.exists_minimizer'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_minimizer

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.exists_minimizer_convex'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_minimizer_convex

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.nonconvex_minimizer'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonconvex_minimizer

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.closed_needed'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closed_needed

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.degenerate_not_attained'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degenerate_not_attained

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.timed_exists'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms timed_exists

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.timed_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms timed_iff

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.timed_exists_unique'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms timed_exists_unique

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.no_lavrentiev_gap'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_lavrentiev_gap

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.strict_guard_not_attained'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strict_guard_not_attained

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.bracket_attained'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bracket_attained

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence
