import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison.Perspective
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison.Continuation
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison.ShortChord
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison.Meetings
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison.Chord
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison.CZero
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison.Tangency
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison.SlopeConvex

/-! # Comparison for a family of minimizing chords

The signed comparison theorem as a continuation principle in the moving endpoint. The analysis
inputs are named hypotheses: `C¹` continuity of the family (the structure `Family`), the
tangency rule (which holds at a tangency where `F` is `C²`, a twice differentiable route
satisfies the Euler equation, `F_ww > 0` and `R_g > 0`), a good member (short chords), and, for
meetings, agreement of the
route with the family member between two meetings (which uniqueness of fixed-endpoint
minimizers and optimality of subroutes give). Also: the perspective deficit, the consequences
for meetings of a route with a signed arc, the sign convention on straight chords of a constant
metric, and counterexamples to weakened hypotheses.
-/
