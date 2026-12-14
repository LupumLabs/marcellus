import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard.Scalar
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard.Support
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard.Transversality
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard.Dual
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard.SegmentCharge
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard.Forced
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard.Corner
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard.Strict

/-! Endpoint support, convex and Lipschitz slab values, supporting slopes on the guard segment,
transversality at the contact, equality in the time-only dual with one jump, the forced jump
`8/3`, the jump direction at an end of the guard, and the strict guard. -/
