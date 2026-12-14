import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate.Geometry
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate.Glue
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate.FaceFree
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate.Canonical
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate.Uniqueness
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate.Atoms
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate.Junction
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate.Degenerate

/-! # The canonical Lipschitz costate of a slab

Monotone box and contact geometry, Lipschitz gluing across a closed contact set, the canonical
costate with explicit bounds, its formula and uniqueness, and what other multipliers can do:
optional atoms, abnormal systems, and jump exclusions at oblique contacts and genuine axis
junctions. -/
