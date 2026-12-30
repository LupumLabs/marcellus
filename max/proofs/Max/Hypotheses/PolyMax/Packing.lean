import Max.Hypotheses.PolyMax.Packing.Charts
import Max.Hypotheses.PolyMax.Packing.Component
import Max.Hypotheses.PolyMax.Packing.Coulomb
import Max.Hypotheses.PolyMax.Packing.Entropy
import Max.Hypotheses.PolyMax.Packing.Flux.Plane
import Max.Hypotheses.PolyMax.Packing.Flux.Scale
import Max.Hypotheses.PolyMax.Packing.Flux.Signed
import Max.Hypotheses.PolyMax.Packing.Net
import Max.Hypotheses.PolyMax.Packing.Signed
import Max.Hypotheses.PolyMax.Packing.Spatial

/-! # Packing disjoint balls at Maxwell equilibria

`Packing.Selection` records the roots, clearance and disjointness.
`Selection.spatial` sums squared normalized radii for positive charges.
`Selection.coplanar_three_halves` uses a stronger exponent for planar
sites. For signed charges, `signed_local` needs no cancellation
threshold. `Selection.signed_power` charges a power of the uncancelled
fraction in the global sum. `Net.entropy` counts sites left after
removing a largest cluster from each region. `Charts.cover` controls
relative distances throughout the complement with at most 31n charts.
-/
