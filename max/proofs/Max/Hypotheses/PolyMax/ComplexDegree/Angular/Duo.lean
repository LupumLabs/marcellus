import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Duo.Generic
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Duo.Range

/-! # Angular tests with two strong strengths

`cloud` bounds the mass of one position per signing near a common point off the sites.
`duo_mass` groups the real lifts by the active weak sites and the two axial zeros.
`duo_positive` gives strict positivity of the nonreal sum with two strong sources.
`range_positive` joins it with single-site dominance below the gap.
`duo_inhabited` finds such strengths over every general geometry, with no dominant label.
`duo_exists` shows that the class is inhabited for every number of sites from four on.

`peer_mass`, `peer_linear` and `peer_positive` hold in `Duo.Peer` at both relative signs.
`wide_positive` gives positivity for every active second charge of absolute value at most
the first divided by `1 + 1/M`, with both zeros clear of the weak sites.
The real lifts come from all signings, so both relative signs of the strong charges enter.

`far_cloud` bounds the mass of one position per signing far from every site, with no
common center.
`outer_mass` groups the real lifts by the active weak sites and two families of points
outside the weak balls, given background weak balls for every signing.
`wide_linear` is the linear budget in `Duo.Wide` at every ratio of the strong strengths.
`mixed_positive` is the positivity that follows from it.
`ratio_positive` gives positivity for every active second charge of absolute value at
most the first. The zero for opposite signs must be clear of the weak sites only when it
is within `2 M` of the first strong site.
-/
