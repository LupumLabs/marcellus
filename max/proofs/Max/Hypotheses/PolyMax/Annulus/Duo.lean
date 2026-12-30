import Max.Hypotheses.PolyMax.Annulus.Duo.Count
import Max.Hypotheses.PolyMax.Annulus.Duo.Dipole
import Max.Hypotheses.PolyMax.Annulus.Duo.Example
import Max.Hypotheses.PolyMax.Annulus.Duo.Far
import Max.Hypotheses.PolyMax.Annulus.Duo.Flat
import Max.Hypotheses.PolyMax.Annulus.Duo.Gap
import Max.Hypotheses.PolyMax.Annulus.Duo.Open
import Max.Hypotheses.PolyMax.Annulus.Duo.Slim
import Max.Hypotheses.PolyMax.Annulus.Duo.Unlike

/-! # Exact signed count with two strong labels

`Duo` bounds the geometry, with a second charge inside the gap of `Dominant`.
`Duo.strong_lower` bounds the field of the two strong sources from below.
`Duo.background` makes each weak ball a background ball of the one-site analysis.
`Duo.saddle_unique` finds the one regular equilibrium near the selected axial zero.
`duo_regular` and `duo_count` give regularity and the exact count, for every choice of signs.
`Duo.not_dominant` excludes dominance at a bound whose gap the second charge is inside.
`Duo.eventually` keeps the class under small changes of the strengths.
`Duo.Line.count` is an instance on a line with three equilibria.

`Duo.Wide` drops the factor of two between the strong charges and the conditions on the zeros.
`Duo.Peer` adds clearance of the zero at one relative sign.
For opposite signs it also adds the factor `1 + 1/M` between the strong charges.
`Duo.Peer.damped` contracts the recovery averaged with the identity around the selected zero.
`peer_regular` and `peer_count` give regularity and the same count in `Duo.Peer` at the
relative sign of the two strong charges.
`like_count` is the count for like signs, up to equal strengths.
`unlike_count` is the count for opposite signs with the factor `1 + 1/M`.
`Duo.Line.even_count` is an instance with two equal strong charges and three equilibria.
`Duo.Line.skew_count` is an instance with opposite signs and three equilibria.

`dipole_count` is for equal strengths of opposite signs. It counts the equilibria closer
than `M^40` to the first strong site: one less, the number of active weak labels.
`neutral_count` counts all equilibria in that case when the charges sum to zero.
`Duo.Line.opposed_count` is an instance of it with two equilibria.
`Duo.Far` is a strong pair of opposite signs whose first charge is strictly the stronger
once it carries the total weak charge, by at most `1/M^8` in the distance ratio.
`Duo.Far.unique` finds its one equilibrium at least `2 M` from the first strong site.
`dipole_total` counts all equilibria for equal strengths of opposite signs and nonzero
total charge: the number of active weak labels plus one.
`dipole_all_regular` gives regularity for equal strengths of opposite signs.
`flat_count` and `flat_regular` do both for opposite signs and a first charge larger by at
most the factor `1 + 1/M^9`, with one equilibrium less when all charges sum to zero.
`Duo.Slim` has opposite signs, a factor between `1 + 1/M^9` and `4`, and clearance of the zero.
`slim_count` and `slim_regular` give the count and regularity there.
`unlike_total` and `unlike_regular` cover opposite signs at every ratio of at least one.
Clearance of the zero is asked only when it is within `2 M` of the first strong site.
`Duo.Line.tilted_count` is an instance of `dipole_total` with three equilibria.
`Duo.Line.narrow_count` is an instance of `unlike_total` with three equilibria, for
strengths closer than the factor `1 + 1/M`.
-/
