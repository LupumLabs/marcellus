import Max.Hypotheses.PolyMax.Offplane.Twin.Count.Circum
import Max.Hypotheses.PolyMax.Offplane.Twin.Count.Plane
import Max.Hypotheses.PolyMax.Offplane.Twin.Count.Scale
import Max.Hypotheses.PolyMax.Offplane.Twin.Count.Shell
import Max.Hypotheses.PolyMax.Offplane.Twin.Count.Sphere
import Max.Hypotheses.PolyMax.Offplane.Twin.Effective
import Max.Hypotheses.PolyMax.Offplane.Twin.Form
import Max.Hypotheses.PolyMax.Offplane.Twin.Peaks
import Max.Hypotheses.PolyMax.Offplane.Twin.Support

/-! # Two negative charges among positive ones

Statements for a set of marked sites of any sign, with the charges
outside it of one sign, applied to two negative charges among positive
ones. An equilibrium off a plane through all sites has weights of
nonpositive sum (`Twin.side_light`), so each statement below about
such weights applies to it.

`Twin.support` bounds the potential at a point that is not a site from
below by its value at an equilibrium, plus a term in the distances of
both points to the marked sites, minus half the sum of the weights
times the squared distance between the two points, when every charge
outside the marked set is nonnegative. By `Twin.marked_min` an
equilibrium whose weights have nonpositive sum then minimizes the
potential among the points that are not sites and are at its distance
from every marked site.

With every charge outside the marked set positive, at an equilibrium
whose weights have negative sum or which is not coplanar with the
sites, `Twin.transverse_pos` makes the Hessian positive on the nonzero
directions orthogonal to the displacements from the marked sites. With
two marked sites `Twin.twin_up` gives such a direction, and `Twin.down`
a direction on which the Hessian is negative. With every charge but two
nonnegative, `Twin.plane_pos` makes the potential positive at an
equilibrium whose weights have nonpositive sum and whose Hessian is
negative on every combination of two given vectors with coefficients
not both zero.

Let two sites at distinct points carry negative charges, every other
charge be positive and the other sites not be on one line. By
`Twin.effective_side` two equilibria on one side of a plane through all
sites are equal if they have the same `Twin.center` and the same
`Twin.strength` of the two negative sites.

`Twin.Peaks.two_peaks` is a configuration of five coplanar sites, not
on one line, with two negative and three positive charges and two
distinct nondegenerate equilibria on one side of the plane. At each of
them the Hessian is negative on every nonzero direction parallel to the
plane and positive on some direction.

`Twin.Count` counts where the potential is negative. Let two sites k
and l at distinct points carry negative charges and every other charge
be positive. By `Count.scaled`, for a marked set with every other
charge nonnegative, the potential at a point that is not a site, whose
distance to every marked site is μ times that of an equilibrium whose
weights have nonpositive sum, is at least (3 μ² - 1) / (2 μ³) times the
potential at the equilibrium. So an equilibrium of that kind whose
potential is not positive minimizes the potential among the points that
are not sites and have its ratio of the distances to sites k and l
(`Count.ratio_min`). Two such equilibria of negative potential, each
with weights of negative sum or not coplanar with the sites, are at one
distance from each site (`Count.low_dist`). For sites of one plane, not
on one line, each side of the plane holds at most one equilibrium of
negative potential (`Count.low_side`). At most one equilibrium in the
plane has weights of negative sum and negative potential
(`Count.low_plane`). At sites that are not coplanar,
at most one equilibrium has weights of nonpositive sum and negative
potential (`Count.low_space`).

Let the displacements of every site of positive charge from sites k and
l have negative inner product. Then every equilibrium whose weights
have zero sum has negative potential (`Count.inside_neg`), each side of
the plane holds at most one equilibrium (`Count.inside_side`), it is
nondegenerate (`Count.inside_regular`), and at most two equilibria are
not coplanar with the sites (`Count.inside_outside`). If a level of a
linear function has the sites of positive charge strictly above it and
no site of negative charge above it, and some charge is positive, no
equilibrium is on either side of a plane through all the sites
(`Count.apart_side`); this is for any number of negative charges.

Let all the sites be at distance R from a point o. At an equilibrium the
potential is the sum of the weights times R² minus the squared distance
to o (`Count.circum`), so where that sum is negative the potential is
negative exactly nearer to o than R (`Count.circum_neg`). For three
charges at such sites that are not on one line, two negative and one
positive, at most one equilibrium whose weights have nonpositive sum is
nearer to o than R (`Count.circum_three`). For four charges at such sites
that are not coplanar, two negative and two positive, the same holds
(`Count.circum_four`). Let one charge be positive
and every other charge be at most its negative, with at least two other
sites. At a point that is not a site where the weights have nonpositive
sum, the potential is negative (`Count.strong`). Three such charges at
sites that are not on one line have at most one equilibrium whose
weights have nonpositive sum (`Count.strong_three`) and at most two
equilibria (`Count.strong_count`).
-/
