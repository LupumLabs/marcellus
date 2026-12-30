import Max.Hypotheses.PolyMax.Offplane.Lone.Count
import Max.Hypotheses.PolyMax.Offplane.Lone.Exact
import Max.Hypotheses.PolyMax.Offplane.Lone.Form
import Max.Hypotheses.PolyMax.Offplane.Lone.Positive

/-! # One charge of opposite sign among coplanar charges

Sites of one plane, not on one line, carry one negative charge and
positive charges otherwise. `Offplane.lone_outside` gives at most two
equilibria off the plane of the sites, for any number of sites and
with no assumption of regularity. `Offplane.lone_side` puts at most one
on each side of the plane. By `Offplane.lone_regular` each of them is
nondegenerate.

`Offplane.support` bounds the potential at a point that is not a site
from below by its value at an equilibrium off the plane plus a term in
the distances of both points to the site of the negative charge. By
`Offplane.lone_min` such an equilibrium minimizes the potential among
the points at its distance from that site that are not sites.
`Offplane.radial` makes the Hessian of the potential negative on the
displacement from that site at each point that is not a site and whose
weights have nonpositive sum. `Offplane.lone_saddle` excludes local
minima of the potential at points that are not sites. These four
statements and `Offplane.lone_regular` put no condition on the sign of
the remaining charge.

`Offplane.lone_dist` puts all equilibria off the plane at one distance
from the site of the negative charge. Two of them at different
distances would bound a shell about that site with a local minimum of
the potential inside. `Offplane.injOn_dist` then separates the
equilibria on each side of the plane.

`Offplane.lone_regular_pos`, `Offplane.lone_side_pos` and
`Offplane.lone_outside_pos` are the statements for one positive charge
among negative ones.

`Offplane.lone_exact` makes the count exact when the charges have
positive sum and no other site is at the place of the negative charge.
By `Hidden.plane_nonempty` some equilibrium has weights of nonpositive
sum. If one of these lies in the plane, it is the only one and no
equilibrium is off the plane. Otherwise there are two, mirror images of
each other by `Hidden.flip`, and they are all the equilibria off the
plane. So the equilibria off the plane number none or two
(`Offplane.lone_outside_exact`), and two exactly when no equilibrium in
the plane has weights of nonpositive sum
(`Offplane.lone_outside_two_iff`). If the charges have nonpositive sum,
no equilibrium is off the plane (`Offplane.lone_outside_empty`).
-/
