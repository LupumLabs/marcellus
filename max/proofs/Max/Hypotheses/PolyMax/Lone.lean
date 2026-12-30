import Max.Hypotheses.PolyMax.Lone.Count
import Max.Hypotheses.PolyMax.Lone.Dual
import Max.Hypotheses.PolyMax.Lone.Dual.Chord
import Max.Hypotheses.PolyMax.Lone.Dual.Fin
import Max.Hypotheses.PolyMax.Lone.Dual.Form
import Max.Hypotheses.PolyMax.Lone.Dual.Hessian
import Max.Hypotheses.PolyMax.Lone.Dual.Level
import Max.Hypotheses.PolyMax.Lone.Dual.Piece
import Max.Hypotheses.PolyMax.Lone.Dual.Rigid
import Max.Hypotheses.PolyMax.Lone.Dual.Single
import Max.Hypotheses.PolyMax.Lone.Dual.Well
import Max.Hypotheses.PolyMax.Lone.Exterior
import Max.Hypotheses.PolyMax.Lone.Hidden
import Max.Hypotheses.PolyMax.Lone.Hidden.Count
import Max.Hypotheses.PolyMax.Lone.Hidden.Crest
import Max.Hypotheses.PolyMax.Lone.Hidden.Flip
import Max.Hypotheses.PolyMax.Lone.Hidden.Marked
import Max.Hypotheses.PolyMax.Lone.Hidden.Middle
import Max.Hypotheses.PolyMax.Lone.Hidden.Mirror
import Max.Hypotheses.PolyMax.Lone.Hidden.Simplex
import Max.Hypotheses.PolyMax.Lone.Hidden.Spring
import Max.Hypotheses.PolyMax.Lone.Hidden.Summit
import Max.Hypotheses.PolyMax.Lone.Identity
import Max.Hypotheses.PolyMax.Lone.Minimum
import Max.Hypotheses.PolyMax.Lone.Positive
import Max.Hypotheses.PolyMax.Lone.Site

/-! # One charge of opposite sign at arbitrary sites

Sites not on one line carry positive charges except possibly at one
marked site. `Lone.light` is the set of equilibria at which the weights
have nonpositive sum. By `Lone.light_dist` all of them are at one
distance from each site. So `Lone.light_subsingleton` gives at most one
if the sites are not coplanar, `Lone.light_encard` at most two in
general, and by `Lone.light_plane` one that lies in a plane through all
sites is the only one. `Lone.light_regular` makes each nondegenerate if
its weights have negative sum or it is not coplanar with the sites.
The number of sites is arbitrary, and no plane and no regularity are
assumed. The equilibria whose weights have positive sum are not
counted.

Three statements hold for charges of any signs. `Lone.excess` is an
identity for the change of the potential from an equilibrium to any
point, in which every charge multiplies a height that is nonnegative
when the point is not a site.
`Lone.pair` is the resulting identity for two equilibria. By
`Lone.eq_of_negative`, at sites that are not coplanar and for nonzero
charges, an equilibrium in `Lone.light` is determined among these by
its distances to the sites of negative charge. `Lone.min_frontier` is
the minimum principle: over a compact set without sites, no value of
the potential is below all its values on the frontier.
`Lone.max_frontier` is the maximum principle.

`Lone.support` and `Lone.sphere_min` are the case of one marked site:
an equilibrium in `Lone.light` minimizes the potential among the points
at its distance from the marked site that are not sites. With
`Offplane.radial` and the minimum principle, two such equilibria cannot
be at different distances from the marked site (`Lone.light_site`).

`Lone.heavy` is the set of equilibria at which the weights have
nonnegative sum. `Lone.heavy_dist`, `Lone.heavy_subsingleton`,
`Lone.heavy_encard`, `Lone.heavy_plane` and `Lone.heavy_regular` are the
same statements for every charge but one negative, and
`Lone.eq_of_positive` is the determination by the distances to the
sites of positive charge.

`Lone.outer` is the minimum principle outside a sphere about the marked
site. If the potential is at least v at the points of the sphere that
are not sites, it is at least the smaller of v and zero at the points on
or outside the sphere that are not sites. With the sites not on one
line, the potential at an equilibrium in `Lone.light` is positive
(`Lone.light_pos`), and times the distance from the marked site it is at
most the sum of the charges (`Lone.light_le`). So `Lone.light` is empty
when the charges have nonpositive sum (`Lone.light_empty`).
`Lone.heavy_neg`, `Lone.heavy_ge` and `Lone.heavy_empty` are the
statements for `Lone.heavy` and every charge but one negative.

`Lone.site` and `Lone.lagrange` hold for charges of any signs. At an
equilibrium, the weights paired with the squared distances from one
site to all sites give the potential plus the sum of the weights times
the squared distance from the equilibrium to that site. The products
of two weights times the squared distance between their sites, summed
over all ordered pairs, give twice the potential times the sum of the
weights. With every charge but that of the marked site positive and
some site not at the marked site, the potential plus the sum of the
weights times the squared distance to the marked site is positive at
every equilibrium (`Lone.site_pos`).

`Lone.floor_le` is the step behind `Lone.light_le`. With every charge
but that of the marked site positive, a positive lower bound v for the
potential at the points of a sphere of radius r about the marked site
that are not sites has v r at most the sum of the charges.

`Lone.Hidden` puts the sites in a larger space. Space is embedded
isometrically and linearly in a real inner product space, and the
weights, the field and the potential of the embedded sites are taken at
the points of that space. An equilibrium there that is not in the
embedded space has weights of zero sum (`Hidden.mass_zero`). With every
charge but one positive and some site not at the marked site, an
equilibrium of the embedded sites whose weights have nonpositive sum has
positive potential (`Hidden.light_pos`), and the potential times the
distance from the marked site is at most the sum of the charges
(`Hidden.light_le`). If the charges have nonpositive sum, every
equilibrium of the embedded sites has weights of positive sum
(`Hidden.mass_pos`) and lies in the embedded space (`Hidden.mem_range`).

In a finite-dimensional larger space the potential of the embedded
sites minus a positive multiple of the squared norm has no local
minimum at a point that is not a site (`Hidden.tilt_saddle`). So the
minimum principle holds there over compact sets without sites
(`Hidden.min_frontier`). No derivative is
taken: `Hidden.line` expands the change of the potential along a line and
`Hidden.quad_min` reads the two conditions for a minimum from the
expansion. With every charge but one positive and the sites not on one
line, all equilibria of the embedded sites whose weights have
nonpositive sum are at one distance from each site
(`Hidden.light_dist`). If the sites are not coplanar, any two of them
are at one distance from every point of the embedded space
(`Hidden.light_eq`). If one of them lies in the embedded space, it is
the only one (`Hidden.light_unique`), and every equilibrium of the
embedded sites lies in the embedded space (`Hidden.light_range`).

`Hidden.level_min` and `Hidden.eq_of_negative` are for charges of any
signs. An equilibrium of sites in a real inner product space whose
weights have nonpositive sum minimizes the potential among the points
that are not sites and are at its distances from all sites of negative
charge. For nonzero charges at sites of space that are not coplanar,
embedded in a finite-dimensional larger space, two equilibria of the
embedded sites whose weights have nonpositive sum and which are at
equal distances from every site of negative charge are at one distance
from every point of the embedded space.

`Hidden.support`, `Hidden.marked_min` and `Hidden.marked_eq` are for
sites of a real inner product space with a set of marked sites. With
every charge outside the set nonnegative, the potential at a point that
is not a site is at least its value at an equilibrium, plus the sum
over the marked sites of the charge times `Lone.gap` of the two
distances to the site, minus half the sum of the weights at the
equilibrium times the squared distance between the two points. An
equilibrium whose weights have nonpositive sum then minimizes the
potential among the points that are not sites and are at its distance
from every marked site, and `Hidden.level_min` is the case of the sites
of negative charge. With the charges outside the set positive, a point
of that kind with the same potential is at the distance of the
equilibrium from every site. At a point that is not a site and whose
weights have nonpositive sum, `Hidden.transverse` and
`Hidden.transverse_pos` give the sign of three times the sum of the
charges times the squared inner products of the displacements with a
vector u, over the fifth powers of the distances, minus the sum of the
weights times the squared norm of u, for u orthogonal to the
displacements from all marked sites. It is nonnegative, and positive
under the conditions stated there.

`Hidden.light` is the set of equilibria of the embedded sites whose
weights have nonpositive sum. With every charge but one positive and
the sites not coplanar, it has at most two points if the larger space
has dimension four (`Hidden.light_encard`). With every charge but one
positive, some site not at the marked site and the charges of
nonpositive sum, it is empty (`Hidden.light_empty`).

`Hidden.light_exists` is the existence of an equilibrium whose weights
have nonpositive sum. Let the sites lie in a hyperplane of a
finite-dimensional real inner product space, the charge of site k be
negative, every other charge positive, the charges of positive sum and
no other site at the place of site k. Then there is one. Among the
points that are
not sites, the potential has a least value on every sphere about site k
(`Hidden.sphere_least`). The proof takes a sphere on which this value
is greatest and a point z of the sphere where it is attained
(`Hidden.summit`), and shows that z is such an equilibrium
(`Hidden.summit_light`). That step uses `Hidden.middle`: for two points,
a point whose squared distance from every point of the hyperplane is
the mean of theirs. For space embedded in a space of dimension four and
sites that are not coplanar, `Hidden.light` then has one or two points
(`Hidden.light_count`). For sites of one plane of space,
`Hidden.plane_nonempty` gives an equilibrium of space whose weights have
nonpositive sum.

`Hidden.crest_light` is the step of that proof for a finite set S of
marked sites, at sites of a hyperplane, with every charge of S
nonpositive and every other charge nonnegative. Let z be a point that is
not a site where the potential is least among the points that are not
sites and are at its distance from every site of S. For every point y
near z let some point that is not a site have potential at most that at
z and, from every site of S, a squared distance twice that of z minus
that of y. Then z is an equilibrium whose weights have nonpositive sum.
`Hidden.summit_light` is the case of one marked site. The statement
gives no point z.

`Hidden.flip` is the mirror image in a hyperplane through the sites. It
keeps the weights and the equilibria (`Hidden.flip_weight`,
`Hidden.flip_equilibrium`). For space embedded in a space of dimension
four, sites that are not coplanar and the charges of `Hidden.light_count`,
the points of `Hidden.light` are either one point of the embedded space
or one point off it and its mirror image (`Hidden.light_exact`).

`Hidden.free_mass` is for affinely independent sites of a real inner
product space with some charge nonzero: at every equilibrium the sum of
the weights is not zero. So every equilibrium is in each hyperplane
through the sites (`Hidden.free_level`), and a charge vector with an
equilibrium at a point is a multiple of each charge vector, with some
charge nonzero, that has an equilibrium there (`Hidden.free_charge`).
For four sites of space that are not coplanar, with one negative charge,
three positive charges and positive sum, exactly one equilibrium of
space has weights of nonpositive sum (`Hidden.four_light`): the mirror
pair of `Hidden.light_exact` does not occur.

`Hidden.spring` is for a set S of marked sites with a constant at each:
the potential of the charges outside S plus, for each site of S, its
constant times the squared distance to it. With every charge outside S
nonnegative, an equilibrium whose weights have nonpositive sum
minimizes, among the points that are not sites outside S, the spring
function whose constants are minus half its weights at the sites of S
(`Hidden.light_spring`). For sites in a hyperplane the converse holds: a
point that is not a site and at which this function has a local minimum
is such an equilibrium (`Hidden.spring_light`, `Hidden.light_iff_spring`).
With the charges outside S positive and the sites in a hyperplane, two
minimizers of one spring function are at equal distances from every
site outside S (`Hidden.spring_dist`). With the charges outside S
positive, in a nontrivial finite-dimensional space, a spring function
with nonnegative constants, one of them positive, has a minimizer among
the points that are not sites outside S (`Hidden.spring_exists`).
`Hidden.spring_concave`
bounds the function with the constants c t + d t', for nonnegative c
and d of sum one, from below by c times the least value for t plus d
times that for t', if both are attained.

`Dual.dual` is for sites indexed by `Option ι` in a real inner product
space, with any charges. Invert the sites in the unit sphere about the
site of index `none`, divide every other charge by the distance of its
site from that centre, and put the charge −C at the centre. If x is an
equilibrium of the original charges and C is the potential at x, the
image of x is an equilibrium of the new charges, the potential there is
minus the original charge of the centre, and the weights there have the
sum of the weights at x times the fifth power of the distance of x from
the centre. For an equilibrium x the image is an equilibrium of the new
charges only for that C (`Dual.dual_iff`). `Kelvin.transfer_corrected`
is the case of weights of zero sum.

`Dual.dual_hessian` is for sites in space. With x, C and the new charges
as in `Dual.dual` and r the distance of x from the centre, the second
derivative of the new potential at the image of x, on the directions
`Dual.turn` of a and b, is r⁹ times the second derivative of the original
potential at x on a and b. `Dual.turn` sends a to r² times its mirror
image in the plane orthogonal to the displacement of x from the centre.
So the image of x has a nondegenerate Hessian exactly when x has
(`Dual.dual_nondegenerate`), and for a subspace that holds the
displacement of x from the centre the second derivative at the image is
negative on its nonzero directions exactly when the one at x is
(`Dual.dual_negative`). `Dual.dual_form` is the same identity for the
formula of the second derivative, in any real inner product space.

`Dual.dual_back` is the converse of `Dual.dual` for distinct sites: if y
is an equilibrium of the new charges and the potential at y is minus the
original charge of the centre, then the image of y is an equilibrium of
the original charges with potential C. So the inversion maps the
equilibria of the original charges at the level C onto the equilibria of
the new charges at the level minus the original charge of the centre
(`Dual.dual_image`), the two sets have the same number of points
(`Dual.dual_encard`), and the same holds for the equilibria whose
weights have negative sum (`Dual.dual_image_light`,
`Dual.dual_encard_light`).

`Dual.Rigid` is a hypothesis on sites and a subspace S, proved here for no
sites: for positive charges t and t', an equilibrium z of t and a different
equilibrium y of t', at each of which the second derivative of its own
potential is positive on the nonzero directions of S, satisfy
U_t(z) < U_t(y). Positive charges at rigid sites have at most one
equilibrium with second derivative positive on S
(`Dual.rigid_subsingleton`). With negative charges away from the centre and
the inverted sites rigid on S, at most one equilibrium x has positive
potential, x minus the centre in S, and second derivative negative on the
nonzero directions of S (`Dual.crest_subsingleton`): the inverted charges
of two such equilibria differ only at the centre, by the difference of the
levels (`Dual.level_shift`).

`Dual.Chord.central` and `Dual.Chord.parallel` prove a weak form of the
comparison of rigidity along a chord of a chart, without derivatives. The
weak form alone does not give rigidity. Let y t, 0 ≤ t ≤ 1, be points and
q t charges, continuous in t, such that for 0 < t < 1 the potential of q t
is 1 at y t and at least 1 at y r for r near t. Let the vector of the
inverse distances of y t from the sites be O + σ t (A + t B) with σ
positive and continuous, or A + t B + φ t D with φ continuous. If the
charges q t, 0 < t < 1, pair with O to less than 1, or with D to a positive
number, then the potential of q 0 at y 1 is at least 1. For fixed charges
with potential U t at y t, the function (U t − 1) / σ t in the first case,
and U t − 1 in the second, is affine in t plus a multiple of one function
of t. For the charges q s, 0 < s < 1, the multiple is positive and that
function has a supporting line from below near s (`Dual.Chord.lift`,
`Dual.Chord.rise`). `Offplane.Triangle.central` and
`Offplane.Triangle.parallel` apply the two statements to a triangle. Both
are cases of statements on any vectors u t in place of the inverse
distances, with the pairing of q t and u r in place of the potential
(`Dual.Chord.central_pairing`, `Dual.Chord.parallel_pairing`, through
`Dual.Chord.pairing`). Charges that are a combination of fixed patterns
pair in this way with the potentials of the patterns
(`Dual.Chord.pattern`).

`Dual.RigidOn` asks the comparison of rigidity only of the positive
charges of a set V and of the points of a set K. With V and K everything
it is `Dual.Rigid` (`Dual.rigidOn_univ`). Positive charges of V have at
most one equilibrium in a rigid piece K with second derivative positive on
S (`Dual.RigidOn.subsingleton`), so at most m in the union of m pieces
each rigid for V (`Dual.pieces`). It is proved here for no sites and no
piece.

`Dual.well` is a second-derivative test: at an equilibrium z at which the
second derivative of the potential is positive on the nonzero vectors of a
subspace S, the potential at z + a is at least its value at z for a in S
near 0.

`Dual.image` and `Dual.charge` restate the inversion for sites indexed by
`Fin (n + 1)`, with the centre at site 0, and for `Challenge.equilibria`.
The inversion maps the equilibria at the level C onto the equilibria of the
new charges at the level minus the charge of site 0 (`Dual.level_image`),
so the two sets have the same number of points (`Dual.level_encard`), also
within weights of negative sum (`Dual.level_image_light`,
`Dual.level_encard_light`). Nondegeneracy, and negativity of the second
derivative on a subspace that holds the displacement from site 0, carry
over (`Dual.level_nondegenerate`, `Dual.level_negative`). Applied again,
at the level minus the charge of site 0, the construction returns the
sites and, for distinct sites, the charges (`Dual.image_image`,
`Dual.charge_charge`). Relabelling the sites by a
bijection keeps the potential, the field, the equilibria and the sum of
the weights (`Dual.potential_comp`, `Dual.field_comp`,
`Dual.equilibrium_comp`, `Dual.mass_comp`). As a first use, if the new
sites are not coplanar and every new charge but one is positive, at most
one equilibrium at the level C has weights of negative sum
(`Dual.level_subsingleton`, from `Lone.light_subsingleton`).
-/
